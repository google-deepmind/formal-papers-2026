/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Root counts on a finite grid of edge radii (Appendix C) -/

@[expose] public section
namespace Papers.arxiv_2612_50207

/-- An increasing finite list of radii from the bandwidth to the outer radius,
with a common upper bound on the ratio of adjacent radii. -/
structure EdgeRadiusGrid (h R₀ b : ℝ) where
  /-- Number of intervals between grid points. -/
  steps : ℕ
  /-- Radius at each grid point. -/
  radius : Fin (steps+1) → ℝ
  first_eq : radius 0 = h
  last_eq : radius (Fin.last steps) = R₀
  monotone : Monotone radius
  one_le : 1 ≤ b
  step_le (j : Fin steps) : radius j.succ ≤ b * radius j.castSucc

namespace EdgeRadiusGrid

variable {h R₀ b : ℝ}

/-- Rounding up to the grid costs at most one factor of the adjacent-radius ratio. -/
theorem cover (G : EdgeRadiusGrid h R₀ b) {R : ℝ} (hR : 0 ≤ R)
    (hlo : h ≤ R) (hhi : R ≤ R₀) :
    ∃ j, R ≤ G.radius j ∧ G.radius j ≤ b*R := by
  have find (i : Fin (G.steps+1)) : R ≤ G.radius i →
      ∃ j, R ≤ G.radius j ∧ G.radius j ≤ b*R := by
    induction i using Fin.induction with
    | zero =>
      intro hr
      refine ⟨0,hr,?_⟩
      rw [G.first_eq]
      exact hlo.trans (le_mul_of_one_le_left hR G.one_le)
    | succ i ih =>
      intro hr
      by_cases hi : R ≤ G.radius i.castSucc
      · exact ih hi
      · exact ⟨i.succ,hr,(G.step_le i).trans
          (mul_le_mul_of_nonneg_left (le_of_not_ge hi) (zero_le_one.trans G.one_le))⟩
  exact find (Fin.last G.steps) (G.last_eq.symm ▸ hhi)

variable {ι : Type*} [Fintype ι]

/-- Shift the center of the count from the edge to the sample leading root
and fill the intervals between grid radii. The same additive error is retained. -/
theorem gap_count_le (G : EdgeRadiusGrid h R₀ b) (n : ℕ) (d : ι → ℝ)
    {s e C E R : ℝ} (hh : 0 < h) (hC : 0 ≤ C) (hs : ∀ j, d j ≤ s) (hc : |s-e| ≤ h)
    (hcount : ∀ j, ((Finset.univ.filter fun k ↦ |d k-e| ≤ G.radius j).card : ℝ) ≤
      C*n*(G.radius j * Real.sqrt (G.radius j)) + E)
    (hlo : h ≤ R) (hhi : 2*R ≤ R₀) :
    ((Finset.univ.filter fun k ↦ s-d k ≤ R).card : ℝ) ≤
      (C*((2*b)*Real.sqrt (2*b))) * n * (R*Real.sqrt R) + E := by
  have hR : 0 ≤ R := hh.le.trans hlo
  have hb := zero_le_one.trans G.one_le
  obtain ⟨j,hj,hj'⟩ := G.cover (show 0 ≤ 2*R by positivity) (by linarith) hhi
  have cover_modes : (Finset.univ.filter fun k ↦ s-d k ≤ R) ⊆
      Finset.univ.filter fun k ↦ |d k-e| ≤ G.radius j := by
    intro k hk
    have hgap := (Finset.mem_filter.mp hk).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, le_trans ?_ hj⟩
    have hnear := abs_le.mp hc
    apply abs_le.mpr
    constructor <;> linarith [hs k]
  have hr : 0 ≤ G.radius j := (show 0 ≤ 2*R by positivity).trans hj
  have hcap : G.radius j ≤ (2*b)*R := hj'.trans_eq (by ring)
  have hsize := mul_le_mul hcap (Real.sqrt_le_sqrt hcap) (Real.sqrt_nonneg _) (by positivity)
  rw [Real.sqrt_mul (show 0 ≤ 2*b by positivity)] at hsize
  calc
    _ ≤ ((Finset.univ.filter fun k ↦ |d k-e| ≤ G.radius j).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card cover_modes)
    _ ≤ _ := hcount j
    _ ≤ (C*n)*(((2*b)*R)*(Real.sqrt (2*b)*Real.sqrt R)) + E :=
      add_le_add_left (mul_le_mul_of_nonneg_left hsize (mul_nonneg hC (Nat.cast_nonneg n))) E
    _ = _ := by ring

/-- The count bound holds simultaneously at every radius between the bandwidth
and twice the cutoff in the direct truncation lemma. -/
theorem gap_count_le_of_cutoff (G : EdgeRadiusGrid h R₀ b) (n : ℕ) (d : ι → ℝ)
    {s e C E τ : ℝ} (hh : 0 < h) (hC : 0 ≤ C) (hs : ∀ j, d j ≤ s) (hc : |s-e| ≤ h)
    (hcount : ∀ j, ((Finset.univ.filter fun k ↦ |d k-e| ≤ G.radius j).card : ℝ) ≤
      C*n*(G.radius j * Real.sqrt (G.radius j)) + E) (hτ : τ < R₀/8) :
    ∀ R ∈ Set.Icc h (2*τ), ((Finset.univ.filter fun k ↦ s-d k ≤ R).card : ℝ) ≤
      (C*((2*b)*Real.sqrt (2*b))) * n * (R*Real.sqrt R) + E := by
  intro R hR
  have hb : 0 < τ := by linarith [hR.1,hR.2]
  exact G.gap_count_le n d hh hC hs hc hcount hR.1 (by linarith [hR.2])

end EdgeRadiusGrid
end Papers.arxiv_2612_50207
