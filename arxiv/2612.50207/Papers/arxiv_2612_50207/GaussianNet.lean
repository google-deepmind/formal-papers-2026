/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Finite nets for testing a rectangular operator norm

We use a unit mesh in the ball of radius two. The volume packing bound gives
at most 5^d points in a space of dimension d. We cover the feature space and
the observation space separately.
-/

@[expose] public section

namespace Papers.arxiv_2612_50207

open Set Matrix WithLp
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A radius-two ball in dimension d has a unit net of at most 5^d points. -/
theorem exists_ball_net (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ s : Finset E, s.card ≤ 5 ^ Module.finrank ℝ E ∧ (∀ u ∈ s, ‖u‖ ≤ 2) ∧
      ∀ x : E, ‖x‖ ≤ 2 → ∃ u ∈ s, ‖x - u‖ ≤ 1 := by
  classical
  let sizes : Set ℕ := {k | ∃ s : Finset E, s.card = k ∧ (∀ u ∈ s, ‖u‖ ≤ 2) ∧
    ∀ u ∈ s, ∀ v ∈ s, u ≠ v → 1 ≤ ‖u - v‖}
  have hb : sizes ⊆ Iic (5 ^ Module.finrank ℝ E) := by
    rintro k ⟨s, rfl, hs, hsep⟩
    exact Besicovitch.card_le_of_separated s hs hsep
  have hn : sizes.Nonempty := ⟨0, ∅, by simp⟩
  have hmax := hn.csSup_mem ((finite_Iic _).subset hb)
  obtain ⟨s, hs, hrad, hsep⟩ := hmax
  refine ⟨s, hs ▸ hb ⟨s, hs, hrad, hsep⟩, hrad, ?_⟩
  intro x hx
  by_contra! hfar
  have hxs : x ∉ s := fun hx' ↦ by have := hfar x hx'; norm_num at this
  have hnew : (insert x s).card ∈ sizes := by
    refine ⟨insert x s, rfl, ?_, ?_⟩
    · simpa using And.intro hx hrad
    · intro u hu v hv huv
      by_cases hux : u = x
      · subst u
        exact (hfar v ((Finset.mem_insert.mp hv).resolve_left huv.symm)).le
      have hus := (Finset.mem_insert.mp hu).resolve_left hux
      rcases Finset.mem_insert.mp hv with heq | hvs
      · rw [heq, norm_sub_rev]
        exact (hfar u hus).le
      · exact hsep u hus v hvs huv
  have hle := le_csSup ((finite_Iic _).subset hb).bddAbove hnew
  rw [Finset.card_insert_of_notMem hxs, ← hs] at hle
  omega

private theorem norm_le_of_net_inner {s : Finset F}
    (hcover : ∀ x : F, ‖x‖ ≤ 2 → ∃ u ∈ s, ‖x - u‖ ≤ 1)
    (z : F) {t : ℝ} (ht : 0 ≤ t) (h : ∀ u ∈ s, ⟪u, z⟫ ≤ t) : ‖z‖ ≤ t := by
  by_cases hz : ‖z‖ = 0
  · simpa [hz] using ht
  let x := (2 / ‖z‖) • z
  have hxn : ‖x‖ = 2 := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by norm_num) (norm_nonneg _))]
    exact div_mul_cancel₀ _ hz
  obtain ⟨u, hu, hxu⟩ := hcover x hxn.le
  have he : ⟪x, z⟫ = 2 * ‖z‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have hd := (real_inner_le_norm (x - u) z).trans (mul_le_mul_of_nonneg_right hxu (norm_nonneg _))
  rw [inner_sub_left, he, one_mul] at hd
  linarith [h u hu]

/-- A one-sided upper bound for the finitely many bilinear forms controls the norm. -/
theorem opNorm_le_of_ball_nets (A : E →L[ℝ] F) {s : Finset E} {v : Finset F}
    (hs : ∀ x : E, ‖x‖ ≤ 2 → ∃ u ∈ s, ‖x - u‖ ≤ 1)
    (hv : ∀ y : F, ‖y‖ ≤ 2 → ∃ w ∈ v, ‖y - w‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (htest : ∀ u ∈ s, ∀ w ∈ v, ⟪w, A u⟫ ≤ t) : ‖A‖ ≤ t := by
  have hop : ‖A‖ ≤ (t + ‖A‖) / 2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    obtain ⟨u, hu, hx'⟩ := hs ((2 : ℝ) • x) (by simp [norm_smul, hx])
    have hd := (A.le_opNorm ((2 : ℝ) • x - u)).trans
      (mul_le_mul_of_nonneg_left hx' (norm_nonneg A))
    have ht' := norm_le_of_net_inner hv (A u) ht (htest u hu)
    have htri := norm_add_le (A ((2 : ℝ) • x - u)) (A u)
    rw [← map_add, sub_add_cancel, map_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      at htri
    linarith
  linarith

end Papers.arxiv_2612_50207
