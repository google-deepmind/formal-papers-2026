/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! # Finite brackets on compact sets of positive penalty pairs -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Set

private theorem local_penalty_bracket {z : ℝ × ℝ} (hx : 0 < z.1) (hy : 0 < z.2)
    {e : ℝ × ℝ → ℝ} (he : ContinuousAt e z) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∃ a b : ℝ × ℝ, (0 < a.1 ∧ 0 < a.2) ∧ (0 < b.1 ∧ 0 < b.2) ∧
      ∀ w : ℝ × ℝ, dist w z < r →
        a ≤ w ∧ w ≤ b ∧ |e a - e w| < ε ∧ |e b - e w| < ε := by
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp he (ε/2) (half_pos hε)
  let r := min δ (min z.1 z.2) / 2
  have hr : 0 < r := half_pos (lt_min hδ (lt_min hx hy))
  have hsmall : r < min δ (min z.1 z.2) := by dsimp only [r] at hr ⊢; linarith
  have hrδ := hsmall.trans_le (min_le_left _ _)
  have hrx := hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hry := hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let a : ℝ × ℝ := (z.1-r, z.2-r)
  let b : ℝ × ℝ := (z.1+r, z.2+r)
  have ha : dist a z < δ := by
    simp only [a, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt]
    constructor <;> constructor <;> linarith
  have hb : dist b z < δ := by
    simp only [b, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt]
    constructor <;> constructor <;> linarith
  have err {v w : ℝ × ℝ} (hv : dist v z < δ) (hw : dist w z < δ) : |e v - e w| < ε := by
    rw [← Real.dist_eq]
    exact (dist_triangle_right (e v) (e w) (e z)).trans_lt
      (by linarith only [hclose hv, hclose hw])
  refine ⟨r, hr, a, b, ⟨sub_pos.mpr hrx, sub_pos.mpr hry⟩,
    ⟨add_pos hx hr, add_pos hy hr⟩, ?_⟩
  intro w hw
  have hxy := hw
  simp only [Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at hxy
  obtain ⟨⟨hx₁,hx₂⟩,hy₁,hy₂⟩ := hxy
  refine ⟨⟨?_,?_⟩, ⟨?_,?_⟩, err ha (hw.trans hrδ), err hb (hw.trans hrδ)⟩ <;>
    dsimp only [a,b] <;> linarith

/-- A finite set of positive penalty pairs brackets every point of a compact
set in the coordinatewise order. The edge value at either endpoint differs
from the value at the bracketed point by less than the prescribed tolerance. -/
theorem exists_finite_penalty_brackets {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hpos : ∀ z ∈ K, 0 < z.1 ∧ 0 < z.2) {e : ℝ × ℝ → ℝ}
    (he : ∀ z : ℝ × ℝ, 0 < z.1 → 0 < z.2 → ContinuousAt e z) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : Finset (ℝ × ℝ), (∀ a ∈ D, 0 < a.1 ∧ 0 < a.2) ∧
      ∀ z ∈ K, ∃ a ∈ D, ∃ b ∈ D, a ≤ z ∧ z ≤ b ∧ |e a - e z| < ε ∧ |e b - e z| < ε := by
  classical
  have localBox (z : K) := local_penalty_bracket (hpos z z.2).1 (hpos z z.2).2
    (he z (hpos z z.2).1 (hpos z z.2).2) hε
  choose r hr a b ha hb hbox using localBox
  obtain ⟨S,hS⟩ := hK.elim_nhds_subcover' (fun z hz ↦ Metric.ball z (r ⟨z,hz⟩))
    (fun z hz ↦ Metric.ball_mem_nhds z (hr ⟨z,hz⟩))
  refine ⟨S.image a ∪ S.image b, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_union.mp hv with hva | hvb
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hva
      exact ha i
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hvb
      exact hb i
  · intro z hz
    obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.mp (hS hz)
    exact ⟨a i, Finset.mem_union_left _ (Finset.mem_image_of_mem a hi),
      b i, Finset.mem_union_right _ (Finset.mem_image_of_mem b hi), hbox i z hzi⟩

end Papers.arxiv_2612_50207.SphericalDesign
