/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FiniteScalarEdgePole
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! # The finite-sample scalar edge equation of Proposition C.2 -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter Set
open scoped Topology

/-- The scalar equation starts at zero even if some weights vanish. -/
theorem finiteEdgeEquation_zero {n : ℕ} (r : Fin n → ℝ) : finiteEdgeEquation r 0 = 0 := by
  simp [finiteEdgeEquation]

/-- Up to the pole of the most negative weight, the scalar equation is strictly increasing. -/
theorem finiteEdgeEquation_strictMonoOn {n : ℕ} (r : Fin n → ℝ) (k : Fin n)
    (hmin : ∀ j, r k ≤ r j) (hneg : r k < 0) :
    StrictMonoOn (finiteEdgeEquation r) (Ico 0 (-(r k)⁻¹)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico ..)
  · intro u hu
    have hd := finiteEdge_denominator_pos r k hmin hneg hu.1 hu.2
    exact (finiteEdgeEquation_hasDerivAt r (fun j ↦ (hd j).ne')).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ico] at hu
    exact finiteEdgeEquation_deriv_pos r hu.1 (finiteEdge_denominator_pos r k hmin hneg hu.1.le
      hu.2) ⟨k, hneg⟩

/-- Each positive aspect ratio determines exactly one solution between zero and the first pole.
The minimum weight may occur more than once. -/
theorem finiteEdgeEquation_unique_before_pole {n : ℕ} (r : Fin n → ℝ) (k : Fin n)
    (hmin : ∀ j, r k ≤ r j) (hneg : r k < 0) {γ : ℝ} (hγ : 0 < γ) :
    ∃! u : ℝ, u ∈ Ioo 0 (-(r k)⁻¹) ∧ finiteEdgeEquation r u = γ := by
  have hpos : 0 < -(r k)⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hneg)
  have hlim := finiteEdgeEquation_tendsto_firstPole r k hneg
  have hpre : ∀ᶠ u in 𝓝[<] (-(r k)⁻¹), u ∈ Ioo 0 (-(r k)⁻¹) := Ioo_mem_nhdsLT hpos
  obtain ⟨b, hb, hbγ⟩ := (hpre.and (hlim.eventually (eventually_gt_atTop γ))).exists
  have hc : ContinuousOn (finiteEdgeEquation r) (Icc 0 b) := by
    intro u hu
    have hd := finiteEdge_denominator_pos r k hmin hneg hu.1 (hu.2.trans_lt hb.2)
    exact (finiteEdgeEquation_hasDerivAt r (fun j ↦ (hd j).ne')).continuousAt.continuousWithinAt
  obtain ⟨u, hu, hroot⟩ := intermediate_value_Ioo hb.1.le hc
    (show γ ∈ Ioo (finiteEdgeEquation r 0) (finiteEdgeEquation r b) from
      ⟨(finiteEdgeEquation_zero r).symm ▸ hγ, hbγ⟩)
  have hbranch : u ∈ Ioo 0 (-(r k)⁻¹) := ⟨hu.1, hu.2.trans hb.2⟩
  refine ⟨u, ⟨hbranch, hroot⟩, ?_⟩
  rintro v ⟨hv, hvroot⟩
  exact (finiteEdgeEquation_strictMonoOn r k hmin hneg).injOn
    ⟨hv.1.le, hv.2⟩ ⟨hbranch.1.le, hbranch.2⟩ (hvroot.trans hroot.symm)

/-- In the pole-free interval, solving the scalar equation is equivalent to stationarity of
the signed-covariance map. -/
theorem finiteEdgeMap_stationary_iff {n : ℕ} (γ : ℝ) (r : Fin n → ℝ) {u : ℝ}
    (hu : u ≠ 0) (hd : ∀ j, 1 + u * r j ≠ 0) :
    deriv (finiteEdgeMap γ r) u = 0 ↔ finiteEdgeEquation r u = γ := by
  rw [(finiteEdgeMap_hasDerivAt γ r hu hd).deriv, div_eq_zero_iff]
  exact ⟨fun h ↦ (sub_eq_zero.mp (h.resolve_right (pow_ne_zero 2 hu))).symm,
    fun h ↦ Or.inl (sub_eq_zero.mpr h.symm)⟩

end Papers.arxiv_2612_50207
