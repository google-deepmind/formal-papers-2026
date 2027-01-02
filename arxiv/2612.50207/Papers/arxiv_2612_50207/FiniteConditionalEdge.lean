/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FiniteShiftedEdgeLeft
public import Papers.arxiv_2612_50207.FiniteShiftedEdgeRight
public import Papers.arxiv_2612_50207.RidgeHatShiftedEdge
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! # Existence of the finite conditional edge in Proposition C.2 -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter Set Matrix
open scoped Topology MatrixOrder

/-- The finite shifted edge changes sign exactly once before the upper endpoint of
the hat spectrum. A positive eigenvalue suffices, with no simplicity assumption. -/
theorem finiteShiftedEdge_existsUnique_zero {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (x : ℝ) (hx : 0 < x) (h : Fin n → ℝ) (hh : ∀ j, 0 ≤ h j) (hH : 0 < ⨆ j, h j) :
    ∃! t : ℝ, t ∈ Ioo 0 (Real.sqrt (⨆ j, h j)) ∧ finiteShiftedEdge p x h t = 0 := by
  let b := Real.sqrt (⨆ j, h j)
  let L := finiteShiftedEdge p x h
  have hb : 0 < b := Real.sqrt_pos.mpr hH
  have nearLeft : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 b := Ioo_mem_nhdsGT hb
  obtain ⟨a, ha, hneg⟩ :=
    (nearLeft.and (finiteShiftedEdge_neg_near_zero hn hp x h hh hH)).exists
  have nearRight : ∀ᶠ t in 𝓝[<] b, t ∈ Ioo a b := Ioo_mem_nhdsLT ha.2
  obtain ⟨d, hd, hpos⟩ :=
    (nearRight.and (finiteShiftedEdge_pos_near_right hn hp x hx h hH)).exists
  have hcont : ContinuousOn L (Icc a d) := by
    intro t ht
    exact (finiteShiftedEdge_hasDerivAt hn hp x h (ha.1.trans_le ht.1)
      (ht.2.trans_lt hd.2)).continuousAt.continuousWithinAt
  obtain ⟨e, he, he₀⟩ := intermediate_value_Ioo hd.1.le hcont
    (show 0 ∈ Ioo (L a) (L d) from ⟨hneg, hpos⟩)
  have heU : e ∈ Ioo 0 b := ⟨ha.1.trans he.1, he.2.trans hd.2⟩
  refine ⟨e, ⟨heU, he₀⟩, ?_⟩
  rintro t ⟨ht, ht₀⟩
  exact (finiteShiftedEdge_strictMonoOn hn hp x h hx.le hh).injOn ht heU (ht₀.trans he₀.symm)

/-- The zero of the finite conditional edge function before the upper spectral endpoint. -/
noncomputable def finiteConditionalEdge {n : ℕ} (p : ℕ) (x : ℝ) (h : Fin n → ℝ) : ℝ :=
  sInf {t : ℝ | t ∈ Ioo 0 (Real.sqrt (⨆ j, h j)) ∧ finiteShiftedEdge p x h t = 0}

/-- If the admissible interval is empty, the definition takes the value zero. -/
theorem finiteConditionalEdge_eq_zero_of_nonpos {n : ℕ} (p : ℕ) (x : ℝ) (h : Fin n → ℝ)
    (hH : (⨆ j, h j) ≤ 0) : finiteConditionalEdge p x h = 0 := by
  simp [finiteConditionalEdge, Real.sqrt_eq_zero_of_nonpos hH]

/-- The conditional edge is an interior zero, with negative values below and positive values
above it throughout the admissible interval. -/
theorem finiteConditionalEdge_spec {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (x : ℝ) (hx : 0 < x)
    (h : Fin n → ℝ) (hh : ∀ j, 0 ≤ h j) (hH : 0 < ⨆ j, h j) :
    let e := finiteConditionalEdge p x h
    let U := Ioo 0 (Real.sqrt (⨆ j, h j))
    e ∈ U ∧ finiteShiftedEdge p x h e = 0 ∧ ∀ t ∈ U,
      (finiteShiftedEdge p x h t < 0 ↔ t < e) ∧ (0 < finiteShiftedEdge p x h t ↔ e < t) := by
  let D := {t : ℝ | t ∈ Ioo 0 (Real.sqrt (⨆ j, h j)) ∧ finiteShiftedEdge p x h t = 0}
  obtain ⟨e, he, huniq⟩ := finiteShiftedEdge_existsUnique_zero hn hp x hx h hh hH
  have hleast : IsLeast D e := ⟨he, fun t ht ↦ (huniq t ht).ge⟩
  have hsel : finiteConditionalEdge p x h = e := hleast.csInf_eq
  dsimp only
  rw [hsel]
  refine ⟨he.1, he.2, ?_⟩
  intro t ht
  have hm := finiteShiftedEdge_strictMonoOn hn hp x h hx.le hh
  rw [← he.2]
  exact ⟨hm.lt_iff_lt ht he.1, hm.lt_iff_lt he.1 ht⟩

/-- The sample conditional edge exists for either centering whenever the observed ridge
hat spectrum has a positive largest eigenvalue. All sample quantities use the divisor n. -/
theorem ridgeHat_finiteConditionalEdge {n p q : ℕ} {Ω : Type*} (hn : 0 < n) (hp : 0 < p)
    (R : Fin n → Ω → EuclideanSpace ℝ (Fin q)) (m : EuclideanSpace ℝ (Fin q))
    (c : Bool) (ω : Ω) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let Y := ccaAnalysisRows R m c ω
    let h := (Matrix.nonneg_iff_posSemidef.mp
      (ridgeHatMatrix_nonneg_le_one n Y hn hy).1).isHermitian.eigenvalues
    0 < (⨆ j, h j) → ∃! t : ℝ, t ∈ Ioo 0 (Real.sqrt (⨆ j, h j)) ∧
      finiteShiftedEdge p x h t = 0 := by
  intro Y h hH
  exact finiteShiftedEdge_existsUnique_zero hn hp x hx h
    (Matrix.nonneg_iff_posSemidef.mp (ridgeHatMatrix_nonneg_le_one n Y hn hy).1).eigenvalues_nonneg hH

end Papers.arxiv_2612_50207
