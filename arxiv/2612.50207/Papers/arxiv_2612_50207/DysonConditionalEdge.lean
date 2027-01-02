/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CompanionMPTransform
public import Papers.arxiv_2612_50207.DysonHatAlgebra
public import Papers.arxiv_2612_50207.DysonHatStationarity

/-! # Equality of the conditional Schur edge and the two-view Dyson edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Set MeasureTheory

/-- At positive aspect ratios and penalties, the conditional Schur center is the bulk
edge obtained at the unique positive stationary point of the two-view Dyson curve. -/
theorem companionConditionalEdge_eq_candidateEdge {g k x y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) :
    companionConditionalEdge g k x y = (candidateEdgeValues g k (x,y)).1 := by
  let _ : IsProbabilityMeasure (companionMarchenkoPastur k) :=
    companionMarchenkoPastur_isProbabilityMeasure hk
  apply companionConditionalEdge_eq_candidate_of_hat_zero hg hk hx hy
  intro l t v hl ht hH hv hzero
  exact hat_zero_scalarSpectralSq_of_resolventQuadratic hg hk hl hy ht hH hv
    (fun _ hd ↦ companionMarchenkoPastur_resolvent_quadratic hk hy hd) hzero

/-- The two-view edge lies strictly inside the interval of the one-view equation and is
its unique zero. The signs on either side characterize its position throughout the interval. -/
theorem candidateEdge_shiftedEdge_spec {g k x y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) :
    let e := (candidateEdgeValues g k (x,y)).1
    let U := Ioo 0 (Real.sqrt (companionHatEdge k y))
    let L := companionShiftedEdge g k x y
    e ∈ U ∧ L e = 0 ∧ ∀ t ∈ U, (L t < 0 ↔ t < e) ∧ (0 < L t ↔ e < t) := by
  rw [← companionConditionalEdge_eq_candidateEdge hg hk hx hy]
  exact companionConditionalEdge_spec hg hk hx hy

end Papers.arxiv_2612_50207.SphericalDesign
