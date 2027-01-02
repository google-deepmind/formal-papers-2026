/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.AnalyticEdgeValues
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Global minimum of the squared spectral parameter -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Set

/-- Every positive trial coordinate gives an upper bound on the squared candidate edge. -/
theorem candidateEdge_sq_le_scalarSpectralSq {g k x y w : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) (hw : 0 < w) :
    (candidateEdgeValues g k (x, y)).1 ^ 2 ≤ scalarSpectralSq g k x y w := by
  let q := scalarSpectralSq g k x y
  obtain ⟨a, ha, hleft, hright⟩ := exists_stationary_deriv_sign hg hk hx hy
  have hlevel : (candidateEdgeValues g k (x, y)).1 ^ 2 = q a := by
    change (Real.sqrt (q (stationaryPoint g k (x, y)))) ^ 2 = q a
    rw [show stationaryPoint g k (x, y) = a from ha.csInf_eq]
    exact Real.sq_sqrt (Real.sqrt_pos.mp (scalar_dyson_solution hg hk hx hy ha.1.1).1).le
  rw [hlevel]
  have hc {u v : ℝ} (hu : 0 < u) : ContinuousOn q (Icc u v) := fun z hz ↦
    (scalarSpectralSq_analyticAt hg hk hx hy (hu.trans_le hz.1)).continuousAt.continuousWithinAt
  rcases le_total w a with h | h
  · have hm : StrictAntiOn q (Icc w a) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc w a) (hc hw)
      intro z hz
      rw [interior_Icc] at hz
      exact hleft z ⟨hw.trans hz.1, hz.2⟩
    exact hm.antitoneOn ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
  · have hm : StrictMonoOn q (Icc a w) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc a w) (hc ha.1.1)
      intro z hz
      rw [interior_Icc] at hz
      exact hright z hz.1
    exact hm.monotoneOn ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h

end Papers.arxiv_2612_50207.SphericalDesign
