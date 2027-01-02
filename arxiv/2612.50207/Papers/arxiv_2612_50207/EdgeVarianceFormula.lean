/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.LogSpectralPartial
public import Papers.arxiv_2612_50207.SmoothFullRootLimit
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! # Limiting score variances at and below the detection threshold -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter Set
open scoped Topology

/-- At and below the detection threshold, each variance is minus one half
of the corresponding partial derivative of log q with the edge coordinate held fixed. -/
theorem edge_variance_formula (j : Bool) {g k ρ : ℝ} {p : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2)
    (hsub : ρ^2 ≤ scalarCriticalSquaredCorrelation g k p.1 p.2 (stationaryPoint g k p)) :
    let w := stationaryPoint g k p;
    -penaltyPartial j (fun z ↦ Real.log (fullRootLimit g k ρ z)) p =
      -(1/2 : ℝ) * penaltyPartial j (fun z ↦ Real.log (scalarSpectralSq g k z.1 z.2 w)) p := by
  let W := stationaryPoint g k
  obtain ⟨hw,hstat⟩ := stationaryPoint_spec hg hk hx hy
  have hW := stationaryPoint_analyticOnNhd hg hk p ⟨hx,hy⟩
  have hroot :
      penaltyPartial j (fun z ↦ Real.log (fullRootLimit g k ρ z)) p =
        penaltyPartial j (fun z ↦ Real.log (candidateEdgeValues g k z).1) p := by
    rcases lt_or_eq_of_le hsub with hlt | heq
    · have hC := (scalarCriticalSquaredCorrelation_joint_analyticAt hg hk hx hy hw).fun_comp_of_eq
          (show AnalyticAt ℝ (fun z ↦ (z,W z)) p from
            (contDiffAt_id.prodMk hW.contDiffAt).analyticAt)
          rfl
      apply penaltyPartial_congr j
      filter_upwards [hC.continuousAt.tendsto.eventually_const_lt hlt] with z hz
      change Real.log (scalarSpectral g k z.1 z.2 (performanceCoordinate g k ρ z)) =
        Real.log (scalarSpectral g k z.1 z.2 (W z))
      rw [performanceCoordinate_eq_stationary hz.le]
    · have hf := (fullRootLimit_contDiffAt_one (ρ := ρ) hg hk hx hy).2.differentiableAt one_ne_zero
      have he := (candidateEdgeValues_analyticOnNhd hg hk p ⟨hx,hy⟩).differentiableAt.fst
      exact penaltyPartial_eq_of_fderiv_eq j hf
        (he.log (candidateEdgeValues_spec hg hk hx hy).1.1.ne')
        (log_fullRootLimit_fderiv_eq_log_edge hg hk hx hy heq.symm)
  have hzero : deriv (fun a ↦ Real.log (scalarSpectralSq g k p.1 p.2 a)) (W p) = 0 := by
    have hq := (scalarSpectralSq_analyticAt hg hk hx hy hw).differentiableAt
    have hp := Real.sqrt_pos.mp (scalar_dyson_solution hg hk hx hy hw).1
    rw [deriv.log hq hp.ne', hstat, zero_div]
  rw [hroot]
  change -penaltyPartial j (fun z ↦ Real.log (scalarSpectral g k z.1 z.2 (W z))) p = _
  rw [penaltyPartial_log_spectral_graph j hg hk hx hy hw hW.differentiableAt, hzero,
    zero_mul, add_zero, neg_mul]

end Papers.arxiv_2612_50207.SphericalDesign
