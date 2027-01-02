/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.LogSpectralPartial
public import Papers.arxiv_2612_50207.SmoothFullRootLimit
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! # The two limiting score variances above the detection threshold -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter Set
open scoped Topology

/-- Above threshold, the scalar signal equation determines the penalty derivative of the
selected coordinate. Substitution gives the informative variance in Proposition A.2 for
either view, with all partial derivatives evaluated at that same coordinate. -/
theorem outlier_variance_formula (j : Bool) {g k ρ : ℝ} {p : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2)
    (hsup : scalarCriticalSquaredCorrelation g k p.1 p.2 (stationaryPoint g k p) < ρ^2) :
    let w := performanceCoordinate g k ρ p
    let L := fun (z : ℝ × ℝ) (a : ℝ) ↦ Real.log (scalarSpectralSq g k z.1 z.2 a)
    let R := fun (z : ℝ × ℝ) (a : ℝ) ↦ Real.log (scalarCriticalSquaredCorrelation g k z.1 z.2 a)
    (-penaltyPartial j (fun z ↦ Real.log (fullRootLimit g k ρ z)) p) =
      -(1/2 : ℝ) * (penaltyPartial j (fun z ↦ L z w) p -
        deriv (L p) w * (penaltyPartial j (fun z ↦ R z w) p / deriv (R p) w)) := by
  intro w L R
  let W := performanceCoordinate g k ρ
  obtain ⟨hw, hr⟩ := performanceCoordinate_outlier_spec hg hk hx hy hsup
  obtain ⟨ψ, hψ, hbase, hlocal⟩ := exists_analytic_signalCoordinate hg hk hx hy hw.1 hr
  have hbelow : ψ p < stationaryPoint g k p := hbase.symm ▸ hw.2
  have hWψ : W =ᶠ[𝓝 p] ψ := by
    have hedge := (stationaryPoint_analyticOnNhd hg hk p ⟨hx,hy⟩).continuousAt
    filter_upwards [hlocal,hψ.continuousAt.eventually_lt hedge hbelow] with z hz hlt
    exact hz.2.2.trans (min_eq_right hlt.le)
  have hW : DifferentiableAt ℝ W p := hψ.differentiableAt.congr_of_eventuallyEq hWψ
  have hconst : (fun z ↦ R z (W z)) =ᶠ[𝓝 p] fun _ ↦ Real.log (ρ^2) := by
    filter_upwards [hlocal,hWψ] with z hz heq
    rw [heq]
    exact congrArg Real.log hz.2.1
  have hzero : penaltyPartial j (fun z ↦ R z (W z)) p = 0 := by
    rw [penaltyPartial_congr j hconst]
    cases j <;> simp [penaltyPartial]
  have hpos : 0 < scalarCriticalSquaredCorrelation g k p.1 p.2 w := by
    apply div_pos (mul_pos (mul_pos hg hk) (by linarith only [hw.1]))
    exact mul_pos (mul_pos hw.1 (sub_pos.mpr (lt_min_iff.mp (scalar_root_spec hg hx hw.1.le).2.1).1))
      (sub_pos.mpr (lt_min_iff.mp (scalar_root_spec hk hy hw.1.le).2.1).1)
  have hR : DifferentiableAt ℝ (fun u : (ℝ × ℝ) × ℝ ↦ R u.1 u.2) (p,W p) :=
    (scalarCriticalSquaredCorrelation_joint_analyticAt hg hk hx hy hw.1).differentiableAt.log
      hpos.ne'
  have hgraph := penaltyPartial_graph j hR hW
  change penaltyPartial j (fun z ↦ R z (W z)) p = penaltyPartial j (fun z ↦ R z w) p +
    deriv (R p) w * penaltyPartial j W p at hgraph
  obtain ⟨hslope,hneg⟩ := log_scalarCriticalSquaredCorrelation_hasDerivAt hg hk hx hy hw.1
  have hnonzero : deriv (R p) w ≠ 0 := (hslope.deriv.trans_lt hneg).ne
  have hcoord : penaltyPartial j W p = -(penaltyPartial j (fun z ↦ R z w) p / deriv (R p) w) := by
    rw [← neg_div, eq_div_iff hnonzero, mul_comm]
    linarith only [hzero, hgraph]
  have hlog := penaltyPartial_log_spectral_graph j hg hk hx hy hw.1 hW
  change penaltyPartial j (fun z ↦ Real.log (fullRootLimit g k ρ z)) p =
    (1/2 : ℝ) * (penaltyPartial j (fun z ↦ L z w) p + deriv (L p) w * penaltyPartial j W p) at hlog
  rw [hlog, hcoord]
  ring

end Papers.arxiv_2612_50207.SphericalDesign
