/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OutlierScoreCovariance
public import Papers.arxiv_2612_50207.ContinuousFullRootLimit
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-! # Continuity of the limiting fresh-score covariance in Proposition A.2 -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Set
open scoped Topology ContDiff

/-- The limiting cross-covariance of the two fitted scores, as a function of the penalties. -/
noncomputable def limitingScoreCovariance (g k ρ : ℝ) (p : ℝ × ℝ) : ℝ :=
  if scalarCriticalSquaredCorrelation g k p.1 p.2 (stationaryPoint g k p) < ρ^2 then
    outlierScoreCovariance g k ρ p else 0

variable {g k ρ : ℝ} {p : ℝ × ℝ}

theorem limitingScoreCovariance_of_above_threshold
    (hsup : scalarCriticalSquaredCorrelation g k p.1 p.2 (stationaryPoint g k p) < ρ^2) :
    limitingScoreCovariance g k ρ p = outlierScoreCovariance g k ρ p := ite_eq_left hsup

theorem limitingScoreCovariance_of_le_critical
    (hsub : ρ^2 ≤ scalarCriticalSquaredCorrelation g k p.1 p.2 (stationaryPoint g k p)) :
    limitingScoreCovariance g k ρ p = 0 := ite_eq_right (not_lt.mpr hsub)

/-- At and below the threshold, the chosen coordinate is stationary, so the factor
`L_w` in the informative expression vanishes there as well. -/
theorem limitingScoreCovariance_eq_formula
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) :
    limitingScoreCovariance g k ρ p = outlierScoreCovariance g k ρ p := by
  by_cases hsub : ρ^2 ≤ scalarCriticalSquaredCorrelation g k p.1 p.2 (stationaryPoint g k p)
  · obtain ⟨hw,hstat⟩ := stationaryPoint_spec hg hk hx hy
    have hq := (scalarSpectralSq_analyticAt hg hk hx hy hw).differentiableAt
    have hp := Real.sqrt_pos.mp (scalar_dyson_solution hg hk hx hy hw).1
    have hzero := (hq.hasDerivAt.log hp.ne').deriv
    rw [hstat,zero_div] at hzero
    simp only [limitingScoreCovariance_of_le_critical hsub, outlierScoreCovariance,
      performanceCoordinate_eq_stationary hsub, hzero, zero_div, mul_zero]
  · exact limitingScoreCovariance_of_above_threshold (lt_of_not_ge hsub)

/-- The scalar-coordinate partial derivative of a jointly continuously differentiable
function is continuous in the coordinate and the penalties. -/
private theorem scalarPartial_continuousAt {F : (ℝ × ℝ) × ℝ → ℝ} {a : (ℝ × ℝ) × ℝ}
    (hF : ContDiffAt ℝ 1 F a) :
    ContinuousAt (fun z : (ℝ × ℝ) × ℝ ↦ deriv (fun w ↦ F (z.1,w)) z.2) a := by
  have hd : ContinuousAt (fun z ↦ fderiv ℝ F z (0,1)) a :=
    (hF.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  apply hd.congr_of_eventuallyEq
  filter_upwards [hF.eventually (by norm_num)] with z hz
  have hpair : HasDerivAt (fun w : ℝ ↦ (z.1,w)) (0,1) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  exact ((hz.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt z.2 hpair).deriv

/-- The limiting cross-covariance is jointly continuous in the pair of positive ridge
penalties, including when the canonical signal is exactly at the detection threshold. -/
theorem limitingScoreCovariance_continuousAt
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) :
    ContinuousAt (limitingScoreCovariance g k ρ) p := by
  let W := performanceCoordinate g k ρ
  let s (z : ℝ × ℝ) := scalarSpectral g k z.1 z.2 (W z)
  let Q (z : (ℝ × ℝ) × ℝ) := scalarSpectralSq g k z.1.1 z.1.2 z.2
  let C (z : (ℝ × ℝ) × ℝ) := scalarCriticalSquaredCorrelation g k z.1.1 z.1.2 z.2
  have hw : 0 < W p := (performanceCoordinate_spec hg hk hx hy).1
  have hs : 0 < s p := (scalar_dyson_solution hg hk hx hy hw).1
  have hc : 0 < C (p,W p) := by
    apply div_pos (mul_pos (mul_pos hg hk) (by linarith only [hw]))
    exact mul_pos (mul_pos hw (sub_pos.mpr (lt_min_iff.mp (scalar_root_spec hg hx hw.le).2.1).1))
      (sub_pos.mpr (lt_min_iff.mp (scalar_root_spec hk hy hw.le).2.1).1)
  have hW : ContinuousAt W p := performanceCoordinate_continuousAt hg hk hx hy
  have hgraph := continuousAt_id.prodMk hW
  have hs' : ContinuousAt s p :=
    (scalarSpectral_joint_analyticAt hg hk hx hy hw).continuousAt.comp
      (f := fun z : ℝ × ℝ ↦ (z,W z)) hgraph
  have hx' : ContinuousAt (fun z : ℝ × ℝ ↦ scalarXi g z.1 (W z)) p :=
    (scalarXi_joint_analyticAt hg hx hw.le).continuousAt.comp
      (f := fun z : ℝ × ℝ ↦ (z.1,W z)) (continuous_fst.continuousAt.prodMk hW)
  have hy' : ContinuousAt (fun z : ℝ × ℝ ↦ scalarXi k z.2 (W z)) p :=
    (scalarXi_joint_analyticAt hk hy hw.le).continuousAt.comp
      (f := fun z : ℝ × ℝ ↦ (z.2,W z)) (continuous_snd.continuousAt.prodMk hW)
  have hQ : ContDiffAt ℝ 1 Q (p,W p) :=
    (scalarSpectralSq_joint_analyticAt hg hk hx hy hw).contDiffAt
  have hC : ContDiffAt ℝ 1 C (p,W p) :=
    (scalarCriticalSquaredCorrelation_joint_analyticAt hg hk hx hy hw).contDiffAt
  have hdL := (scalarPartial_continuousAt (hQ.log (Real.sqrt_pos.mp hs).ne')).comp
    (f := fun z : ℝ × ℝ ↦ (z,W z)) hgraph
  have hdR := (scalarPartial_continuousAt (hC.log hc.ne')).comp
    (f := fun z : ℝ × ℝ ↦ (z,W z)) hgraph
  obtain ⟨hR,hneg⟩ := log_scalarCriticalSquaredCorrelation_hasDerivAt hg hk hx hy hw
  have hu : ContinuousAt (outlierScoreCovariance g k ρ) p :=
    ((((hx'.div hs' hs.ne').mul (hy'.div hs' hs.ne')).mul hs').div
      (continuousAt_const.mul hW) (mul_pos zero_lt_two hw).ne').mul
      (hdL.div hdR (hR.deriv.trans_lt hneg).ne)
  apply hu.congr_of_eventuallyEq
  filter_upwards [(isOpen_Ioi.prod isOpen_Ioi).mem_nhds (show p ∈ Ioi 0 ×ˢ Ioi 0 from ⟨hx,hy⟩)]
    with z hz
  exact limitingScoreCovariance_eq_formula hg hk hz.1 hz.2

end Papers.arxiv_2612_50207.SphericalDesign
