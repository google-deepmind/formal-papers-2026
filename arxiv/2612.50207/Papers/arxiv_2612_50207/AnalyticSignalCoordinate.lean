/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CriticalCorrelationDerivative
public import Papers.arxiv_2612_50207.PerformanceCoordinate
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Tactic

/-! # Local analytic continuation of the signal coordinate in Proposition A.2 -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Set Filter
open scoped Topology ContDiff

private theorem performanceCoordinate_eq_min_of_signal
    {g k ρ : ℝ} {p : ℝ × ℝ} {w : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) (hw : 0 < w)
    (hroot : scalarCriticalSquaredCorrelation g k p.1 p.2 w = ρ^2) :
    performanceCoordinate g k ρ p = min (stationaryPoint g k p) w := by
  have ha := scalarCriticalSquaredCorrelation_strictAntiOn hg hk hx hy
  have he := (stationaryPoint_spec hg hk hx hy).1
  by_cases h : stationaryPoint g k p ≤ w
  · have hsub := hroot.symm.trans_le (ha.antitoneOn he hw h)
    rw [performanceCoordinate_eq_stationary hsub, min_eq_left h]
  · have hw' := lt_of_not_ge h
    have hsup := (ha hw he hw').trans_eq hroot
    obtain ⟨hW,hR⟩ := performanceCoordinate_outlier_spec hg hk hx hy hsup
    rw [min_eq_right hw'.le]
    exact ha.injOn hW.1 hw (hR.trans hroot.symm)

/-- Every positive solution of the signal equation has a local analytic continuation
in the two positive penalties. The selected coordinate is the smaller of this solution
and the stationary coordinate, including at a detection threshold. -/
theorem exists_analytic_signalCoordinate
    {g k ρ : ℝ} {p : ℝ × ℝ} {w : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) (hw : 0 < w)
    (hroot : scalarCriticalSquaredCorrelation g k p.1 p.2 w = ρ^2) :
    ∃ ψ : (ℝ × ℝ) → ℝ, AnalyticAt ℝ ψ p ∧ ψ p = w ∧
      ∀ᶠ z in 𝓝 p, 0 < ψ z ∧ scalarCriticalSquaredCorrelation g k z.1 z.2 (ψ z) = ρ^2 ∧
        performanceCoordinate g k ρ z = min (stationaryPoint g k z) (ψ z) := by
  let H (z : (ℝ × ℝ) × ℝ) := scalarCriticalSquaredCorrelation g k z.1.1 z.1.2 z.2
  have hH : ContDiffAt ℝ ω H (p,w) :=
    (scalarCriticalSquaredCorrelation_joint_analyticAt hg hk hx hy hw).contDiffAt
  have hω : (ω : ℕ∞ω) ≠ 0 := by simp
  let d := deriv (scalarCriticalSquaredCorrelation g k p.1 p.2) w
  have hd : d ≠ 0 := (scalarCriticalSquaredCorrelation_deriv_neg hg hk hx hy hw).ne
  have hs : HasFDerivAt (fun a ↦ H (p,a))
      (fderiv ℝ H (p,w) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ) w :=
    (hH.differentiableAt hω).hasFDerivAt.comp w (hasFDerivAt_prodMk_right (𝕜 := ℝ) p w)
  have hscalar : HasDerivAt (fun a ↦ H (p,a)) d w :=
    (differentiableAt_of_deriv_ne_zero hd).hasDerivAt
  have hi : (fderiv ℝ H (p,w) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible :=
    ⟨_, (hs.unique (hscalar.hasFDerivAt_equiv hd)).symm⟩
  let ψ := hH.implicitFunction hω hi
  have hψ : AnalyticAt ℝ ψ p := (hH.contDiffAt_implicitFunction hω hi).analyticAt
  have hbase : ψ p = w := hH.implicitFunction_apply_self hω hi
  refine ⟨ψ, hψ, hbase, ?_⟩
  have hpos : Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ∈ 𝓝 p :=
    (isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hx, hy⟩
  have hψpos := hψ.continuousAt.tendsto.eventually_const_lt (hbase.symm ▸ hw : 0 < ψ p)
  filter_upwards [hpos, hψpos, hH.eventually_apply_implicitFunction hω hi] with z hz hw' hzroot
  have hr : scalarCriticalSquaredCorrelation g k z.1 z.2 (ψ z) = ρ^2 := hzroot.trans hroot
  exact ⟨hw', hr, performanceCoordinate_eq_min_of_signal hg hk hz.1 hz.2 hw' hr⟩

end Papers.arxiv_2612_50207.SphericalDesign
