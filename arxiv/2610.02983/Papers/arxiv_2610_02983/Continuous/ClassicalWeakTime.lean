module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Continuous.TimeInterval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Classical H-valued trajectories supply the genuine distributional
identity. This is used for approximants only, not imposed on B1 solutions. -/
public noncomputable section

open MeasureTheory Set
open scoped ContDiff
namespace Papers.arxiv_2610_02983
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

namespace TimeGrid
variable (g : TimeGrid)

theorem timeIntegral_eq_intervalIntegral [CompleteSpace H] (f : ℝ → H) :
    (∫ t, f t ∂g.timeMeasure) = ∫ t in 0..g.period, f t := by
  rw [intervalIntegral.integral_of_le g.period_pos.le]
  have hμ : g.timeMeasure = volume.restrict (Ioc 0 g.period) := restrict_Ioo_eq_restrict_Ioc
  classical
  let I (μ : Measure ℝ) := if hi : Integrable f μ then L1.integral (hi.toL1 f) else 0
  have hI (μ : Measure ℝ) : (∫ t, f t ∂μ) = I μ := by
    by_cases hi : Integrable f μ
    · simpa only [I, dite_eq_left hi] using integral_eq f hi
    · simp only [I, dite_eq_right hi, integral_undef hi]
  exact (hI _).trans ((congrArg I hμ).trans (hI _).symm)

theorem memLp_of_continuousOn {f : ℝ → H} (hf : ContinuousOn f (Icc 0 g.period)) :
    MemLp f 2 g.timeMeasure := by
  let p : g.TracePath (H := H) := ⟨(Icc 0 g.period).domRestrict f,
    continuousOn_iff_continuous_domRestrict.mp hf⟩
  apply (g.pathL2_memLp p).ae_eq
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact g.clampPath_on p t ⟨ht.1.le, ht.2.le⟩
end TimeGrid
end Papers.arxiv_2610_02983

namespace Papers.arxiv_2610_02983
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Interior classical differentiability implies the original Bochner weak
identity. Endpoints require only H continuity; derivative integrability is explicit. -/
theorem HasWeakTimeDerivative.of_hasDerivAt {g : TimeGrid} {u du : ℝ → H}
    (hu : ContinuousOn u (Icc 0 g.period))
    (hd : ∀ t ∈ Ioo 0 g.period, HasDerivAt u (du t) t)
    (hi : IntervalIntegrable du volume 0 g.period) : HasWeakTimeDerivative g u du := by
  intro φ hs _ hsup
  have hzero : φ 0 = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl 0) (hsup h).1)
  have hperiod : φ g.period = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl g.period) (hsup h).2)
  have he := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
    hs.continuous.continuousOn
    (show ContinuousOn u (uIcc 0 g.period) by simpa only [uIcc_of_le g.period_pos.le] using hu)
    (fun t _ => (hs.differentiable (by simp) t).hasDerivAt)
    (fun t ht => hd t (by
      simpa only [min_eq_left g.period_pos.le, max_eq_right g.period_pos.le] using ht))
    (hs.continuous_deriv (by simp)).continuousOn.intervalIntegrable hi
  rw [hzero, hperiod, zero_smul, zero_smul, sub_self, zero_sub] at he
  rw [g.timeIntegral_eq_intervalIntegral, g.timeIntegral_eq_intervalIntegral]
  have hn := congrArg Neg.neg he
  simpa only [neg_neg] using hn.symm
end Papers.arxiv_2610_02983
