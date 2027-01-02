/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.ContinuousMap.Units

/-! # The resolvent kernel above a confined spectrum -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Set

/-- Identity function on the spectral interval as a continuous real function. -/
def spectralCoordinate (b : ℝ) : C(Icc (-1 : ℝ) b, ℝ) :=
  ⟨Subtype.val, continuous_subtypeVal⟩

/-- The resolvent kernel, viewed as a continuous function on the possible
noise roots. Its value at a shift above the interval is given below. -/
noncomputable def stieltjesKernel (b t : ℝ) : C(Icc (-1 : ℝ) b, ℝ) :=
  Ring.inverse (ContinuousMap.const _ t - spectralCoordinate b)

private theorem stieltjesDenominator_isUnit {b t : ℝ} (ht : b < t) :
    IsUnit (ContinuousMap.const _ t - spectralCoordinate b) := by
  apply ContinuousMap.isUnit_iff_forall_ne_zero _ |>.mpr
  exact fun d ↦ sub_ne_zero.mpr (d.property.2.trans_lt ht).ne'

theorem stieltjesKernel_apply {b t : ℝ} (ht : b < t) (d : Icc (-1 : ℝ) b) :
    stieltjesKernel b t d = (t - (d : ℝ))⁻¹ := by
  rw [← one_div, eq_div_iff (sub_ne_zero.mpr (d.property.2.trans_lt ht).ne')]
  exact congrArg (fun f : C(Icc (-1 : ℝ) b, ℝ) ↦ f d)
    (Ring.inverse_mul_cancel _ (stieltjesDenominator_isUnit ht))

/-- As the shift varies above the interval, the kernel is real analytic in
the uniform norm. Composing with any bounded linear functional preserves this
analyticity. -/
theorem analyticAt_stieltjesKernel {b t : ℝ} (ht : b < t) :
    AnalyticAt ℝ (stieltjesKernel b) t := by
  have h := (ContinuousLinearMap.const (R := ℝ) (M := ℝ) (Icc (-1 : ℝ) b)).analyticAt t
  exact AnalyticAt.comp (f := fun s : ℝ ↦ ContinuousMap.const _ s - spectralCoordinate b)
    (analyticOnNhd_inverse (𝕜 := ℝ) _ (stieltjesDenominator_isUnit ht))
    (h.sub (analyticAt_const (v := spectralCoordinate b)))

end Papers.arxiv_2612_50207.SphericalDesign
