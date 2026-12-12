/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.AncillaKernelLimit
public import Papers.arxiv_2611_30220.AncillaKernelBound
public import Papers.arxiv_2611_30220.SubentropyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Integrating the difference of the replicated factors for two normalized spectra. -/
public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace Papers.arxiv_2611_30220.AncillaLimit
open Representations (inverse_power)

private def kernelDifference {I J : Type*} [Fintype I] [Fintype J]
    (w : I → ℝ) (v : J → ℝ) (k : ℕ) (t : ℝ) :=
  ((k + 1 : ℕ) : ℝ) * (replicatedFactor w k t - replicatedFactor v k t) / t ^ 2

private def kernelEnvelope (t : ℝ) := 8 / (1 + t) ^ 2

private theorem kernelEnvelope_integrable : IntegrableOn kernelEnvelope (Ioi (0 : ℝ)) := by
  have hi : IntegrableOn (fun t : ℝ ↦ 1 / (1 + t) ^ 2) (Ioi (0 : ℝ)) := by
    simpa [add_comm] using (inverse_power 1 (by norm_num) 0).1
  unfold kernelEnvelope
  simpa only [IntegrableOn, div_eq_mul_inv, one_mul] using hi.const_mul 8

private theorem kernelDifference_bound {I J : Type*} [Fintype I] [Fintype J]
    (w : I → ℝ) (v : J → ℝ) (hw : ∀ i, 0 ≤ w i) (hv : ∀ j, 0 ≤ v j)
    (sw : ∑ i, w i = 1) (sv : ∑ j, v j = 1) {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) :
    ‖kernelDifference w v k t‖ ≤ kernelEnvelope t := by
  let a := ((k + 1 : ℕ) : ℝ) * (replicatedFactor w k t - Real.exp (-t)) / t ^ 2
  let b := ((k + 1 : ℕ) : ℝ) * (replicatedFactor v k t - Real.exp (-t)) / t ^ 2
  have hf : kernelDifference w v k t = a - b := by dsimp only [kernelDifference, a, b]; ring
  rw [hf, Real.norm_eq_abs]
  calc
    |a - b| ≤ |a| + |b| := abs_sub _ _
    _ ≤ 4 / (1+t)^2 + 4 / (1+t)^2 := add_le_add
      (replicatedFactor_centered_bound w hw sw hk ht)
        (replicatedFactor_centered_bound v hv sv hk ht)
    _ = kernelEnvelope t := by dsimp [kernelEnvelope]; ring

private theorem kernelDifference_tendsto {I J : Type*} [Fintype I] [Fintype J]
    (w : I → ℝ) (v : J → ℝ) (hw : ∀ i, 0 ≤ w i) (hv : ∀ j, 0 ≤ v j)
    (sw : ∑ i, w i = 1) (sv : ∑ j, v j = 1) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k ↦ kernelDifference w v k t) atTop
      (𝓝 ((((∑ i, w i ^ 2) - ∑ j, v j ^ 2) / 2) * Real.exp (-t))) := by
  have h := (replicatedFactor_centered_tendsto w hw sw ht).sub
    (replicatedFactor_centered_tendsto v hv sv ht)
  convert h using 1
  · funext k
    dsimp only [kernelDifference, Pi.sub_apply]
    ring
  · congr 1
    ring

/-- The common leading term cancels for spectra of the same total mass one. -/
theorem replicated_difference_integral_tendsto {I J : Type*} [Fintype I] [Fintype J]
    (w : I → ℝ) (v : J → ℝ) (hw : ∀ i, 0 ≤ w i) (hv : ∀ j, 0 ≤ v j)
    (sw : ∑ i, w i = 1) (sv : ∑ j, v j = 1) :
    Tendsto (fun k : ℕ ↦ ∫ t in Ioi (0 : ℝ),
      ((k + 1 : ℕ) : ℝ) * (replicatedFactor w k t - replicatedFactor v k t) / t ^ 2)
      atTop (𝓝 (((∑ i, w i ^ 2) - ∑ j, v j ^ 2) / 2)) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let c := ((∑ i, w i ^ 2) - ∑ j, v j ^ 2) / 2
  have hmeas : ∀ᶠ k in atTop, AEStronglyMeasurable (kernelDifference w v k) μ :=
    .of_forall fun k ↦ by
      apply Measurable.aestronglyMeasurable
      unfold kernelDifference replicatedFactor
      fun_prop
  have hbound : ∀ᶠ k in atTop, ∀ᵐ t ∂μ, ‖kernelDifference w v k t‖ ≤ kernelEnvelope t := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact kernelDifference_bound w v hw hv sw sv hk ht
  have hpoint : ∀ᵐ t ∂μ,
      Tendsto (fun k ↦ kernelDifference w v k t) atTop (𝓝 (c * Real.exp (-t))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact kernelDifference_tendsto w v hw hv sw sv ht
  have h := tendsto_integral_filter_of_dominated_convergence kernelEnvelope hmeas hbound
    kernelEnvelope_integrable hpoint
  have he : (∫ t, c * Real.exp (-t) ∂μ) = c := by
    dsimp only [μ]
    rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  rwa [he] at h

end Papers.arxiv_2611_30220.AncillaLimit
