/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.AncillaKernelLimit
public import Papers.arxiv_2611_30220.AncillaKernelBound
public import Papers.arxiv_2611_30220.SubentropyIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Integrating the difference of the replicated factors for two normalized spectra. -/
public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace Papers.arxiv_2611_30220.AncillaLimit
open Representations (inverse_power)

/-- The common leading term cancels for spectra of the same total mass one. -/
theorem replicated_difference_integral_tendsto {I J : Type*} [Fintype I] [Fintype J]
    (w : I → ℝ) (v : J → ℝ) (hw : ∀ i, 0 ≤ w i) (hv : ∀ j, 0 ≤ v j)
    (sw : ∑ i, w i = 1) (sv : ∑ j, v j = 1) :
    Tendsto (fun k : ℕ ↦ ∫ t in Ioi (0 : ℝ),
      ((k + 1 : ℕ) : ℝ) * (replicatedFactor w k t - replicatedFactor v k t) / t ^ 2)
      atTop (𝓝 (((∑ i, w i ^ 2) - ∑ j, v j ^ 2) / 2)) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F (k : ℕ) (t : ℝ) :=
    ((k + 1 : ℕ) : ℝ) * (replicatedFactor w k t - replicatedFactor v k t) / t ^ 2
  let c := ((∑ i, w i ^ 2) - ∑ j, v j ^ 2) / 2
  let g (t : ℝ) := 8 / (1 + t) ^ 2
  have hg : Integrable g μ := by
    have hi : Integrable (fun t : ℝ ↦ 1 / (1 + t) ^ 2) μ := by
      change IntegrableOn (fun t : ℝ ↦ 1 / (1 + t) ^ 2) (Ioi (0 : ℝ))
      simpa [add_comm] using (inverse_power 1 (by norm_num) 0).1
    simpa only [g, div_eq_mul_inv, one_mul] using hi.const_mul 8
  have hmeas : ∀ᶠ k in atTop, AEStronglyMeasurable (F k) μ :=
    .of_forall fun k ↦ by apply Measurable.aestronglyMeasurable; unfold F replicatedFactor; fun_prop
  have hbound : ∀ᶠ k in atTop, ∀ᵐ t ∂μ, ‖F k t‖ ≤ g t := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    let a := ((k + 1 : ℕ) : ℝ) * (replicatedFactor w k t - Real.exp (-t)) / t ^ 2
    let b := ((k + 1 : ℕ) : ℝ) * (replicatedFactor v k t - Real.exp (-t)) / t ^ 2
    have hf : F k t = a - b := by dsimp only [F, a, b]; ring
    rw [hf, Real.norm_eq_abs]
    calc
      |a - b| ≤ |a| + |b| := abs_sub _ _
      _ ≤ 4 / (1+t)^2 + 4 / (1+t)^2 := add_le_add
        (replicatedFactor_centered_bound w hw sw hk ht)
          (replicatedFactor_centered_bound v hv sv hk ht)
      _ = g t := by dsimp [g]; ring
  have hpoint : ∀ᵐ t ∂μ, Tendsto (fun k ↦ F k t) atTop (𝓝 (c * Real.exp (-t))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h := (replicatedFactor_centered_tendsto w hw sw ht).sub
      (replicatedFactor_centered_tendsto v hv sv ht)
    convert h using 1
    · funext k
      dsimp only [F, Pi.sub_apply]
      ring
    · congr 1
      dsimp only [c]
      ring
  have h := tendsto_integral_filter_of_dominated_convergence g hmeas hbound hg hpoint
  have he : (∫ t, c * Real.exp (-t) ∂μ) = c := by
    change (∫ t in Ioi (0 : ℝ), c * Real.exp (-t)) = c
    rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  rwa [he] at h

end Papers.arxiv_2611_30220.AncillaLimit
