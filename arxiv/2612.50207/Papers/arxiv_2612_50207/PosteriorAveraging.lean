/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Kernel.Disintegration.Integral
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-! # Averaging over the data and the posterior directions -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open MeasureTheory ProbabilityTheory

variable {Θ D : Type*} [MeasurableSpace Θ] [MeasurableSpace D]

/-- Draw a parameter from the prior and observations from its sampling law.
The observations are placed first so that the conditional kernel is the posterior. -/
noncomputable def dataParameterLaw (π : Measure Θ) (L : Kernel Θ D) : Measure (D × Θ) :=
  (π ⊗ₘ L).map Prod.swap

instance (π : Measure Θ) [IsProbabilityMeasure π] (L : Kernel Θ D) [IsMarkovKernel L] :
    IsProbabilityMeasure (dataParameterLaw π L) :=
  (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance

/-- A nonnegative statistic with the same sampling mean at each parameter has that
joint mean. Integrating its posterior mean over the data gives the same value. -/
theorem posterior_average_of_sampling_mean [StandardBorelSpace Θ] [Nonempty Θ]
    (π : Measure Θ) [IsProbabilityMeasure π] (L : Kernel Θ D) [IsMarkovKernel L]
    (f : D × Θ → ℝ) (hf : Measurable f) (hpos : ∀ x, 0 ≤ f x) (m : ℝ)
    (hs : ∀ᵐ θ ∂π, Integrable (fun d ↦ f (d,θ)) (L θ) ∧ (∫ d, f (d,θ) ∂L θ) = m) :
    let J := dataParameterLaw π L
    Integrable f J ∧ (∫ x, f x ∂J) = m ∧
      (∫ d, ∫ θ, f (d,θ) ∂J.condKernel d ∂J.fst) = m := by
  let g := f ∘ Prod.swap
  have hi : Integrable g (π ⊗ₘ L) := by
    apply (Measure.integrable_compProd_iff (hf.comp measurable_swap).aestronglyMeasurable).2
    refine ⟨hs.mono (fun _ h ↦ h.1), (integrable_const m).congr ?_⟩
    filter_upwards [hs] with θ hθ
    change m = ∫ d, ‖f (d,θ)‖ ∂L θ
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hpos _)] using hθ.2.symm
  have hj : Integrable f (dataParameterLaw π L) :=
    (integrable_map_measure hf.aestronglyMeasurable measurable_swap.aemeasurable).2 hi
  have hav : (∫ x, f x ∂dataParameterLaw π L) = m := calc
    _ = ∫ x, g x ∂(π ⊗ₘ L) := integral_map measurable_swap.aemeasurable hf.aestronglyMeasurable
    _ = ∫ θ, ∫ d, f (d,θ) ∂L θ ∂π := Measure.integral_compProd hi
    _ = ∫ _ : Θ, m ∂π := integral_congr_ae (hs.mono fun _ h ↦ h.2)
    _ = m := by simp
  exact ⟨hj, hav, (Measure.integral_condKernel hj).trans hav⟩

/-- Cauchy–Schwarz on a probability space bounds the mean square root by the
square root of the mean. The conclusion also supplies integrability of the root. -/
theorem integrable_sqrt_mean_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ)
    (hi : Integrable f μ) (hn : ∀ x, 0 ≤ f x) :
    Integrable (fun x ↦ Real.sqrt (f x)) μ ∧
      (∫ x, Real.sqrt (f x) ∂μ) ≤ Real.sqrt (∫ x, f x ∂μ) := by
  have hs : (fun x ↦ Real.sqrt (f x) ^ 2) = f := funext fun x ↦ Real.sq_sqrt (hn x)
  have hL : MemLp (fun x ↦ Real.sqrt (f x)) 2 μ :=
    (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hi.1)).2
      (by simpa only [hs] using hi)
  have hv := variance_nonneg (fun x ↦ Real.sqrt (f x)) μ
  rw [variance_eq_sub hL] at hv
  simp only [Pi.pow_apply, Real.sq_sqrt (hn _)] at hv
  exact ⟨hL.integrable (by norm_num), Real.le_sqrt_of_sq_le (sub_nonneg.mp hv)⟩

end Papers.arxiv_2612_50207
