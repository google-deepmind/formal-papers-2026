/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PosteriorAveraging
public import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # Bayes' formula for a sampling density given up to a common factor -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {D Θ : Type*} [MeasurableSpace D] [MeasurableSpace Θ]

private theorem dataParameterLaw_eq_product_density
    (π : Measure Θ) [IsProbabilityMeasure π] (L : Kernel Θ D) [IsMarkovKernel L]
    (ν : Measure D) [IsProbabilityMeasure ν] (f : D × Θ → ℝ≥0∞) (hf : Measurable f)
    (hL : ∀ θ, L θ = ν.withDensity (fun d ↦ f (d, θ))) :
    dataParameterLaw π L = (ν.prod π).withDensity f := by
  let g : Θ → D → ℝ≥0∞ := fun θ d ↦ f (d, θ)
  have hg : Measurable (Function.uncurry g) := hf.comp measurable_swap
  let K := (Kernel.const Θ ν).withDensity g
  have hK : K = L := Kernel.ext fun θ ↦ by
    change (Kernel.const Θ ν).withDensity g θ = _
    rw [Kernel.withDensity_apply _ hg, Kernel.const_apply]
    exact (hL θ).symm
  let : IsMarkovKernel K := hK.symm ▸ (inferInstance : IsMarkovKernel L)
  calc
    dataParameterLaw π L = (π ⊗ₘ K).map Prod.swap := by rw [hK, dataParameterLaw]
    _ = ((π.prod ν).withDensity (f ∘ Prod.swap)).map Prod.swap := by
      change ((π ⊗ₘ (Kernel.const Θ ν).withDensity g).map Prod.swap) = _
      rw [Measure.compProd_withDensity hg, Measure.compProd_const]
      rfl
    _ = (ν.prod π).withDensity f := by
      refine Measure.ext_of_lintegral _ fun t ht ↦ ?_
      rw [lintegral_map ht measurable_swap]
      exact (lintegral_withDensity_eq_lintegral_mul _ (hf.comp measurable_swap)
        (ht.comp measurable_swap)).trans ((lintegral_prod_swap (fun z ↦ f z * t z)).trans
          (lintegral_withDensity_eq_lintegral_mul _ hf ht).symm)

/-- If the likelihood of each parameter has density `c * exp (loglik (d, θ))`
relative to a common data law, then the posterior given the data is the prior
tilted by `loglik`. The data marginal may have a nonconstant density. -/
theorem posterior_eq_tilted_of_sampling_density [StandardBorelSpace Θ] [Nonempty Θ]
    (π : Measure Θ) [IsProbabilityMeasure π] (L : Kernel Θ D) [IsMarkovKernel L]
    (ν : Measure D) [IsProbabilityMeasure ν] (loglik : D × Θ → ℝ) (c : ℝ) (hc : 0 < c)
    (hm : Measurable loglik) (hi : ∀ d, Integrable (fun θ ↦ Real.exp (loglik (d, θ))) π)
    (hL : ∀ θ, L θ = ν.withDensity (fun d ↦ ENNReal.ofReal (c * Real.exp (loglik (d, θ))))) :
    ∀ᵐ d ∂(dataParameterLaw π L).fst,
      (dataParameterLaw π L).condKernel d = π.tilted (fun θ ↦ loglik (d, θ)) := by
  let Z := fun d ↦ ∫ θ, Real.exp (loglik (d, θ)) ∂π
  have hExp := Real.measurable_exp.comp hm
  have hZm : Measurable Z := (hExp.stronglyMeasurable.integral_prod_right' (ν := π)).measurable
  have hZp (d : D) : 0 < Z d := integral_exp_pos (hi d)
  let g : D → Θ → ℝ≥0∞ := fun d θ ↦ ENNReal.ofReal (Real.exp (loglik (d, θ)) / Z d)
  have hg : Measurable (Function.uncurry g) := (hExp.div (hZm.comp measurable_fst)).ennreal_ofReal
  let P := (Kernel.const D π).withDensity g
  have hP (d : D) : P d = π.tilted (fun θ ↦ loglik (d, θ)) := by
    change (Kernel.const D π).withDensity g d = _
    rw [Kernel.withDensity_apply _ hg, Kernel.const_apply]
    rfl
  let : IsMarkovKernel P := ⟨fun d ↦ by rw [hP]; exact isProbabilityMeasure_tilted (hi d)⟩
  let w := fun d ↦ ENNReal.ofReal (c * Z d)
  let f := fun z : D × Θ ↦ ENNReal.ofReal (c * Real.exp (loglik z))
  have hw : Measurable w := (measurable_const.mul hZm).ennreal_ofReal
  have hf : Measurable f := (measurable_const.mul hExp).ennreal_ofReal
  have hfactor (d : D) (θ : Θ) : w d * g d θ = f (d, θ) := by
    dsimp [w, g, f]
    rw [← ENNReal.ofReal_mul (mul_nonneg hc.le (hZp d).le)]
    congr 1
    field_simp [(hZp d).ne']
  let J := dataParameterLaw π L
  have hjoint : J = (ν.withDensity w) ⊗ₘ P := calc
    J = (ν.prod π).withDensity f := dataParameterLaw_eq_product_density π L ν f hf hL
    _ = (ν.withDensity w) ⊗ₘ P := by
      change _ = (ν.withDensity w) ⊗ₘ (Kernel.const D π).withDensity g
      rw [Measure.withDensity_compProd_withDensity hw hg, Measure.compProd_const]
      exact congrArg (Measure.withDensity _) (funext fun z ↦ (hfactor z.1 z.2).symm)
  have hfst : J.fst = ν.withDensity w := (congrArg Measure.fst hjoint).trans (Measure.fst_compProd _ _)
  have hcond := eq_condKernel_of_measure_eq_compProd (ρ := J) P (by rwa [hfst])
  filter_upwards [hcond] with d hd
  exact hd.symm.trans (hP d)

end Papers.arxiv_2612_50207
