/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # Centering a held-out statistic with respect to a fresh observation -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory ProbabilityTheory

/-- Under the product law of the retained data and a fresh observation, subtracting
the fresh-observation mean can only decrease the mean squared difference. -/
theorem retainedMean_centered_sq_le {T E Ω : Type*} [MeasurableSpace T] [MeasurableSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} {ν : Measure T} [IsProbabilityMeasure ν]
    {μ : Measure E} [IsProbabilityMeasure μ] {V : Ω → T × E} (hV : HasLaw V (ν.prod μ) P)
    (F : T × E → ℝ) (hm : Measurable F) (hi : Integrable (fun ω ↦ (F (V ω))^2) P) :
    let C := fun ω ↦ (F (V ω) - ∫ z, F ((V ω).1,z) ∂μ)^2
    Integrable C P ∧ (∫ ω, C ω ∂P) ≤ ∫ ω, (F (V ω))^2 ∂P := by
  let G := fun t : T × E ↦ (F t)^2
  let H := fun t : T × E ↦ (F t - ∫ z, F (t.1,z) ∂μ)^2
  have hg : Measurable G := hm.pow_const 2
  have hh : Measurable H := (hm.sub
    (hm.stronglyMeasurable.integral_prod_right'.measurable.comp measurable_fst)).pow_const 2
  have hgi : Integrable G (ν.prod μ) := by
    rw [← hV.map_eq]
    exact (integrable_map_measure hg.aestronglyMeasurable hV.aemeasurable).2 hi
  have hrow (t : T) : (∫ z, H (t,z) ∂μ) ≤ ∫ z, G (t,z) ∂μ := by
    have m : Measurable (fun z ↦ F (t,z)) := hm.comp (measurable_const.prodMk measurable_id)
    exact (variance_eq_integral m.aemeasurable).symm.le.trans
      (variance_le_expectation_sq m.aestronglyMeasurable)
  have hhint : Integrable H (ν.prod μ) := by
    apply (integrable_prod_iff hh.aestronglyMeasurable).2
    constructor
    · filter_upwards [hgi.prod_right_ae] with t ht
      have hm' : Measurable (fun z ↦ F (t,z)) := hm.comp (measurable_const.prodMk measurable_id)
      have hL := (memLp_two_iff_integrable_sq hm'.aestronglyMeasurable).2 ht
      let c := ∫ z, F (t,z) ∂μ
      have hc : MemLp (fun z ↦ F (t,z) - c) 2 μ := hL.sub (memLp_const c)
      exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).1 hc
    · have hn (t : T) (z : E) : ‖H (t,z)‖ = H (t,z) := Real.norm_of_nonneg (sq_nonneg _)
      simp_rw [hn]
      exact hgi.integral_prod_left.mono_nonneg
        hh.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (.of_forall hrow)
  change Integrable (H ∘ V) P ∧ (∫ ω, (H ∘ V) ω ∂P) ≤ ∫ ω, (G ∘ V) ω ∂P
  refine ⟨hV.integrable_comp hhint, ?_⟩
  rw [hV.integral_comp hh.aestronglyMeasurable, hV.integral_comp hg.aestronglyMeasurable,
    integral_prod H hhint, integral_prod G hgi]
  exact integral_mono hhint.integral_prod_left hgi.integral_prod_left hrow

end Papers.arxiv_2612_50207
