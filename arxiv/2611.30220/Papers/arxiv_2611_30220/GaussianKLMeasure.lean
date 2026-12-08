/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Relative entropy for two real-valued probability densities over a common measure. -/

public section

open MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2611_30220.GaussianPinching

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b : α → ℝ}

/-- The measure with real nonnegative density `a` relative to `μ`. -/
noncomputable def densityMeasure (μ : Measure α) (a : α → ℝ) : Measure α :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (a x))

/-- A density of mass one defines a probability measure. -/
theorem densityMeasure_isProbability (ha0 : ∀ x, 0 ≤ a x) (ha1 : ∫ x, a x ∂μ = 1) :
    IsProbabilityMeasure (densityMeasure μ a) := by
  have hi : Integrable a μ := Integrable.of_integral_ne_zero (by rw [ha1]; norm_num)
  constructor
  rw [densityMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ ha0), ha1, ENNReal.ofReal_one]

/-- Express the first density relative to the second, allowing both to vanish. -/
private theorem densityMeasure_factor (ha : Measurable a) (hb : Measurable b)
    (hb0 : ∀ x, 0 ≤ b x) (hsupp : ∀ x, b x = 0 → a x = 0) :
    densityMeasure μ a = densityMeasure (densityMeasure μ b) (fun x ↦ a x / b x) := by
  unfold densityMeasure
  have hr : Measurable (fun x ↦ ENNReal.ofReal (a x / b x)) := (ha.div hb).ennreal_ofReal
  rw [← withDensity_mul μ hb.ennreal_ofReal hr]
  congr 1
  funext x
  change ENNReal.ofReal (a x) = ENNReal.ofReal (b x) * ENNReal.ofReal (a x / b x)
  rw [← ENNReal.ofReal_mul (hb0 x)]
  by_cases h : b x = 0
  · simp [h, hsupp x h]
  · rw [mul_comm, div_mul_cancel₀ _ h]

/-- The relative entropy of probability densities is the usual integral of the log ratio.
The support condition includes singular densities which vanish on a common set. -/
theorem klDiv_densityMeasure_eq_integral (ha : Measurable a) (hb : Measurable b)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (ha1 : ∫ x, a x ∂μ = 1) (hb1 : ∫ x, b x ∂μ = 1)
    (hsupp : ∀ x, b x = 0 → a x = 0)
    (hint : Integrable (fun x ↦ a x * Real.log (a x / b x)) μ) :
    InformationTheory.klDiv (densityMeasure μ a) (densityMeasure μ b) =
      ENNReal.ofReal (∫ x, a x * Real.log (a x / b x) ∂μ) := by
  let _ := densityMeasure_isProbability ha0 ha1
  let _ := densityMeasure_isProbability hb0 hb1
  have hfactor := densityMeasure_factor (μ := μ) ha hb hb0 hsupp
  have hac : densityMeasure μ a ≪ densityMeasure μ b := by
    rw [hfactor]
    exact withDensity_absolutelyContinuous _ _
  have hr : Measurable (fun x ↦ ENNReal.ofReal (a x / b x)) := (ha.div hb).ennreal_ofReal
  have hrn := Measure.rnDeriv_withDensity (densityMeasure μ b) hr
  change (densityMeasure (densityMeasure μ b) (fun x ↦ a x / b x)).rnDeriv
    (densityMeasure μ b) =ᵐ[_] _ at hrn
  rw [← hfactor] at hrn
  have hllr : llr (densityMeasure μ a) (densityMeasure μ b) =ᵐ[densityMeasure μ a]
      fun x ↦ Real.log (a x / b x) := by
    filter_upwards [hac.ae_le hrn] with x hx
    simp [llr, hx, ENNReal.toReal_ofReal (div_nonneg (ha0 x) (hb0 x))]
  have htop : ∀ᵐ x ∂μ, ENNReal.ofReal (a x) < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hi : Integrable (llr (densityMeasure μ a) (densityMeasure μ b)) (densityMeasure μ a) := by
    rw [integrable_congr hllr, densityMeasure,
      integrable_withDensity_iff ha.ennreal_ofReal htop]
    simpa only [ENNReal.toReal_ofReal (ha0 _), mul_comm] using hint
  rw [InformationTheory.klDiv_of_ac_of_integrable hac hi, integral_congr_ae hllr]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
  rw [densityMeasure, integral_withDensity_eq_integral_toReal_smul ha.ennreal_ofReal htop]
  simp only [ENNReal.toReal_ofReal (ha0 _), smul_eq_mul]

/-- A bounded likelihood ratio has an integrable entropy density, including at zeros. -/
theorem integrable_mul_log_ratio_of_le_mul (ha : Measurable a) (hb : Measurable b)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x) (hib : Integrable b μ)
    {C : ℝ} (hdom : ∀ x, a x ≤ C * b x) :
    Integrable (fun x ↦ a x * Real.log (a x / b x)) μ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (α := ℝ) (a := 0) (b := C)).bddAbove_image
    Real.continuous_mul_log.norm.continuousOn
  apply (hib.const_mul M).mono' (ha.mul (ha.div hb).log).aestronglyMeasurable
  apply ae_of_all
  intro x
  by_cases hx : b x = 0
  · simp [hx]
  have hxpos := lt_of_le_of_ne (hb0 x) (Ne.symm hx)
  have hratio : a x / b x ∈ Set.Icc 0 C :=
    ⟨div_nonneg (ha0 x) (hb0 x), (div_le_iff₀ hxpos).2 (hdom x)⟩
  have hbound := hM (Set.mem_image_of_mem _ hratio)
  calc
    ‖a x * Real.log (a x / b x)‖ =
        ‖(a x / b x * Real.log (a x / b x)) * b x‖ := by
          congr 1
          rw [mul_right_comm, div_mul_cancel₀ _ hx]
    _ ≤ M * b x := by
      rw [norm_mul, Real.norm_of_nonneg (hb0 x)]
      exact mul_le_mul_of_nonneg_right hbound (hb0 x)

end Papers.arxiv_2611_30220.GaussianPinching
