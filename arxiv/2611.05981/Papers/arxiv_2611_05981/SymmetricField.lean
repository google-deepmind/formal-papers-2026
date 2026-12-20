module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.SymmetricMarginal
public import Papers.arxiv_2611_05981.PlantedRecRestricted

/-!
# Construction and inversion of the weighted field measure
-/

namespace Papers.arxiv_2611_05981.Symmetric

public section

noncomputable section

open Real Filter MeasureTheory SoftField
open scoped Topology ENNReal

open Weak PlantedRec
variable {S C : ℝ} {f : ℝ → ℝ}

theorem finite_ext {X : Type} [MeasurableSpace X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (he : ∀ f : X → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
      (∫ x, f x ∂μ) = ∫ x, f x ∂ν) : μ = ν := by
  classical
  ext s hs
  have ht := he _ (measurable_one.indicator hs) (fun x ↦ by
    by_cases hx : x ∈ s <;> simp [hx])
  rw [integral_indicator_one hs, integral_indicator_one hs] at ht
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ht

/-- The weight `f` in the posterior functional. -/
@[expose] def bias (p : BitProb) := 2 * sqrt p * sqrt (1 - p)

theorem bias_cont : Continuous bias := by unfold bias; fun_prop

theorem bias_nonneg (p : BitProb) : 0 ≤ bias p := by unfold bias; positivity

theorem logit_measurable : Measurable (fun p : BitProb ↦ logit p) :=
  (measurable_log.comp (measurable_subtype_coe.div
    (measurable_const.sub measurable_subtype_coe))).div_const _

theorem strict_bit {p : BitProb} (hp : ¬ (p = 0 ∨ p = 1)) :
    (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨p.property.1.lt_of_ne (fun h ↦ hp (.inl (Subtype.ext h.symm))),
    p.property.2.lt_of_ne (fun h ↦ hp (.inr (Subtype.ext h)))⟩

theorem inverse_weight (p : BitProb) : bias p * cosh (logit p) = soft p := by
  by_cases he : p = 0 ∨ p = 1
  · rcases he with rfl|rfl <;> norm_num [bias, soft]
  have hh := cosh_weight (logit p)
  rw [q_logit (strict_bit he)] at hh
  rw [soft, ite_eq_right he, mul_comm]
  exact hh

theorem bias_bound (p : BitProb) : bias p ≤ 1 := by
  have hg : 1 ≤ cosh (logit p) := by
    rw [cosh_eq]
    linarith only [add_one_le_exp (logit p), add_one_le_exp (-logit p)]
  exact (le_mul_of_one_le_right (bias_nonneg p) hg).trans
    ((inverse_weight p).trans_le (soft_range p).2)

/-- The measure on the field axis obtained by scaling, weighting and taking half-log-odds. -/
@[expose] def field (S : ℝ) (σ : ProbabilityMeasure BitProb) : Measure ℝ :=
  scale S (((σ : Measure BitProb).withDensity (fun p ↦ ENNReal.ofReal (bias p))).map
    (fun p : BitProb ↦ logit p))

theorem field_integral (hS : 0 ≤ S) (σ : ProbabilityMeasure BitProb) (hf : Measurable f) :
    (∫ z, f z ∂field S σ) = S * mean σ (fun p ↦ bias p * f (logit p)) := by
  rw [field, integral_scale hS, integral_map logit_measurable.aemeasurable
    hf.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul
      bias_cont.measurable.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (bias_nonneg _), smul_eq_mul, mean]

theorem field_integrable (S : ℝ) (σ : ProbabilityMeasure BitProb) :
    Integrable cosh (field S σ) := by
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  rw [integrable_map_measure continuous_cosh.measurable.aestronglyMeasurable
    logit_measurable.aemeasurable, integrable_withDensity_iff_integrable_smul'
      bias_cont.measurable.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (bias_nonneg _), smul_eq_mul, Function.comp_def, inverse_weight]
  exact int_of_bound _ soft_measurable soft_abs

instance finite_field (S : ℝ) (σ : ProbabilityMeasure BitProb) : IsFiniteMeasure (field S σ) := by
  apply finite
  refine (field_integrable S σ).mono' measurable_const.aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  rw [norm_one, cosh_eq]
  linarith only [add_one_le_exp z, add_one_le_exp (-z)]

theorem field_lift (hS : 0 ≤ S) (σ : ProbabilityMeasure BitProb) {ψ : BitProb → ℝ}
    (hψ : Measurable ψ) :
    (∫ z, cosh z * ψ (marginal z) ∂field S σ) = ∫ p, ψ p ∂PlantedRec.interior S σ := by
  rw [field_integral hS σ (f := fun z ↦ cosh z * ψ (marginal z))
      (continuous_cosh.measurable.mul (hψ.comp marginal_cont.measurable)),
    interior_test hS]
  refine congrArg (S * ·) (integral_congr_ae (Eventually.of_forall fun p ↦ ?_))
  simp only [← mul_assoc, inverse_weight]
  by_cases he : p = 0 ∨ p = 1
  · simp [soft, he]
  rw [show marginal (logit p) = p from Subtype.ext (q_logit (strict_bit he))]

theorem posterior_field (hS : 0 ≤ S) (σ : ProbabilityMeasure BitProb) :
    posterior (field S σ) = PlantedRec.interior S σ := by
  have := finite_posterior (field_integrable S σ)
  exact finite_ext fun _ hf _ ↦ (posterior_integral _ hf).trans (field_lift hS σ hf)

theorem literal_inverse (p : BitProb) : logit (literal false p) = -logit p := by
  change logit (1 - (p : ℝ)) = _
  rw [logit, sub_sub_cancel, ← inv_div (p : ℝ) (1 - p), log_inv, neg_div, logit]

theorem literal_bias (p : BitProb) : bias (literal false p) = bias p := by
  change 2 * sqrt (1 - (p : ℝ)) * sqrt (1 - (1 - (p : ℝ))) = _
  rw [sub_sub_cancel, bias]
  ring

theorem field_symm (hS : 0 ≤ S) (μ : ProbabilityMeasure BitProb) :
    Admissible (field S (sym μ)) := by
  refine ⟨finite_ext fun f hf hc ↦ ?_, field_integrable _ _⟩
  have hu (g : ℝ → ℝ) (hg : ∀ x, |g x| ≤ 1) (p : BitProb) :
      |bias p * g (logit p)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (bias_nonneg _)]
    exact (mul_le_of_le_one_right (bias_nonneg _) (hg _)).trans (bias_bound _)
  have ht (p : BitProb) : literal true p = p := rfl
  rw [mirror_integral _ hf, field_integral hS _ hf,
    field_integral hS _ (f := fun z ↦ f (-z)) (hf.comp measurable_neg),
    sym_mean μ (g := fun p ↦ bias p * f (-logit p)) (bias_cont.measurable.mul
      ((hf.comp measurable_neg).comp logit_measurable)) (hu (fun z ↦ f (-z)) (fun z ↦ hc _)),
    sym_mean μ (g := fun p ↦ bias p * f (logit p))
      (bias_cont.measurable.mul (hf.comp logit_measurable)) (hu _ hc)]
  simp only [ht, literal_bias, literal_inverse, neg_neg, add_comm]

theorem field_u (hS : 0 ≤ S) (μ : ProbabilityMeasure BitProb) :
    u (field S (sym μ)) = S * fraction μ := by
  rw [← posterior_mass, posterior_field hS, interior_mass hS, fraction]

theorem field_mass (hS : 0 ≤ S) (σ : ProbabilityMeasure BitProb) :
    mass (field S σ) = S * mean σ bias := by
  rw [mass, field_integral hS _ measurable_const]
  simp only [mul_one]

theorem field_h (hS : 0 ≤ S) (σ : ProbabilityMeasure BitProb) :
    h (field S σ) = S * mean σ (fun p ↦ 2 * (sqrt p + sqrt (1 - p) - 1)) := by
  rw [h, field_integral hS _ ratio_cont.measurable]
  refine congrArg (S * ·) (integral_congr_ae (Eventually.of_forall fun p ↦ ?_))
  by_cases he : p = 0 ∨ p = 1
  · rcases he with rfl|rfl <;> norm_num [bias]
  simp only [ratio_eq, q_logit (strict_bit he), ← mul_assoc, inverse_weight, soft, he,
    ↓reduceIte, one_mul]

end

end

end Papers.arxiv_2611_05981.Symmetric
