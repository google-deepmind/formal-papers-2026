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

public import Papers.arxiv_2611_05981.SymmetricUpdate
public import Papers.arxiv_2611_05981.SymmetricUtility
public import Papers.arxiv_2611_05981.PlantedRecScore

/-!
# The hyperbolic cosine tilt and the two root weights
-/

namespace Papers.arxiv_2611_05981.Symmetric

public section

noncomputable section

open Real Filter MeasureTheory SoftField
open scoped Topology ENNReal

open Weak PlantedRec

variable {μ : Measure ℝ} {f ψ : BitProb → ℝ} {r C : ℝ}

/-- The marginal as a point of the closed unit interval. -/
@[expose] def marginal (z : ℝ) : BitProb := ⟨q z, Square.q_mem z⟩

theorem marginal_cont : Continuous marginal := q_cont.subtype_mk _

/-- The measure of the unfrozen probabilities, undoing the soft weighting. -/
@[expose] def posterior (μ : Measure ℝ) : Measure BitProb :=
  (μ.withDensity (fun z ↦ ENNReal.ofReal (cosh z))).map marginal

theorem posterior_integral (μ : Measure ℝ) (hf : Measurable f) :
    (∫ x, f x ∂posterior μ) = ∫ z, cosh z * f (marginal z) ∂μ := by
  rw [posterior, integral_map marginal_cont.measurable.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul continuous_cosh.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (cosh_pos _).le, smul_eq_mul]

theorem finite_posterior (hm : Integrable cosh μ) : IsFiniteMeasure (posterior μ) := by
  have hi : Integrable (fun _ ↦ (1 : ℝ)) (posterior μ) := by
    rw [posterior, integrable_map_measure measurable_const.aestronglyMeasurable
      marginal_cont.measurable.aemeasurable,
      integrable_withDensity_iff_integrable_smul' continuous_cosh.measurable.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (cosh_pos _).le, smul_eq_mul, Function.comp_def, mul_one]
    exact hm
  exact (integrable_const_iff.mp hi).resolve_left one_ne_zero

theorem Admissible.posterior_finite (hm : Admissible μ) : IsFiniteMeasure (posterior μ) :=
  finite_posterior hm.moment

theorem posterior_mass (μ : Measure ℝ) : (posterior μ).real Set.univ = u μ := by
  simpa only [integral_const, smul_eq_mul, mul_one, u] using
    posterior_integral μ (f := fun _ ↦ (1 : ℝ)) measurable_const

theorem Admissible.posterior_flip (hm : Admissible μ) (hf : Measurable f) :
    (∫ x, f x ∂posterior μ) = ∫ z, cosh z * f (marginal (-z)) ∂μ := by
  have he := mirror_integral μ
    (continuous_cosh.measurable.mul (hf.comp marginal_cont.measurable))
  rw [hm.symm] at he
  simp only [Pi.mul_apply, cosh_neg, Function.comp_def] at he
  exact (posterior_integral _ hf).trans he

/-- Two positive weights of geometric mean `r` and half-log-ratio `t`. -/
@[expose] def weights (r t : ℝ) := (r * exp (-t), r * exp t)

theorem weights_probe (hr : 0 < r) (ψ : BitProb → ℝ) (t : ℝ) :
    probe ψ (weights r t) = r * (cosh t * ψ (marginal t)) := by
  have he : r * exp t / (r * exp (-t) + r * exp t) = q t := by
    rw [q, two_mul, exp_add, exp_neg]
    field_simp
  have hm : clamp (q t) = marginal t := clamp_val (marginal t)
  rw [weights, probe]
  simp only [he, hm, cosh_eq]
  ring

theorem weights_plus (r t z : ℝ) :
    ((1 - (marginal (-z) : ℝ)) * (weights r t).1, (weights r t).2) =
      weights (r * exp (-a z)) (t + a z) := by
  have he : q z = exp (-a z) * exp (-a z) := by
    rw [exp_neg_a, mul_self_sqrt (q_pos z).le]
  simp only [marginal, q_neg, sub_sub_cancel, weights, he, neg_add, exp_add, exp_neg]
  ext <;> field_simp

theorem weights_minus (r t z : ℝ) :
    ((weights r t).1, (1 - (marginal (-z) : ℝ)) * (weights r t).2) =
      weights (r * exp (-a z)) (t - a z) := by
  have he : q z = exp (-a z) * exp (-a z) := by
    rw [exp_neg_a, mul_self_sqrt (q_pos z).le]
  simp only [marginal, q_neg, sub_sub_cancel, weights, he]
  simp only [sub_eq_add_neg, neg_neg, neg_add, exp_add, exp_neg]
  ext <;> field_simp

end

end

end Papers.arxiv_2611_05981.Symmetric
