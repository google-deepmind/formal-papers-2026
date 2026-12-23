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

public import Papers.arxiv_2611_05981.SymmetricSeries

/-!
# Symmetric field measures and their jump intensities
-/

namespace Papers.arxiv_2611_05981.Symmetric

public section

noncomputable section

open Real Filter MeasureTheory SoftField
open scoped Topology ENNReal

variable {μ : Measure ℝ} {f : ℝ → ℝ}

/-- Reflection of a signed-coordinate probability or finite measure. -/
@[expose] def mirror (μ : Measure ℝ) : Measure ℝ := μ.map Neg.neg

instance finite_mirror [IsFiniteMeasure μ] : IsFiniteMeasure (mirror μ) := by
  unfold mirror
  infer_instance

theorem mirror_mirror (μ : Measure ℝ) : mirror (mirror μ) = μ := by
  rw [mirror, mirror, Measure.map_map measurable_neg measurable_neg]
  simp

theorem mirror_integral (μ : Measure ℝ) (hf : Measurable f) :
    (∫ x, f x ∂mirror μ) = ∫ x, f (-x) ∂μ :=
  integral_map measurable_neg.aemeasurable hf.aestronglyMeasurable

/-- Symmetry and the only moment hypothesis required in Definition 4.2. -/
structure Admissible (μ : Measure ℝ) : Prop where
  symm : mirror μ = μ
  moment : Integrable cosh μ

/-- Scaled unfrozen probability. -/
@[expose] def u (μ : Measure ℝ) := ∫ x, cosh x ∂μ

/-- Potential in field coordinates. -/
@[expose] def h (μ : Measure ℝ) := ∫ x, ratio x ∂μ

/-- Push forward `w(z) μ(dz)` by the jump size `a(z)`. -/
@[expose] def intensity (μ : Measure ℝ) : Measure ℝ :=
  (μ.withDensity (fun x ↦ ENNReal.ofReal (w x))).map a

theorem q_cont : Continuous q := by
  unfold q
  fun_prop (disch := intro z; positivity)

theorem a_cont : Continuous a :=
  continuous_const.mul (q_cont.log (fun z ↦ (q_pos z).ne'))

theorem w_cont : Continuous w := by
  unfold w
  fun_prop

theorem intensity_integral (μ : Measure ℝ) (hf : Measurable f) :
    (∫ x, f x ∂intensity μ) = ∫ z, w z * f (a z) ∂μ := by
  rw [intensity, integral_map a_cont.measurable.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul w_cont.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (w_nonneg _), smul_eq_mul]

theorem intensity_integrable (μ : Measure ℝ) (hf : Measurable f) :
    Integrable f (intensity μ) ↔ Integrable (fun z ↦ w z * f (a z)) μ := by
  rw [intensity, integrable_map_measure hf.aestronglyMeasurable a_cont.measurable.aemeasurable,
    integrable_withDensity_iff_integrable_smul' w_cont.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (w_nonneg _), smul_eq_mul, Function.comp_def]

theorem Admissible.finite (hm : Admissible μ) : IsFiniteMeasure μ := by
  apply Symmetric.finite
  exact hm.moment.mono' measurable_const.aestronglyMeasurable (Eventually.of_forall
    fun x ↦ by
      rw [norm_one, cosh_eq]
      linarith only [add_one_le_exp x, add_one_le_exp (-x)])

theorem Admissible.integrable (hm : Admissible μ) (hf : Measurable f) (hp : ∀ x, 0 ≤ f x)
    (hb : ∀ x, f x ≤ exp x + exp (-x)) : Integrable f μ := by
  refine (hm.moment.const_mul 2).mono' hf.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [norm_of_nonneg (hp _), cosh_eq]
  linarith only [hb x]

theorem Admissible.w_int (hm : Admissible μ) : Integrable w μ :=
  hm.integrable w_cont.measurable w_nonneg w_le

theorem Admissible.finite_intensity (hm : Admissible μ) : IsFiniteMeasure (intensity μ) := by
  apply Symmetric.finite
  rw [intensity_integrable μ measurable_const]
  simpa only [mul_one] using hm.w_int

theorem Admissible.pos (hm : Admissible μ) : Integrable exp μ :=
  hm.integrable continuous_exp.measurable (fun _ ↦ (exp_pos _).le)
    (fun _ ↦ le_add_of_nonneg_right (exp_pos _).le)

theorem Admissible.neg (hm : Admissible μ) : Integrable (fun x ↦ exp (-x)) μ :=
  hm.integrable Character.neg.meas Character.neg.nonneg
    (fun _ ↦ le_add_of_nonneg_left (exp_pos _).le)

theorem Admissible.base (hm : Admissible μ) : (∫ x, exp x ∂μ) = u μ := by
  have he := mirror_integral μ continuous_exp.measurable
  rw [hm.symm] at he
  simp only [u, cosh_eq, integral_div, integral_add hm.pos hm.neg, ← he, add_self_div_two]

theorem Admissible.pos_jump (hm : Admissible μ) :
    Integrable exp (intensity μ) ∧ (∫ x, exp x ∂intensity μ) = 2 * u μ := by
  rw [intensity_integrable _ Character.pos.meas, intensity_integral _ Character.pos.meas]
  simp only [plus_eq, integral_add hm.pos hm.neg, ← mirror_integral μ Character.pos.meas,
    hm.symm, hm.base, two_mul]
  exact ⟨hm.pos.add hm.neg, trivial⟩

theorem Admissible.neg_jump (hm : Admissible μ) :
    Integrable (fun x ↦ exp (-x)) (intensity μ) ∧
      (∫ x, exp (-x) ∂intensity μ) = u μ := by
  rw [intensity_integrable _ Character.neg.meas, intensity_integral _ Character.neg.meas]
  simp only [minus_eq, hm.base]
  exact ⟨hm.pos, trivial⟩

theorem ratio_cont : Continuous ratio := by
  unfold ratio
  exact continuous_const.div ((continuous_const.add q_cont.sqrt).add
    (continuous_const.sub q_cont).sqrt) (fun _ ↦ by positivity)

theorem ratio_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable ratio μ :=
  (integrable_const (1 : ℝ)).mono' ratio_cont.measurable.aestronglyMeasurable
    (Eventually.of_forall fun z ↦ by
      rw [norm_of_nonneg (ratio_test.nonneg _)]
      exact (ratio_bounds z).2)

theorem Admissible.mass_jump (hm : Admissible μ) :
    mass (intensity μ) = h μ / 2 + u μ := by
  have := hm.finite
  have hi : Integrable (fun z ↦ w (-z)) μ :=
    (integrable_map_measure w_cont.measurable.aestronglyMeasurable
      measurable_neg.aemeasurable).mp (show Integrable w (mirror μ) by rw [hm.symm]; exact hm.w_int)
  have he := mirror_integral μ w_cont.measurable
  rw [hm.symm] at he
  have hj := congrArg (fun f : ℝ → ℝ ↦ ∫ x, f x ∂μ) (funext w_add_neg)
  change (∫ z, w z + w (-z) ∂μ) = ∫ z, ratio z + 2 * cosh z ∂μ at hj
  rw [integral_add hm.w_int hi, ← he, integral_add (ratio_integrable μ) (hm.moment.const_mul _),
    integral_const_mul] at hj
  rw [mass, intensity_integral _ measurable_const]
  simp only [mul_one, h, u]
  linarith only [hj]

theorem u_nonneg (μ : Measure ℝ) : 0 ≤ u μ := integral_nonneg fun x ↦ (cosh_pos x).le

end

end

end Papers.arxiv_2611_05981.Symmetric
