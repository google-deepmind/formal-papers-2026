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

/-!
# First moment of the one-sided cloud without an atomicity assumption
-/

namespace Papers.arxiv_2611_05981.Symmetric

public section

noncomputable section

open Real Filter MeasureTheory SoftField
open scoped Topology ENNReal

variable {μ ν : Measure ℝ}

theorem intensity_nonneg (μ : Measure ℝ) : ∀ᵐ x ∂intensity μ, 0 ≤ x := by
  rw [intensity, ae_map_iff a_cont.measurable.aemeasurable measurableSet_Ici]
  exact Eventually.of_forall a_nonneg

theorem power_nonneg (hp : ∀ᵐ x ∂μ, 0 ≤ x) (n : ℕ) : ∀ᵐ x ∂power μ n, 0 ≤ x := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    rw [power, Measure.conv, ae_map_iff (by fun_prop) measurableSet_Ici]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp,
      Measure.quasiMeasurePreserving_snd.ae ih] with p h₁ h₂
    exact add_nonneg h₁ h₂

theorem series_nonneg (hp : ∀ᵐ x ∂μ, 0 ≤ x) : ∀ᵐ x ∂series μ, 0 ≤ x :=
  Measure.ae_sum_iff.mpr fun n ↦ Measure.ae_smul_measure (power_nonneg hp n) _

theorem compound_nonneg (μ : Measure ℝ) : ∀ᵐ x ∂compound (intensity μ), 0 ≤ x :=
  Measure.ae_smul_measure (series_nonneg (intensity_nonneg μ)) _

theorem first_finite (hp : ∀ᵐ x ∂μ, 0 ≤ x) (hi : Integrable exp μ) :
    Integrable (fun x ↦ x) μ := by
  refine hi.mono' measurable_id.aestronglyMeasurable ?_
  filter_upwards [hp] with x hx
  rw [norm_of_nonneg hx]
  exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)

theorem mass_eq (μ : Measure ℝ) : mass μ = μ.real Set.univ := by simp [mass]

section

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem mean_conv (hm : Integrable (fun x ↦ x) μ) (hn : Integrable (fun x ↦ x) ν) :
    (∫ x, x ∂μ ∗ ν) = mass ν * (∫ x, x ∂μ) + mass μ * ∫ x, x ∂ν := by
  rw [Measure.conv, integral_map (by fun_prop)
    (show Measurable (fun x : ℝ ↦ x) from measurable_id).aestronglyMeasurable]
  change (∫ x, x.1 + x.2 ∂μ.prod ν) = _
  rw [integral_add (hm.comp_fst _) (hn.comp_snd _), integral_fun_fst (fun x : ℝ ↦ x),
    integral_fun_snd (fun x : ℝ ↦ x), mass_eq, mass_eq, smul_eq_mul, smul_eq_mul]

theorem mass_recurrence (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) :
    ((n : ℝ) + 1) * mass (coeff μ (n + 1)) = mass μ * mass (coeff μ n) := by
  have hs : (n : ℝ) + 1 = (↑(n + 1) : ℝ≥0∞).toReal := by
    rw [ENNReal.toReal_natCast, Nat.cast_succ]
  rw [hs, mass, ← smul_eq_mul, ← integral_smul_measure, coeff_succ]
  exact (Character.one.conv (integrable_const _) (integrable_const _)).2

theorem first_recurrence (hp : ∀ᵐ x ∂μ, 0 ≤ x) (hi : Integrable exp μ) (n : ℕ) :
    (∫ x, x ∂coeff μ (n + 1)) = mass (coeff μ n) * ∫ x, x ∂μ := by
  induction n with
  | zero =>
    rw [integral_coeff, power, power, Measure.conv_dirac_zero, coeff_zero]
    simp [mass]
  | succ n ih =>
    have ht := first_finite hp hi
    have hu : Integrable (fun x ↦ x) (coeff μ (n + 1)) :=
      (integrable_sum_measure_iff.mp
        (first_finite (series_nonneg hp) (Character.pos.exponential hi).1)).1 _
    have hs : (n.succ : ℝ) + 1 = (↑(n.succ + 1) : ℝ≥0∞).toReal := by
      rw [ENNReal.toReal_natCast, Nat.cast_succ n.succ]
    apply mul_left_cancel₀ (by positivity : (n.succ : ℝ) + 1 ≠ 0)
    conv_lhs => rw [hs, ← smul_eq_mul, ← integral_smul_measure, coeff_succ, mean_conv ht hu, ih]
    rw [Nat.cast_succ]
    have he := congrArg (· * ∫ x, x ∂μ) (mass_recurrence μ n)
    linarith only [he]

theorem first_series (hp : ∀ᵐ x ∂μ, 0 ≤ x) (hi : Integrable exp μ) :
    (∫ x, x ∂series μ) = exp (mass μ) * ∫ x, x ∂μ := by
  have he := first_finite (series_nonneg hp) (Character.pos.exponential hi).1
  have hc : Integrable (fun _ ↦ (1 : ℝ)) (series μ) := integrable_const _
  have hs : Summable (fun n ↦ ∫ x, x ∂coeff μ n) := by
    rw [← summable_nat_add_iff 1]
    simp only [first_recurrence hp hi]
    have hb : Summable (fun n ↦ mass (coeff μ n)) := by
      simpa only [mass, norm_one] using (integrable_sum_measure_iff.mp hc).2
    exact hb.mul_right _
  rw [series, integral_sum_measure he, hs.tsum_eq_zero_add, coeff_zero, integral_dirac,
    zero_add, ← mass_series μ, mass, series, integral_sum_measure hc, ← tsum_mul_right]
  exact tsum_congr (first_recurrence hp hi)

end

theorem Admissible.compound_finite (hm : Admissible μ) :
    Integrable (fun x ↦ x) (compound (intensity μ)) := by
  have := hm.finite_intensity
  exact (first_finite (series_nonneg (intensity_nonneg μ))
    (Character.pos.exponential hm.pos_jump.1).1).smul_measure ENNReal.ofReal_ne_top

theorem Admissible.cloud_first (hm : Admissible μ) :
    (∫ x, x ∂compound (intensity μ)) = ∫ z, w z * a z ∂μ := by
  have := hm.finite_intensity
  rw [compound, integral_scale (exp_pos _).le, first_series (intensity_nonneg μ) hm.pos_jump.1,
    ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  exact intensity_integral _ measurable_id

end

end

end Papers.arxiv_2611_05981.Symmetric
