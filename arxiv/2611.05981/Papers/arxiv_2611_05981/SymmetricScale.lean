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

public import Papers.arxiv_2611_05981.SymmetricIntensity

/-!
# Reflection and normalization of compound Poisson measures
-/

namespace Papers.arxiv_2611_05981.Symmetric

public section

noncomputable section

open Real Filter MeasureTheory SoftField
open scoped Topology ENNReal

variable {μ ν : Measure ℝ}

/-- Nonnegative scaling by a real number (truncated at zero). -/
@[expose] def scale (c : ℝ) (μ : Measure ℝ) : Measure ℝ := ENNReal.ofReal c • μ

instance finite_scale [IsFiniteMeasure μ] (c : ℝ) : IsFiniteMeasure (scale c μ) := by
  constructor
  rw [scale, smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem integral_scale {c : ℝ} (hc : 0 ≤ c) (μ : Measure ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂scale c μ) = c * ∫ x, f x ∂μ := by
  rw [scale, integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul]

theorem mass_scale {c : ℝ} (hc : 0 ≤ c) (μ : Measure ℝ) : mass (scale c μ) = c * mass μ :=
  integral_scale hc μ _

theorem scale_mul {c : ℝ} (hc : 0 ≤ c) (d : ℝ) (μ : Measure ℝ) :
    scale c (scale d μ) = scale (c * d) μ := by
  rw [scale, scale, smul_smul, scale, ENNReal.ofReal_mul hc]

theorem mirror_scale (c : ℝ) (μ : Measure ℝ) :
    mirror (scale c μ) = scale c (mirror μ) := by
  rw [mirror, scale, Measure.map_smul _ measurable_neg.aemeasurable]
  rfl

theorem mirror_conv (μ ν : Measure ℝ) [IsFiniteMeasure ν] :
    mirror (μ ∗ ν) = mirror μ ∗ mirror ν :=
  Measure.map_conv_addMonoidHom (-(AddMonoidHom.id ℝ)) measurable_neg

theorem mirror_power (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) :
    mirror (power μ n) = power (mirror μ) n := by
  induction n with
  | zero => simp [power, mirror, Measure.map_dirac]
  | succ n ih => rw [power, power, mirror_conv, ih]

theorem mirror_series (μ : Measure ℝ) [IsFiniteMeasure μ] :
    mirror (series μ) = series (mirror μ) := by
  rw [mirror, series, Measure.map_sum measurable_neg.aemeasurable, series]
  congr 1
  funext i
  rw [coeff, Measure.map_smul _ measurable_neg.aemeasurable, coeff, ← mirror_power]
  rfl

/-- The probability law of a compound Poisson sum with jump intensity `μ`. -/
@[expose] def compound (μ : Measure ℝ) := scale (exp (-mass μ)) (series μ)

instance probability_compound [IsFiniteMeasure μ] : IsProbabilityMeasure (compound μ) := by
  have he : mass (compound μ) = 1 := by
    rw [compound, mass_scale (exp_pos _).le, mass_series, ← exp_add, neg_add_cancel, exp_zero]
  constructor
  have hm : (compound μ Set.univ).toReal = 1 := by simpa [mass, measureReal_def] using he
  have : IsFiniteMeasure (compound μ) := by unfold compound; infer_instance
  rw [← ENNReal.ofReal_toReal (measure_ne_top (compound μ) Set.univ), hm, ENNReal.ofReal_one]

end

end

end Papers.arxiv_2611_05981.Symmetric
