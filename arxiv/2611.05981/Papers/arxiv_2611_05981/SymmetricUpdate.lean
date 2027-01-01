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

public import Papers.arxiv_2611_05981.SymmetricScale
public import Papers.arxiv_2611_05981.SymmetricSplit

/-!
# The soft-field recursion on arbitrary symmetric Borel measures
-/

namespace Papers.arxiv_2611_05981.Symmetric

public section

noncomputable section

open Real Filter MeasureTheory SoftField
open scoped Topology ENNReal

variable {μ : Measure ℝ} {β : ℝ}

/-- Law of the difference of independent compound Poisson sums. -/
@[expose] def kernel (μ : Measure ℝ) :=
  compound (intensity μ) ∗ mirror (compound (intensity μ))

/-- Definition 4.2 with no restriction on the support of the input. -/
@[expose] def update (β : ℝ) (μ : Measure ℝ) :=
  scale (β * exp (h μ)) (kernel μ)

/-- Intensity of the combined positive and negative jumps. -/
@[expose] def both (μ : Measure ℝ) := intensity μ + mirror (intensity μ)

theorem Admissible.both_finite (hm : Admissible μ) : IsFiniteMeasure (both μ) := by
  have := hm.finite_intensity
  unfold both
  infer_instance

theorem Admissible.both_mass (hm : Admissible μ) : mass (both μ) = h μ + 2 * u μ := by
  have := hm.finite_intensity
  rw [both, mass, integral_add_measure (integrable_const _) (integrable_const _),
    mirror_integral _ measurable_const]
  change mass (intensity μ) + mass (intensity μ) = _
  rw [hm.mass_jump]
  ring

theorem both_symm (μ : Measure ℝ) : mirror (both μ) = both μ := by
  rw [both, mirror, Measure.map_add _ _ measurable_neg, ← show mirror (intensity μ) =
    (intensity μ).map Neg.neg from rfl]
  change mirror (intensity μ) + mirror (mirror (intensity μ)) = _
  rw [mirror_mirror, add_comm]

theorem Admissible.exponential (hm : Admissible μ) :
    Integrable exp (both μ) ∧ (∫ x, exp x ∂both μ) = 3 * u μ := by
  have hn : Integrable exp (mirror (intensity μ)) :=
    (integrable_map_measure Character.pos.meas.aestronglyMeasurable
      measurable_neg.aemeasurable).mpr hm.neg_jump.1
  rw [both, integral_add_measure hm.pos_jump.1 hn, mirror_integral _ Character.pos.meas,
    hm.pos_jump.2, hm.neg_jump.2]
  exact ⟨hm.pos_jump.1.add_measure hn, by ring⟩

theorem Admissible.kernel_compound (hm : Admissible μ) : kernel μ = compound (both μ) := by
  have := hm.finite_intensity
  rw [kernel, compound, mirror_scale, mirror_series, scale, scale, Measure.conv_smul_left,
    conv_smul _ _ ENNReal.ofReal_ne_top, compound, hm.both_mass, both, series_add]
  rw [← show ∀ c d : ℝ, scale c (scale d (series (intensity μ) ∗ series (mirror (intensity μ)))) =
    ENNReal.ofReal c • ENNReal.ofReal d • (series (intensity μ) ∗ series (mirror (intensity μ)))
      from fun _ _ ↦ rfl]
  rw [scale_mul (exp_pos _).le, ← exp_add, hm.mass_jump]
  congr 2
  ring

theorem Admissible.kernel_probability (hm : Admissible μ) : IsProbabilityMeasure (kernel μ) := by
  have := hm.both_finite
  rw [hm.kernel_compound]
  infer_instance

theorem Admissible.update_mass (hm : Admissible μ) (hb : 0 ≤ β) :
    mass (update β μ) = β * exp (h μ) := by
  have := hm.kernel_probability
  rw [update, mass_scale (mul_nonneg hb (exp_pos _).le)]
  simp [mass]

/-- The reference series has Poisson compensation of twice the unfrozen weight. -/
theorem Admissible.reference (hm : Admissible μ) (hb : 0 ≤ β) :
    update β μ = scale (β * exp (-2 * u μ)) (series (both μ)) := by
  rw [update, hm.kernel_compound, compound, scale_mul (mul_nonneg hb (exp_pos _).le),
    mul_assoc, ← exp_add, hm.both_mass]
  congr 3
  ring

theorem Admissible.update_symm (hm : Admissible μ) (hb : 0 ≤ β) :
    mirror (update β μ) = update β μ := by
  have := hm.both_finite
  rw [hm.reference hb, mirror_scale, mirror_series, both_symm]

theorem Admissible.update_regular (hm : Admissible μ) (hb : 0 ≤ β) :
    Admissible (update β μ) := by
  have := hm.both_finite
  have hp : Integrable exp (update β μ) := by
    rw [hm.reference hb]
    exact (Character.pos.exponential hm.exponential.1).1.smul_measure ENNReal.ofReal_ne_top
  have hn : Integrable (fun x ↦ exp (-x)) (update β μ) :=
    (integrable_map_measure Character.pos.meas.aestronglyMeasurable
      measurable_neg.aemeasurable).mp (show Integrable exp (mirror (update β μ)) by
        rw [hm.update_symm hb]; exact hp)
  refine ⟨hm.update_symm hb, ?_⟩
  simpa only [funext cosh_eq, Pi.add_apply] using (hp.add hn).div_const 2

theorem Admissible.update_u (hm : Admissible μ) (hb : 0 ≤ β) :
    u (update β μ) = β * exp (u μ) := by
  have := hm.both_finite
  rw [← (hm.update_regular hb).base, hm.reference hb, integral_scale (by positivity),
    (Character.pos.exponential hm.exponential.1).2, hm.exponential.2, mul_assoc, ← exp_add]
  congr 2
  ring

end

end

end Papers.arxiv_2611_05981.Symmetric
