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

public import Papers.arxiv_2611_05981.SymmetricOrder
public import Papers.arxiv_2611_05981.SymmetricCompensator

/-!
# Poisson comparison and potential contraction for general symmetric laws
-/

namespace Papers.arxiv_2611_05981.Symmetric

public section

noncomputable section

open Real Filter MeasureTheory SoftField
open scoped Topology ENNReal

variable {μ ν : Measure ℝ} {β β' : ℝ} {f : ℝ → ℝ}

theorem Admissible.gain (hm : Admissible μ) (hf : Test f) :
    (∫ z, gain f 0 z ∂μ) = (∫ z, f z ∂intensity μ) - u μ * f 0 := by
  have := hm.finite_intensity
  have hi := (intensity_integrable μ (test_cont hf).measurable).mp
    (test_int (intensity μ) hf)
  simp only [SoftField.gain, zero_add, integral_sub hi (hm.pos.mul_const _), integral_mul_const,
    hm.base, intensity_integral _ (test_cont hf).measurable]

theorem Below.jump (ho : Below μ ν) (hm : Admissible μ) (hn : Admissible ν) :
    Below (intensity μ + pad (u ν)) (intensity ν + pad (u μ)) := by
  have := hm.finite_intensity
  have := hn.finite_intensity
  intro f hf
  have hh := ho _ (hf.gain_test 0)
  rw [hm.gain hf, hn.gain hf] at hh
  rw [integral_add_measure (test_int _ hf) (test_int _ hf),
    integral_add_measure (test_int _ hf) (test_int _ hf),
    pad_integral (u_nonneg ν), pad_integral (u_nonneg μ)]
  linarith only [hh]

theorem padded (μ : Measure ℝ) {c : ℝ} (hc : 0 ≤ c) :
    intensity μ + pad c + mirror (intensity μ + pad c) = both μ + pad (2 * c) := by
  have he : mirror (pad c) = pad c := by
    rw [pad, mirror_scale, mirror, Measure.map_dirac, neg_zero]
  have ha : mirror (intensity μ + pad c) = mirror (intensity μ) + mirror (pad c) :=
    Measure.map_add _ _ measurable_neg
  rw [ha, he, both, two_mul, ← pad_add hc hc, add_add_add_comm]

theorem Below.combined (ho : Below μ ν) (hm : Admissible μ) (hn : Admissible ν) :
    Below (both μ + pad (2 * u ν)) (both ν + pad (2 * u μ)) := by
  have := hm.finite_intensity
  have := hn.finite_intensity
  have hh := ho.jump hm hn
  have ht := hh.add hh.mirror
  rw [padded _ (u_nonneg ν), padded _ (u_nonneg μ)] at ht
  exact ht

theorem Below.update_le (ho : Below μ ν) (hm : Admissible μ) (hn : Admissible ν)
    (hb : 0 ≤ β) (he : β ≤ β') : Below (update β μ) (update β' ν) := by
  have := hm.both_finite
  have := hn.both_finite
  intro f hf
  have hh := (ho.combined hm hn).exponential _ hf
  rw [series_pad _ (mul_nonneg (by norm_num) (u_nonneg ν)),
    series_pad _ (mul_nonneg (by norm_num) (u_nonneg μ)),
    integral_scale (exp_pos _).le, integral_scale (exp_pos _).le] at hh
  have ht := mul_le_mul he hh (mul_nonneg (exp_pos _).le
    (integral_nonneg hf.nonneg)) (hb.trans he)
  have hp := mul_le_mul_of_nonneg_left ht (exp_pos (-2 * u μ - 2 * u ν)).le
  rw [hm.reference hb, hn.reference (hb.trans he), integral_scale (by positivity),
    integral_scale (mul_nonneg (hb.trans he) (exp_pos _).le)]
  have h₁ : -2 * u μ = -2 * u μ - 2 * u ν + 2 * u ν := by ring
  have h₂ : -2 * u ν = -2 * u μ - 2 * u ν + 2 * u μ := by ring
  calc
    _ = exp (-2 * u μ - 2 * u ν) * (β * (exp (2 * u ν) * ∫ z, f z ∂series (both μ))) := by
      conv_lhs => rw [h₁, exp_add]
      ring
    _ ≤ _ := hp
    _ = β' * exp (-2 * u ν) * ∫ z, f z ∂series (both ν) := by
      conv_rhs => rw [h₂, exp_add]
      ring

theorem Ordered.update_le (ho : Ordered μ ν) (hm : Admissible μ) (hn : Admissible ν)
    (hb : 0 ≤ β) (he : β ≤ β') : Ordered (update β μ) (update β' ν) :=
  (ho.below.update_le hm hn hb he).ordered (hm.update_regular hb) (hn.update_regular (hb.trans he))

theorem Below.h_le (ho : Below μ ν) : h μ ≤ h ν := ho _ ratio_test

theorem Below.gap_le (ho : Below μ ν) (hm : Admissible μ) (hn : Admissible ν) :
    mass μ - h μ ≤ mass ν - h ν := by
  have := hm.finite
  have := hn.finite
  have hh := ho _ deficit_test
  rw [integral_sub (integrable_const _) (ratio_integrable _),
    integral_sub (integrable_const _) (ratio_integrable _)] at hh
  exact hh

/-- The two inequalities of Lemma 4.5 for measures of arbitrary support. -/
theorem Ordered.contraction (ho : Ordered μ ν) (hm : Admissible μ) (hn : Admissible ν)
    (hb : 0 ≤ β) :
    0 ≤ h (update β ν) - h (update β μ) ∧
      h (update β ν) - h (update β μ) ≤ β * exp (h ν) * (h ν - h μ) := by
  have hs := ho.below.update_le hm hn hb le_rfl
  have hg := hs.gap_le (hm.update_regular hb) (hn.update_regular hb)
  rw [hm.update_mass hb, hn.update_mass hb] at hg
  have ha := mul_le_mul_of_nonneg_left (add_one_le_exp (h μ - h ν))
    (mul_nonneg hb (exp_pos (h ν)).le)
  rw [mul_assoc β _ (exp _), ← exp_add, add_sub_cancel] at ha
  exact ⟨sub_nonneg.mpr hs.h_le, by linarith only [hg, ha]⟩

end

end

end Papers.arxiv_2611_05981.Symmetric
