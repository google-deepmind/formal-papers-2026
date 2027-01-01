/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Four.SmallMoment

/-!
# The scalar estimates after normalisation in §4

We use the reciprocal aspect ratio `s = 1 / R` and write `w = u - R`.
The original dilation is denoted by `T`. The two losses from the bounding
rectangles are `a` for the first body and `η` for the interaction body.
-/

@[expose] public section

namespace Papers.HeineShephard.VolumePolynomials.PlanarInteraction

open MeasureTheory Set Matrix Filter
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

/-- A common upper bound for the input deficits, in units of λ.
The extra unit gives strict inequalities when taking polygonal limits. -/
noncomputable def lossFactor (s : ℝ) : ℝ := 2 + 4 * s / (1 - s) ^ 2

theorem one_le_lossFactor {s : ℝ} (hs : 0 < s) : 1 ≤ lossFactor s := by
  have h : 0 ≤ 4 * s / (1 - s) ^ 2 := by positivity
  unfold lossFactor
  linarith

private theorem scale_loss {s ε δ η a : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hε : 0 < ε) (hδ : 0 ≤ δ)
    (hη : η ≤ δ + ε) (ha : 0 ≤ a) (ha' : a ≤ s * δ) (hη0 : 0 ≤ η)
    (hc : (1 + s) * δ ≤ 2 * Real.sqrt (a * η)) :
    δ + ε < lossFactor s * ε := by
  have hsq := pow_le_pow_left₀ (show 0 ≤ (1 + s) * δ by positivity) hc 2
  rw [mul_pow (2 : ℝ), Real.sq_sqrt (mul_nonneg ha hη0)] at hsq
  have hprod := mul_le_mul ha' hη hη0 (mul_nonneg hs.le hδ)
  have he : δ ≤ 4 * s / (1 - s) ^ 2 * ε := by
    rcases hδ.eq_or_lt with hz | hp
    · rw [← hz]
      positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hs1))]
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [hsq, hprod]
  unfold lossFactor
  linarith only [he, hε]

private theorem weighted_loss {s w T η a : ℝ}
    (hs : 0 < s) (hη : 0 ≤ η) (ha : 0 ≤ a)
    (ha' : a ≤ s - (s + s ^ 2 * w) * T)
    (hc : (1 + s) * (1 - T) ≤ 2 * Real.sqrt (a * η)) :
    w * T ≤ η - (1 - T) := by
  have ham : s * (2 * Real.sqrt (a * η)) ≤ a + s ^ 2 * η := by
    rw [Real.sqrt_mul ha]
    nlinarith only [sq_nonneg (Real.sqrt a - s * Real.sqrt η),
      Real.sq_sqrt ha, congrArg (fun x : ℝ => s ^ 2 * x) (Real.sq_sqrt hη)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
  linarith only [ha', ham, mul_le_mul_of_nonneg_left hc hs.le]

/-- The area and mixed-area inequalities force the dilation close to one.
They also imply the linear restriction `u + b ≤ R + 1`. -/
theorem corner_losses {s ε T b w a η : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hε : 0 < ε) (hsmall : lossFactor s * ε ≤ 1 / 64)
    (hT : 0 < T) (hb : 1 - ε ≤ b) (hw : 0 ≤ w)
    (ha : 0 ≤ a) (ha' : a ≤ s - (s + s ^ 2 * w) * T)
    (hη : 0 ≤ η) (hη' : η ≤ 1 - b * T)
    (hc : (1 + s) * (1 - T) ≤ 2 * Real.sqrt (a * η)) :
    1 - lossFactor s * ε < b * T ∧ w + b ≤ 1 ∧ w ≤ 2 * η := by
  have ha'' : a ≤ s * (1 - T) := by
    linarith only [ha', show 0 ≤ s ^ 2 * w * T by positivity]
  have hδ : 0 ≤ 1 - T := nonneg_of_mul_nonneg_right (ha.trans ha'') hs
  have hin : 1 - b * T ≤ 1 - T + ε := by
    linarith only [mul_le_mul_of_nonneg_right hb hT.le, mul_nonneg hε.le hδ]
  have hbound := scale_loss hs hs1 hε hδ (hη'.trans hin) ha ha'' hη hc
  have hwt := weighted_loss hs hη ha ha' hc
  refine ⟨by linarith, ?_, ?_⟩
  · apply le_of_mul_le_mul_right _ hT
    linarith only [hη', hwt]
  · have hlo : 1 / 2 ≤ T := by linarith only [hε, hbound, hsmall]
    linarith only [hwt, hδ, mul_le_mul_of_nonneg_left hlo hw]

/-- Comparison of the logarithmic estimates at λ and at a larger fixed multiple of λ. -/
theorem loss_scale_log {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    2 * (8704 * (lossFactor s * ε) ^ 2 * Real.log (1 / (lossFactor s * ε))) ≤
      (17408 * (lossFactor s) ^ 2) * ε ^ 2 * Real.log (1 / ε) := by
  have hl := one_le_lossFactor hs
  have hp := one_pos.trans_le hl
  have hle : ε ≤ lossFactor s * ε := le_mul_of_one_le_left hε.le hl
  have hlog := Real.log_le_log (by positivity : 0 < 1 / (lossFactor s * ε))
    (one_div_le_one_div_of_le hε hle)
  linarith only [mul_le_mul_of_nonneg_left hlog (sq_nonneg (lossFactor s * ε))]

end Papers.HeineShephard.VolumePolynomials.PlanarInteraction
