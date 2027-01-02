/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PosteriorAveraging
import Mathlib.Tactic

/-! # Integrating the posterior bounds in Appendix A.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open MeasureTheory ProbabilityTheory

variable {D Θ : Type*} [MeasurableSpace D] [MeasurableSpace Θ] [StandardBorelSpace Θ]
  [Nonempty Θ] (J : Measure (D × Θ)) [IsProbabilityMeasure J]
  (F : D × Θ → ℝ) (hi : Integrable F J) (hpos : ∀ z, 0 ≤ F z)

include hi hpos

/-- The mean of the posterior radial error is at most the square root of its
joint second moment. -/
theorem posterior_mean_sqrt_le :
    Integrable (fun d ↦ ∫ θ, Real.sqrt (F (d, θ)) ∂J.condKernel d) J.fst ∧
    (∫ d, ∫ θ, Real.sqrt (F (d, θ)) ∂J.condKernel d ∂J.fst) ≤ Real.sqrt (∫ z, F z ∂J) := by
  obtain ⟨hs, hle⟩ := integrable_sqrt_mean_le J F hi hpos
  exact ⟨hs.integral_condKernel, (Measure.integral_condKernel hs).le.trans hle⟩

/-- Integrating a conditional residual bound with total joint second moment
`2*m` gives the constant `2*sqrt m` in the unconditional inequality. -/
theorem mean_residual_le_of_posterior_bound
    (δ : D → ℝ) (hδ : Measurable δ) (hδpos : ∀ d, 0 ≤ δ d) (a m : ℝ)
    (hmean : (∫ z, F z ∂J) = 2 * m)
    (hb : ∀ᵐ d ∂J.fst, δ d ≤ a + Real.sqrt (2 * ∫ θ, F (d, θ) ∂J.condKernel d)) :
    Integrable δ J.fst ∧ (∫ d, δ d ∂J.fst) ≤ a + 2 * Real.sqrt m := by
  let H := fun d ↦ ∫ θ, F (d, θ) ∂J.condKernel d
  have hiH : Integrable H J.fst := hi.integral_condKernel
  have hH : (∫ d, H d ∂J.fst) = 2 * m := (Measure.integral_condKernel hi).trans hmean
  obtain ⟨hs, hle⟩ := integrable_sqrt_mean_le J.fst (fun d ↦ 2 * H d)
    (hiH.const_mul 2) (fun d ↦ mul_nonneg (by norm_num) (integral_nonneg fun θ ↦ hpos (d, θ)))
  have hmajor : Integrable (fun d ↦ a + Real.sqrt (2 * H d)) J.fst := (integrable_const a).add hs
  have hI : Integrable δ J.fst := hmajor.mono' hδ.aestronglyMeasurable <|
    hb.mono fun d hd ↦ by simpa only [Real.norm_eq_abs, abs_of_nonneg (hδpos d)] using hd
  refine ⟨hI, (integral_mono_ae hI hmajor hb).trans ?_⟩
  rw [integral_add (integrable_const a) hs, integral_const, probReal_univ, one_smul]
  apply add_le_add_right
  refine hle.trans_eq ?_
  rw [integral_const_mul, hH, show (2 : ℝ) * (2 * m) = 4 * m by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

end Papers.arxiv_2612_50207
