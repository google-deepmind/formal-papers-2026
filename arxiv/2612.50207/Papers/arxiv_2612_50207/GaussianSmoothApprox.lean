/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Tactic

/-! # Smooth approximation with the same Lipschitz constant -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory ContinuousLinearMap Metric
open scoped Convolution NNReal ContDiff

/-- Averaging translates against a normalized bump preserves the Lipschitz constant.
At scale `r` it changes the function by at most `K*r`, uniformly on the whole space. -/
theorem exists_smooth_lipschitz_dist_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith K f)
    {r : ℝ} (hr : 0 < r) :
    ∃ g : E → ℝ, ContDiff ℝ 1 g ∧ LipschitzWith K g ∧ ∀ x, dist (g x) (f x) ≤ K*r := by
  borelize E
  let μ : Measure E := .addHaar
  let φ : ContDiffBump (0 : E) := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  let g : E → ℝ := φ.normed μ ⋆[lsmul ℝ ℝ, μ] f
  have hi := hf.continuous.locallyIntegrable (μ := μ)
  have hcomp := φ.hasCompactSupport_normed (μ := μ)
  have existsAt := hcomp.convolutionExists_left (lsmul ℝ ℝ) φ.continuous_normed hi
  refine ⟨g, hcomp.contDiff_convolution_left _ φ.contDiff_normed hi, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist ((φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) x) ((φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) y) ≤ _
    rw [dist_eq_norm, convolution_def, convolution_def, ← integral_sub (existsAt x) (existsAt y)]
    calc
      _ ≤ ∫ z, φ.normed μ z * (K * dist x y) ∂μ := by
        apply norm_integral_le_of_norm_le ((φ.integrable_normed (μ := μ)).mul_const _)
        filter_upwards with z
        change ‖φ.normed μ z * f (x-z) - φ.normed μ z * f (y-z)‖ ≤ _
        rw [← mul_sub, norm_mul, Real.norm_of_nonneg (φ.nonneg_normed z)]
        apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed z)
        simpa [← dist_eq_norm] using hf.dist_le_mul (x-z) (y-z)
      _ = _ := by rw [integral_mul_const, φ.integral_normed, one_mul]
  · intro x
    apply φ.dist_normed_convolution_le hf.continuous.aestronglyMeasurable
    intro y hy
    exact (hf.dist_le_mul y x).trans (mul_le_mul_of_nonneg_left (mem_ball.mp hy).le K.coe_nonneg)

end Papers.arxiv_2612_50207
