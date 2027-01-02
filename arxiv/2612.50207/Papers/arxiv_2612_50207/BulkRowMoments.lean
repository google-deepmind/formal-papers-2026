/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianSchurMoments
import Mathlib.Tactic.Linarith

/-! # Mean-square bounds for a Gaussian row quadratic form -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

/-- The squared error of a normalized Gaussian quadratic form about its normalized trace
is integrable, with an explicit bound in terms of the matrix operator norm. -/
theorem normalizedGaussianQuad_mse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (K : Matrix ι ι ℝ) :
    let μ := stdGaussian (EuclideanSpace ℝ ι)
    let Z := fun z ↦ gaussianQuad K z / (n : ℝ) - K.trace / n
    Integrable (fun z ↦ (Z z)^2) μ ∧
      (∫ z, (Z z)^2 ∂μ) ≤ 2 * Fintype.card ι * ‖K‖^2 / (n : ℝ)^2 := by
  intro μ Z
  obtain ⟨hLp, hm, hv⟩ := gaussianQuad_moments K
  let f := fun z ↦ gaussianQuad K z / (n : ℝ)
  have hf : MemLp f 2 μ := by simpa [f, div_eq_mul_inv, mul_comm] using hLp.const_mul (n : ℝ)⁻¹
  have hmean : (∫ z, f z ∂μ) = K.trace / n := by
    simp only [f, div_eq_mul_inv, integral_mul_const, hm, μ]
  constructor
  · exact (hf.sub (memLp_const (K.trace / (n : ℝ)))).integrable_sq
  · change (∫ z, (f z - K.trace / n)^2 ∂μ) ≤ _
    rw [← hmean, ← variance_eq_integral hf.aemeasurable]
    change Var[fun z ↦ gaussianQuad K z / (n : ℝ); μ] ≤ _
    simp only [div_eq_mul_inv, variance_mul_const, inv_pow]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hv (inv_nonneg.mpr (sq_nonneg (n : ℝ)))

/-- A uniform deterministic change in the target of a mean-square estimate is permitted
even when the new target and the estimator use the same observation. -/
theorem integrable_sq_sub_of_perturbation {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f g h : Ω → ℝ} {V δ : ℝ}
    (hint : Integrable (fun z ↦ (f z - g z)^2) μ)
    (hV : (∫ z, (f z - g z)^2 ∂μ) ≤ V) (hδ : ∀ z, |g z - h z| ≤ δ)
    (hm : AEStronglyMeasurable (fun z ↦ (f z - h z)^2) μ) :
    Integrable (fun z ↦ (f z - h z)^2) μ ∧ (∫ z, (f z - h z)^2 ∂μ) ≤ 2*V + 2*δ^2 := by
  have hbound (z : Ω) : (f z - h z)^2 ≤ 2*(f z - g z)^2 + 2*δ^2 := by
    have hs := sq_le_sq' (abs_le.mp (hδ z)).1 (abs_le.mp (hδ z)).2
    nlinarith [sq_nonneg ((f z - g z) - (g z - h z))]
  have hI : Integrable (fun z ↦ 2*(f z - g z)^2 + 2*δ^2) μ :=
    (hint.const_mul _).add (integrable_const _)
  have he := hI.mono_nonneg hm (.of_forall fun z ↦ sq_nonneg _) (.of_forall hbound)
  refine ⟨he, (integral_mono he hI hbound).trans ?_⟩
  rw [integral_add (hint.const_mul _) (integrable_const _), integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]
  linarith only [hV]

end Papers.arxiv_2612_50207
