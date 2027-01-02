/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianRadialSecondMoments
public import Papers.arxiv_2612_50207.SphericalPosteriorExperiment
public import Papers.arxiv_2612_50207.PosteriorMeanResidual
public import Papers.arxiv_2612_50207.PosteriorMeasurability
public import Papers.arxiv_2612_50207.PosteriorResidual
import Mathlib.Tactic

/-! # Gaussian radial moments and the mean posterior residual in Appendix A.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open MeasureTheory ProbabilityTheory Matrix Metric
open scoped Matrix.Norms.L2Operator

variable (n p q : ℕ) (ρ : ℝ)

local notation "D" => SphericalSample n p q
local notation "Θ" => SphericalParameters p q
local notation "U" => (fun θ : Θ ↦ Subtype.val (Prod.fst θ))
local notation "V" => (fun θ : Θ ↦ Subtype.val (Prod.snd θ))
local notation "S" => (fun d : D ↦ empiricalGram (fun i ↦ WithLp.ofLp (d i)))
local notation "L" => sphericalSamplingKernel n p q ρ
local notation "π" => sphericalDirectionPrior p q
local notation "J" => dataParameterLaw π L
local notation "X" => (fun z : D × Θ ↦ posteriorRadialX (S (Prod.fst z)) ρ (U (Prod.snd z)) (V (Prod.snd z)) ^ 2)
local notation "Y" => (fun z : D × Θ ↦ posteriorRadialY (S (Prod.fst z)) ρ (U (Prod.snd z)) (V (Prod.snd z)) ^ 2)
local notation "F" => (fun z : D × Θ ↦ X z + Y z)
local notation "m" => (ρ ^ 2 / ((n : ℝ) * (1 - ρ ^ 2)))

private theorem measurable_spherical_sample_gram : Measurable S := by
  apply Measurable.of_eval_matrix
  intro i j
  change Measurable (fun d : D ↦ (n : ℝ)⁻¹ * ∑ k, d k i * d k j)
  fun_prop

/-- Under the joint law of the uniform directions and their Gaussian observations,
each squared radial derivative has mean ρ²/[n(1−ρ²)]. The same equalities hold
when one first averages over the posterior and then over the observations. -/
theorem spherical_joint_radial_second_moments (hn : 0 < n) (hρ : |ρ| < 1) :
    (Integrable X J ∧ (∫ z, X z ∂J) = m ∧
      (∫ d, ∫ θ, X (d, θ) ∂(J).condKernel d ∂(J).fst) = m) ∧
    (Integrable Y J ∧ (∫ z, Y z ∂J) = m ∧
      (∫ d, ∫ θ, Y (d, θ) ∂(J).condKernel d ∂(J).fst) = m) := by
  have hS := measurable_spherical_sample_gram n p q
  have hU : Measurable U := measurable_subtypeVal.comp measurable_fst
  have hV : Measurable V := measurable_subtypeVal.comp measurable_snd
  obtain ⟨hX,hY⟩ := measurable_radial_squares _ _ _ ρ
    (hS.comp (measurable_fst (β := Θ))) (hU.comp (measurable_snd (α := D)))
    (hV.comp (measurable_snd (α := D)))
  have hrow (θ : Θ) := sphericalSamplingKernel_rows n p q ρ θ
  have hf (θ : Θ) := gaussian_radial_second_moments (L θ) (fun i d ↦ d i) (U θ) (V θ)
    ρ hn hρ (mem_sphere_zero_iff_norm.mp θ.1.property) (mem_sphere_zero_iff_norm.mp θ.2.property)
    (hrow θ).1 (hrow θ).2
  exact ⟨posterior_average_of_sampling_mean π L X hX (fun _ ↦ sq_nonneg _) m
    (Filter.Eventually.of_forall fun θ ↦ (hf θ).1),
    posterior_average_of_sampling_mean π L Y hY (fun _ ↦ sq_nonneg _) m
    (Filter.Eventually.of_forall fun θ ↦ (hf θ).2)⟩

private theorem spherical_radial_sum_mean (hn : 0 < n) (hρ : |ρ| < 1) :
    Integrable F J ∧ (∫ z, F z ∂J) = 2 * m := by
  obtain ⟨⟨hiX,hX,_⟩,hiY,hY,_⟩ := spherical_joint_radial_second_moments n p q ρ hn hρ
  exact ⟨hiX.add hiY, by rw [integral_add hiX hiY, hX, hY, two_mul]⟩

/-- The unconditional bound on ζₙ in (A.3) follows from the Gaussian experiment alone. -/
theorem spherical_mean_posterior_radial_error_le (hn : 0 < n) (hρ : |ρ| < 1) :
    let ζ := fun d ↦ ∫ θ, Real.sqrt (F (d, θ)) ∂(J).condKernel d
    Integrable ζ (J).fst ∧ (∫ d, ζ d ∂(J).fst) ≤ Real.sqrt (2 * m) := by
  obtain ⟨hi,hmean⟩ := spherical_radial_sum_mean n p q ρ hn hρ
  simpa only [← hmean] using posterior_mean_sqrt_le J F hi
    (fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The unconditional residual bound in (A.3), assuming the exact posterior matrix
identity (A.2) for almost every data set. -/
theorem spherical_mean_posterior_residual_le (hn : 0 < n) (hρ : |ρ| < 1)
    (hid : ∀ᵐ d ∂(J).fst, PosteriorMatrixIdentity ((J).condKernel d) U V (S d) ρ n) :
    let δ := fun d ↦ ‖posteriorOracleMatrix (S d) (((p+1 : ℕ) : ℝ) / n)
      (((q+1 : ℕ) : ℝ) / n) ρ * posteriorSecondMoment ((J).condKernel d) U V‖
    Integrable δ (J).fst ∧ (∫ d, δ d ∂(J).fst) ≤ 2 / (n : ℝ) + 2 * Real.sqrt m := by
  intro δ
  have hU : Measurable U := measurable_subtypeVal.comp measurable_fst
  have hV : Measurable V := measurable_subtypeVal.comp measurable_snd
  obtain ⟨hi,hmean⟩ := spherical_radial_sum_mean n p q ρ hn hρ
  have hδ : Measurable δ := measurable_posterior_delta (J).condKernel S U V _ _ ρ
    (measurable_spherical_sample_gram n p q) hU hV
  apply mean_residual_le_of_posterior_bound J F hi (fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
    δ hδ (fun _ ↦ norm_nonneg _) _ m hmean
  filter_upwards [hid] with d hd
  simpa only [Fintype.card_fin] using posterior_residual_bound_of_matrix_identity
    ((J).condKernel d) U V (S d) ρ n hn hU hV
    (Filter.Eventually.of_forall fun θ ↦ mem_sphere_zero_iff_norm.mp θ.1.property)
    (Filter.Eventually.of_forall fun θ ↦ mem_sphere_zero_iff_norm.mp θ.2.property) hd

end Papers.arxiv_2612_50207
