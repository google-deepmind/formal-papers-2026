/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianPosteriorResidual
public import Papers.arxiv_2612_50207.SpherePosteriorIdentity
public import Papers.arxiv_2612_50207.SphericalSampleLikelihood
public import Papers.arxiv_2612_50207.PosteriorBayesDensity
import Mathlib.Tactic

/-! # Bayes' formula and the Gaussian posterior residual in Appendix A.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open MeasureTheory ProbabilityTheory Matrix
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

/-- Under independent Gaussian sampling conditional on the unit directions, the
quadratic tilt of the sphere prior is a version of the posterior given the sample. -/
theorem spherical_condKernel_eq_quadratic_posterior (hρ : |ρ| < 1) :
    ∀ᵐ d ∂(J).fst, (J).condKernel d = sphericalQuadraticPosterior n p q (S d) ρ := by
  let ell := fun z : D × Θ ↦ posteriorLogTilt (S z.1) ρ n (U z.2,V z.2)
  let c := ((Real.sqrt (1-ρ^2))⁻¹)^n
  have hc : 0 < c :=
    pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).2 hρ)))) _
  have hi (d : D) : Integrable (fun θ ↦ Real.exp (ell (d,θ))) π := by
    have hℓ := (posteriorLogTilt_contDiff (S d) ρ n).continuous
    exact (show Continuous (fun θ : Θ ↦ Real.exp (posteriorLogTilt (S d) ρ n (U θ,V θ)))
      by fun_prop).integrable_of_hasCompactSupport (.of_compactSpace _)
  exact posterior_eq_tilted_of_sampling_density π L
    (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin (p+1) ⊕ Fin (q+1))))
    ell c hc (measurable_spherical_sample_logTilt n p q ρ) hi
    (sphericalSamplingKernel_withDensity n p q ρ hρ)

/-- Equation (A.2) for the conditional law in the Gaussian experiment. -/
theorem spherical_condKernel_matrix_identity (hn : 0 < n) (hρ : |ρ| < 1) :
    ∀ᵐ d ∂(J).fst, PosteriorMatrixIdentity ((J).condKernel d) U V (S d) ρ n := by
  filter_upwards [spherical_condKernel_eq_quadratic_posterior n p q ρ hρ] with d hd
  rw [hd]
  exact sphericalSample_posterior_matrix_identity n p q ρ hn d

/-- The mean operator norm of the residual in (A.3), under the spherical
Gaussian experiment with known zero means. -/
theorem spherical_gaussian_mean_posterior_residual_le (hn : 0 < n) (hρ : |ρ| < 1) :
    let δ := fun d ↦ ‖posteriorOracleMatrix (S d) (((p+1 : ℕ) : ℝ) / n)
      (((q+1 : ℕ) : ℝ) / n) ρ * posteriorSecondMoment ((J).condKernel d) U V‖
    Integrable δ (J).fst ∧ (∫ d, δ d ∂(J).fst) ≤
      2 / (n : ℝ) + 2 * Real.sqrt (ρ^2 / (n * (1-ρ^2))) :=
  spherical_mean_posterior_residual_le n p q ρ hn hρ
    (spherical_condKernel_matrix_identity n p q ρ hn hρ)

end Papers.arxiv_2612_50207
