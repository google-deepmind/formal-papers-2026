/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianBayesResidual
import Mathlib.Tactic

/-! # Mean convergence of the posterior residual in Appendix A.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp MeasureTheory ProbabilityTheory Filter
open scoped Matrix.Norms.L2Operator Topology

/-- Sample marginal of the spherical Gaussian experiment with known zero means. -/
noncomputable abbrev sphericalDataLaw (n p q : ℕ) (ρ : ℝ) : Measure (SphericalSample n p q) :=
  (dataParameterLaw (sphericalDirectionPrior p q) (sphericalSamplingKernel n p q ρ)).fst

/-- The operator norm δₙ of the posterior matrix residual in (A.3). -/
noncomputable def sphericalPosteriorResidual (n p q : ℕ) (ρ : ℝ) (d : SphericalSample n p q) : ℝ :=
  let S := empiricalGram (fun i ↦ (d i).ofLp)
  let J := dataParameterLaw (sphericalDirectionPrior p q) (sphericalSamplingKernel n p q ρ)
  ‖posteriorOracleMatrix S (((p + 1 : ℕ) : ℝ) / n) (((q + 1 : ℕ) : ℝ) / n) ρ *
    posteriorSecondMoment (J.condKernel d) (fun θ : SphericalParameters p q ↦ θ.1.val)
      (fun θ ↦ θ.2.val)‖

theorem sphericalPosteriorResidual_nonneg (n p q : ℕ) (ρ : ℝ) (d : SphericalSample n p q) :
    0 ≤ sphericalPosteriorResidual n p q ρ d := norm_nonneg _

theorem integrable_sphericalPosteriorResidual (n p q : ℕ) (ρ : ℝ) (hρ : |ρ| < 1) :
    Integrable (sphericalPosteriorResidual n p q ρ) (sphericalDataLaw n p q ρ) := by
  cases n with
  | zero =>
    have h : sphericalPosteriorResidual 0 p q ρ = fun _ ↦ sphericalPosteriorResidual 0 p q ρ 0 :=
      funext fun d ↦ congrArg _ (Subsingleton.elim d 0)
    rw [h]
    exact integrable_const _
  | succ n => exact (spherical_gaussian_mean_posterior_residual_le _ p q ρ (Nat.succ_pos n) hρ).1

/-- The bound for the mean residual is independent of the dimensions. -/
theorem spherical_gaussian_mean_residual_tendsto_zero (p q : ℕ → ℕ) (ρ : ℝ) (hρ : |ρ| < 1) :
    Tendsto (fun n ↦ ∫ d, sphericalPosteriorResidual n (p n) (q n) ρ d
      ∂sphericalDataLaw n (p n) (q n) ρ) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun n : ℕ ↦ (ρ^2 / (1 - ρ^2)) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using hinv.const_mul (ρ^2 / (1 - ρ^2))
  have hr := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hs
  have hb : Tendsto (fun n : ℕ ↦ 2 / (n : ℝ) + 2 * Real.sqrt (ρ^2 / (n * (1 - ρ^2))))
      atTop (𝓝 0) := by
    have he (n : ℕ) : ρ^2 / ((n : ℝ) * (1 - ρ^2)) = (ρ^2 / (1 - ρ^2)) * (n : ℝ)⁻¹ := by
      simp only [div_eq_mul_inv, _root_.mul_inv_rev, mul_assoc]
    simpa only [he, div_eq_mul_inv, Function.comp_def, mul_zero, Real.sqrt_zero, add_zero] using
      (hinv.const_mul 2).add (hr.const_mul 2)
  apply squeeze_zero' (Eventually.of_forall fun n ↦
    integral_nonneg (sphericalPosteriorResidual_nonneg n (p n) (q n) ρ)) _ hb
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (spherical_gaussian_mean_posterior_residual_le n (p n) (q n) ρ (by omega) hρ).2

end Papers.arxiv_2612_50207
