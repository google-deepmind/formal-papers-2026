/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.WeightedPosteriorMatrix
public import Papers.arxiv_2612_50207.CenteredQuadraticPosterior

/-! # The weighted second-moment identity conditional on the Gaussian observations -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory ProbabilityTheory

variable (n p q : ℕ) (ρ : ℝ)
local notation "E" => EuclideanSpace ℝ (Fin (p+1))
local notation "G" => EuclideanSpace ℝ (Fin (q+1))
local notation "J[" k "]" =>
  dataParameterLaw (sphericalDirectionPrior p q) (sphericalSamplingKernel k p q ρ)
local notation "S[" d "]" => empiricalGram (fun i ↦ WithLp.ofLp (d i))

/-- Appendix A.1, the weighted posterior second-moment identity given the Gaussian sample.
On one event of probability one the formula holds for every continuously differentiable
weight. The weight may therefore be selected after observing the data. -/
theorem spherical_condKernel_weighted_matrix_identity (hn : 0 < n) (hρ : |ρ| < 1) :
    ∀ᵐ d ∂sphericalDataLaw n p q ρ, ∀ g : E × G → ℝ, ContDiff ℝ 1 g →
      PosteriorWeightedMatrixIdentity ((J[n]).condKernel d) S[d] ρ n g := by
  filter_upwards [spherical_condKernel_eq_quadratic_posterior n p q ρ hρ] with d hd
  intro g hg
  rw [hd]
  exact sphericalPosterior_weighted_matrix_identity n p q _ ρ hn (empiricalGram_posSemidef _).isHermitian g hg

/-- The same identity given the centered observations. The centered Gram matrix
and all terms of the identity use the original divisor `m+1`. -/
theorem spherical_centered_condKernel_weighted_matrix_identity (m : ℕ) (hρ : |ρ| < 1) :
    ∀ᵐ d ∂sphericalDataLaw (m+1) p q ρ, ∀ g : E × G → ℝ, ContDiff ℝ 1 g →
      PosteriorWeightedMatrixIdentity
        ((sphericalCenteredJointLaw m p q ρ).condKernel (sphericalAnalysisSample true d))
        S[sphericalAnalysisSample true d] ρ (m+1) g := by
  filter_upwards [spherical_centered_condKernel_eq_quadratic_posterior m p q ρ hρ] with d hd
  intro g hg
  rw [hd]
  exact sphericalPosterior_weighted_matrix_identity (m+1) p q _ ρ (Nat.zero_lt_succ _)
    (empiricalGram_posSemidef _).isHermitian g hg

end Papers.arxiv_2612_50207
