/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.WeightedTraceBounds

/-! # Weighted overlap equations given the Gaussian observations -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix MeasureTheory ProbabilityTheory WithLp

variable (p q : ℕ)
local notation "Θ" => SphericalParameters p q
local notation "E" => EuclideanSpace ℝ (Fin (p+1))
local notation "F" => EuclideanSpace ℝ (Fin (q+1))
local notation "A" => Matrix (Fin (p+1) ⊕ Fin (q+1)) (Fin (p+1) ⊕ Fin (q+1)) ℝ
local notation "S[" d "]" => empiricalGram (fun i ↦ WithLp.ofLp (d i))

/-- Both trace formulas and their error estimates hold for every smooth weight satisfying
the indicated bounds on the product of spheres, on the same data event. -/
def PosteriorWeightedOverlapEstimates (μ : Measure Θ) (S : A) (ρ : ℝ) (n : ℕ) : Prop :=
  ∀ (g : E × F → ℝ), ContDiff ℝ 1 g → ∀ (M L : ℝ),
    (∀ θ : Θ, |g (θ.1.val,θ.2.val)| ≤ M) →
    (∀ θ : Θ, ‖toLp 2 (posteriorWeightTangent g θ.1.val θ.2.val)‖ ≤ L) →
    PosteriorOracleTraceBounds μ S ρ n g M L

/-- Appendix A.1, the projected trace identity and its error bound with known means. -/
theorem spherical_condKernel_weighted_overlap_estimates (n : ℕ) (ρ : ℝ)
    (hn : 0 < n) (hρ : |ρ| < 1) :
    ∀ᵐ d ∂sphericalDataLaw n p q ρ, PosteriorWeightedOverlapEstimates p q
      ((dataParameterLaw (sphericalDirectionPrior p q) (sphericalSamplingKernel n p q ρ)).condKernel d)
      S[d] ρ n := by
  filter_upwards [spherical_condKernel_weighted_matrix_identity n p q ρ hn hρ] with d hd
  intro g hg M L hM hL
  exact (hd g hg).oracle_trace_bounds M L hg hM hL

/-- Appendix A.1 with sample centering and the original divisor m+1. -/
theorem spherical_centered_condKernel_weighted_overlap_estimates (m : ℕ) (ρ : ℝ)
    (hρ : |ρ| < 1) :
    ∀ᵐ d ∂sphericalDataLaw (m+1) p q ρ, PosteriorWeightedOverlapEstimates p q
      ((sphericalCenteredJointLaw m p q ρ).condKernel (sphericalAnalysisSample true d))
      S[sphericalAnalysisSample true d] ρ (m+1) := by
  filter_upwards [spherical_centered_condKernel_weighted_matrix_identity (p := p) (q := q)
    (ρ := ρ) m hρ] with d hd
  intro g hg M L hM hL
  exact (hd g hg).oracle_trace_bounds M L hg hM hL

end Papers.arxiv_2612_50207
