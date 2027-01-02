/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SchurEdgeRegularAt
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/-! # The Gaussian signed covariance estimate used in Proposition C.2 -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix MeasureTheory ProbabilityTheory Set

/-- An observation-by-feature matrix of independent real standard Gaussian entries. -/
noncomputable abbrev gaussianDesignLaw (n p : ℕ) : Measure (Matrix (Fin n) (Fin p) ℝ) :=
  Measure.pi fun _ ↦ Measure.pi fun _ ↦ gaussianReal 0 1

instance (n p : ℕ) : IsProbabilityMeasure (gaussianDesignLaw n p) := by
  unfold gaussianDesignLaw
  exact Measure.pi.instIsProbabilityMeasure _

/-- Uniform tightness at the leftmost regular edge for deterministic signed weights.
This is the Gaussian specialization of Fan and Johnstone, Theorems 2.7 and 2.9,
in the observation-divisor convention. In their notation the feature dimension
is `p`, the design is `X / √p`, and the population weights are `(p/n) W`.
Gaussian orthogonal invariance allows arbitrary real symmetric `W` with the
specified spectrum. The bound is stated on their feature scale `p^(−2/3)`.
The scalar map is on its first positive branch. -/
def FanJohnstoneGaussianLeftEdgeEstimate : Prop :=
  ∀ (lo hi b B K ε : ℝ), 0 < lo → 0 < b → 0 < ε →
    ∃ D > (0 : ℝ), ∃ n₀ : ℕ, ∀ (n p : ℕ) (hp : 0 < p), n₀ ≤ n → 0 < n →
      (p : ℝ) / n ∈ Icc lo hi → ∀ (h : Fin n → ℝ) (x t : ℝ),
      SchurEdgeRegularAt p x h b B t → (∀ j, |finiteSchurWeights h t j| ≤ K) →
      ∀ (W : Matrix (Fin n) (Fin n) ℝ), W.IsHermitian →
      W.charpoly = (diagonal (finiteSchurWeights h t)).charpoly →
      ∀ hQ : ∀ X : Matrix (Fin n) (Fin p) ℝ, ((n : ℝ)⁻¹ • (Xᵀ * W * X)).IsHermitian,
      (gaussianDesignLaw n p).real {X | D * (p : ℝ) ^ (-(2/3 : ℝ)) <
        |(hQ X).eigenvalues₀ ⟨p-1, by simpa using Nat.sub_lt hp zero_lt_one⟩ -
          finiteShiftedEdge p 0 h t|} ≤ ε

end Papers.arxiv_2612_50207
