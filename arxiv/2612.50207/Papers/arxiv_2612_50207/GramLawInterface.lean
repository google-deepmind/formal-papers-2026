/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! # The two ordinary Gaussian Gram limits used in Proposition C.2

This interface uses only mathlib. The matrix has features in its rows and independent
observations in its columns. The probability space is the finite rectangular matrix itself.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology BoundedContinuousFunction

/-- Eigenvalues of the feature covariance of a features-by-observations matrix. -/
noncomputable def featureEigenvalues {q n : ℕ} (Z : Matrix (Fin q) (Fin n) ℝ) :
    Fin q → ℝ :=
  ((isHermitian_mul_conjTranspose_self Z).smul (show IsSelfAdjoint ((n : ℝ)⁻¹) from rfl)).eigenvalues

/-- The ordinary Marchenko–Pastur measure for a strictly positive feature-to-sample ratio. -/
noncomputable def positiveFeatureMP (γ : ℝ) : Measure ℝ :=
  let a := (1 - Real.sqrt γ)^2
  let b := (1 + Real.sqrt γ)^2
  (1 - γ⁻¹).toNNReal • Measure.dirac 0 +
    (volume.restrict (Ioo a b)).withDensity
      (fun s ↦ ENNReal.ofReal (Real.sqrt ((b-s)*(s-a))/(2*Real.pi*γ*s)))

/-- Classical one-view limits on an increasing schedule, in the normalization of the
paper. The finite Gaussian law, test statistic, and limiting measure are all explicit. -/
def StandardGaussianFeatureGramLimits : Prop :=
  ∀ (N q : ℕ → ℕ) (γ : ℝ), (∀ k, 0 < N k) → (∀ k, 0 < q k) → StrictMono N →
    0 < γ → Tendsto (fun k ↦ (q k : ℝ) / N k) atTop (𝓝 γ) →
    let P := fun k ↦ Measure.pi fun _ : Fin (q k) ↦
      Measure.pi fun _ : Fin (N k) ↦ gaussianReal 0 1
    (∀ t : ℝ, 0 < t → Tendsto (fun k ↦ P k {Z |
      t ≤ |(⨆ j, featureEigenvalues Z j) - (1 + Real.sqrt γ)^2|}) atTop (𝓝 0)) ∧
    (∀ (f : ℝ →ᵇ ℝ) (t : ℝ), 0 < t → Tendsto (fun k ↦ P k {Z |
      t ≤ |(q k : ℝ)⁻¹ * ∑ j, f (featureEigenvalues Z j) -
        ∫ s, f s ∂(positiveFeatureMP γ)|}) atTop (𝓝 0))

end Papers.arxiv_2612_50207
