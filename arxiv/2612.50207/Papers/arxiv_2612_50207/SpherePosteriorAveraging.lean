/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalPosteriorExperiment
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-! # Exponential tilting of the two sphere priors -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open MeasureTheory Metric Real

variable (p q : ℕ)
local notation "E" => EuclideanSpace ℝ (Fin (p+1))
local notation "F" => EuclideanSpace ℝ (Fin (q+1))
local notation "Θ" => SphericalParameters p q

/-- The exponential tilt by the log likelihood on the two spheres, with its
normalizing constant included. -/
noncomputable def tiltedSpherePosterior (ℓ : E × F → ℝ) : Measure Θ :=
  (sphericalDirectionPrior p q).tilted (fun θ ↦ ℓ (θ.1.val, θ.2.val))

/-- The exponential of a continuous log likelihood is integrable on the product
of spheres and the resulting posterior has mass one. -/
theorem tiltedSpherePosterior_probability (ℓ : E × F → ℝ) (hℓ : Continuous ℓ) :
    IsProbabilityMeasure (tiltedSpherePosterior p q ℓ) := by
  apply isProbabilityMeasure_tilted
  exact (show Continuous (fun θ : Θ ↦ exp (ℓ (θ.1.val, θ.2.val))) by fun_prop).integrable_of_hasCompactSupport
    (.of_compactSpace _)

variable {D : Type*} [MeasurableSpace D]

private theorem integral_tilted_real (μ : Measure D) (l f : D → ℝ) :
    (∫ x, f x ∂μ.tilted l) = (∫ x, exp (l x) * f x ∂μ) / ∫ x, exp (l x) ∂μ := by
  rw [integral_tilted]
  simp_rw [smul_eq_mul, div_mul_eq_mul_div]
  exact integral_div _ _

/-- Lift a first-view fiber identity to the normalized posterior. -/
theorem tiltedSphere_integral_left (ℓ : E × F → ℝ) (hℓ : Continuous ℓ)
    (a : ℝ) (g k : Θ → ℝ) (hg : Continuous g) (hk : Continuous k)
    (hf : ∀ v, a * (∫ u, exp (ℓ (u.val,v.val)) * g (u,v) ∂uniformSphereMeasure (p+1)) =
        ∫ u, exp (ℓ (u.val,v.val)) * k (u,v) ∂uniformSphereMeasure (p+1)) :
    a * (∫ θ, g θ ∂tiltedSpherePosterior p q ℓ) = ∫ θ, k θ ∂tiltedSpherePosterior p q ℓ := by
  unfold tiltedSpherePosterior
  rw [integral_tilted_real, integral_tilted_real, mul_div_assoc']
  congr 1
  unfold sphericalDirectionPrior
  have hint (t : Θ → ℝ) (ht : Continuous t) :
      Integrable (fun θ : Θ ↦ exp (ℓ (θ.1.val, θ.2.val)) * t θ) (sphericalDirectionPrior p q) :=
    (show Continuous (fun θ : Θ ↦ exp (ℓ (θ.1.val,θ.2.val)) * t θ) by fun_prop).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [integral_prod_symm _ (hint g hg), integral_prod_symm _ (hint k hk), ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall hf)

/-- Lift a second-view fiber identity to the normalized posterior. -/
theorem tiltedSphere_integral_right (ℓ : E × F → ℝ) (hℓ : Continuous ℓ)
    (a : ℝ) (g k : Θ → ℝ) (hg : Continuous g) (hk : Continuous k)
    (hf : ∀ u, a * (∫ v, exp (ℓ (u.val,v.val)) * g (u,v) ∂uniformSphereMeasure (q+1)) =
        ∫ v, exp (ℓ (u.val,v.val)) * k (u,v) ∂uniformSphereMeasure (q+1)) :
    a * (∫ θ, g θ ∂tiltedSpherePosterior p q ℓ) = ∫ θ, k θ ∂tiltedSpherePosterior p q ℓ := by
  unfold tiltedSpherePosterior
  rw [integral_tilted_real, integral_tilted_real, mul_div_assoc']
  congr 1
  unfold sphericalDirectionPrior
  have hint (t : Θ → ℝ) (ht : Continuous t) :
      Integrable (fun θ : Θ ↦ exp (ℓ (θ.1.val, θ.2.val)) * t θ) (sphericalDirectionPrior p q) :=
    (show Continuous (fun θ : Θ ↦ exp (ℓ (θ.1.val,θ.2.val)) * t θ) by fun_prop).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [integral_prod _ (hint g hg), integral_prod _ (hint k hk), ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall hf)

end Papers.arxiv_2612_50207
