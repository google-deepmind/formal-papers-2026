/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SpherePosteriorIdentity
public import Papers.arxiv_2612_50207.PosteriorWeightTangent
import Mathlib.Tactic

/-! # Sphere integration by parts with a weighted coordinate test -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory

variable (n p q : ℕ)
local notation "I" => Fin (p+1)
local notation "J" => Fin (q+1)
local notation "E" => EuclideanSpace ℝ I
local notation "F" => EuclideanSpace ℝ J
local notation "Θ" => SphericalParameters p q
local notation "U" => (fun θ : Θ ↦ Subtype.val (Prod.fst θ))
local notation "V" => (fun θ : Θ ↦ Subtype.val (Prod.snd θ))
local notation "W" => (fun θ : Θ ↦ posteriorJoined (U θ) (V θ))

/-- Test the posterior integration-by-parts formula in coordinate `i` against
the product of a smooth weight and coordinate `j` of the stacked direction.
Differentiating the weight gives the extra tangent term in Appendix A.1. -/
theorem sphericalPosterior_weighted_coordinate_equations
    (S : Matrix (I ⊕ J) (I ⊕ J) ℝ) (ρ : ℝ) (hS : S.IsHermitian)
    (g : E × F → ℝ) (hg : ContDiff ℝ 1 g) (i j : I ⊕ J) :
    (posteriorViewDimension i - 1) *
      (∫ θ, g (U θ,V θ) * W θ i * W θ j ∂sphericalQuadraticPosterior n p q S ρ) =
      ∫ θ, g (U θ,V θ) * posteriorCoordinateTest (U θ) (V θ) i j +
        posteriorWeightTangent g (U θ) (V θ) i * W θ j +
        (n : ℝ) * (g (U θ,V θ) * W θ j) *
          ((posteriorInteractionMatrix S ρ *ᵥ W θ) i -
            posteriorViewRadial S ρ (U θ) (V θ) i * W θ i)
          ∂sphericalQuadraticPosterior n p q S ρ := by
  let f := fun z : E × F ↦ g z * posteriorJoined z.1 z.2 j
  have hf : ContDiff ℝ 1 f := hg.mul (posteriorJoined_coordinate_contDiff j)
  have htest : (∫ θ, g (U θ,V θ) * W θ i * W θ j ∂sphericalQuadraticPosterior n p q S ρ) =
      ∫ θ, W θ i * f (U θ,V θ) ∂sphericalQuadraticPosterior n p q S ρ :=
    integral_congr_ae (.of_forall fun θ ↦ by dsimp only [f]; ring)
  rw [htest]
  cases i with
  | inl i =>
    rw [show posteriorViewDimension (κ := J) (.inl i) = ((p+1 : ℕ) : ℝ) by
      simp [posteriorViewDimension]]
    refine (sphericalPosterior_coordinate_ibp_left n p q S ρ hS f hf i).trans ?_
    apply integral_congr_ae
    exact .of_forall fun θ ↦ congrArg (· + _)
      (posterior_weighted_coordinate_tangent_left g hg (U θ) (V θ) i j)
  | inr i =>
    rw [show posteriorViewDimension (ι := I) (.inr i) = ((q+1 : ℕ) : ℝ) by
      simp [posteriorViewDimension]]
    refine (sphericalPosterior_coordinate_ibp_right n p q S ρ hS f hf i).trans ?_
    apply integral_congr_ae
    exact .of_forall fun θ ↦ congrArg (· + _)
      (posterior_weighted_coordinate_tangent_right g hg (U θ) (V θ) i j)

end Papers.arxiv_2612_50207
