/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.TiltedSpherePosterior
public import Papers.arxiv_2612_50207.PosteriorCoordinateBlocks
public import Papers.arxiv_2612_50207.PosteriorQuadraticScore
public import Papers.arxiv_2612_50207.SampleCentering
import Mathlib.Tactic

/-! # The four blocks of the posterior identity (A.2) -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory

variable (n p q : ℕ)
local notation "I" => Fin (p+1)
local notation "J" => Fin (q+1)
local notation "E" => EuclideanSpace ℝ I
local notation "G" => EuclideanSpace ℝ J
local notation "A" => Matrix (I ⊕ J) (I ⊕ J) ℝ
local notation "Θ" => SphericalParameters p q
local notation "U" => (fun θ : Θ ↦ Subtype.val (Prod.fst θ))
local notation "V" => (fun θ : Θ ↦ Subtype.val (Prod.snd θ))

/-- At fixed observations, the posterior specified by the exponential density in Appendix A.1. -/
noncomputable def sphericalQuadraticPosterior (S : A) (ρ : ℝ) : Measure Θ :=
  tiltedSpherePosterior p q (posteriorLogTilt S ρ n)

instance (S : A) (ρ : ℝ) : IsProbabilityMeasure (sphericalQuadraticPosterior n p q S ρ) :=
  tiltedSpherePosterior_probability p q _ (posteriorLogTilt_contDiff S ρ n).continuous

private theorem coordinate_tangent {K : Type*} [Fintype K] [DecidableEq K]
    (x : EuclideanSpace ℝ K) (i j : K) :
    fderiv ℝ (fun a : EuclideanSpace ℝ K ↦ a j) x (EuclideanSpace.single i 1 - x i • x) =
      (1 : Matrix K K ℝ) i j - x i * x j := by
  rw [show fderiv ℝ (fun a : EuclideanSpace ℝ K ↦ a j) x =
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : K ↦ ℝ) j from
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : K ↦ ℝ) j).fderiv]
  by_cases h : i = j
  · subst j
    simp [PiLp.proj_apply]
  · simp [PiLp.proj_apply, h, Ne.symm h]

private theorem coordinate_tangent_left (u : E) (v : G) (i : I) (j : I ⊕ J) :
    fderiv ℝ (fun x ↦ posteriorJoined x v j) u (EuclideanSpace.single i 1 - u i • u) =
      posteriorCoordinateTest u v (.inl i) j := by
  cases j with
  | inl j => exact coordinate_tangent u i j
  | inr j => simp [posteriorJoined, posteriorCoordinateTest]

private theorem coordinate_tangent_right (u : E) (v : G) (i : J) (j : I ⊕ J) :
    fderiv ℝ (fun y ↦ posteriorJoined u y j) v (EuclideanSpace.single i 1 - v i • v) =
      posteriorCoordinateTest u v (.inr i) j := by
  cases j with
  | inl j => simp [posteriorJoined, posteriorCoordinateTest]
  | inr j => exact coordinate_tangent v i j

variable (S : Matrix (Fin (p+1) ⊕ Fin (q+1)) (Fin (p+1) ⊕ Fin (q+1)) ℝ) (ρ : ℝ)
local notation "μ" => sphericalQuadraticPosterior n p q S ρ
local notation "ℓ" => posteriorLogTilt S ρ n
local notation "B" => posteriorInteractionMatrix S ρ

/-- The first-view coordinate integration-by-parts formula of Appendix A.1. -/
theorem sphericalPosterior_coordinate_ibp_left (hS : S.IsHermitian)
    (f : E × G → ℝ) (hf : ContDiff ℝ 1 f) (i : I) :
    (((p+1 : ℕ) : ℝ)-1) * (∫ θ, U θ i * f (U θ,V θ) ∂μ) =
      ∫ θ, fderiv ℝ (fun x ↦ f (x,V θ)) (U θ) (EuclideanSpace.single i 1 - U θ i • U θ) +
        (n : ℝ) * f (U θ,V θ) * ((B *ᵥ posteriorJoined (U θ) (V θ)) (.inl i) -
          posteriorRadialX S ρ (U θ) (V θ) * U θ i) ∂μ := by
  unfold sphericalQuadraticPosterior
  refine (tiltedSphere_coordinate_ibp_left p q ℓ f (posteriorLogTilt_contDiff S ρ n) hf i).trans ?_
  apply integral_congr_ae
  filter_upwards with θ
  rw [posteriorLogTilt_tangent_left S hS ρ n]
  ring

/-- The second-view coordinate integration-by-parts formula of Appendix A.1. -/
theorem sphericalPosterior_coordinate_ibp_right (hS : S.IsHermitian)
    (f : E × G → ℝ) (hf : ContDiff ℝ 1 f) (i : J) :
    (((q+1 : ℕ) : ℝ)-1) * (∫ θ, V θ i * f (U θ,V θ) ∂μ) =
      ∫ θ, fderiv ℝ (fun y ↦ f (U θ,y)) (V θ) (EuclideanSpace.single i 1 - V θ i • V θ) +
        (n : ℝ) * f (U θ,V θ) * ((B *ᵥ posteriorJoined (U θ) (V θ)) (.inr i) -
          posteriorRadialY S ρ (U θ) (V θ) * V θ i) ∂μ := by
  unfold sphericalQuadraticPosterior
  refine (tiltedSphere_coordinate_ibp_right p q ℓ f (posteriorLogTilt_contDiff S ρ n) hf i).trans ?_
  apply integral_congr_ae
  filter_upwards with θ
  rw [posteriorLogTilt_tangent_right S hS ρ n]
  ring

/-- Testing the two posterior integration-by-parts formulas against each coordinate
of the stacked direction gives the four sets of scalar equations in (A.2). -/
theorem sphericalPosterior_coordinate_equations (hS : S.IsHermitian) :
    PosteriorCoordinateEquations μ U V S ρ n := by
  intro i j
  let f := fun z : E × G ↦ posteriorJoined z.1 z.2 j
  have hf : ContDiff ℝ 1 f := posteriorJoined_coordinate_contDiff j
  cases i with
  | inl i =>
    have h := sphericalPosterior_coordinate_ibp_left n p q S ρ hS f hf i
    dsimp only [f] at h
    simp_rw [coordinate_tangent_left p q] at h
    simpa only [posteriorViewDimension, posteriorViewRadial, Fintype.card_fin, posteriorSecondMoment,
      posteriorJoined, Sum.elim_inl] using h
  | inr i =>
    have h := sphericalPosterior_coordinate_ibp_right n p q S ρ hS f hf i
    dsimp only [f] at h
    simp_rw [coordinate_tangent_right p q] at h
    simpa only [posteriorViewDimension, posteriorViewRadial, Fintype.card_fin, posteriorSecondMoment,
      posteriorJoined, Sum.elim_inr] using h

/-- Equation (A.2) for the normalized sphere posterior at every symmetric sample matrix. -/
theorem sphericalPosterior_matrix_identity (hn : 0 < n) (hS : S.IsHermitian) :
    PosteriorMatrixIdentity μ U V S ρ n := by
  exact posterior_matrix_identity_of_coordinate_equations μ U V S ρ
    (measurable_subtypeVal.comp measurable_fst) (measurable_subtypeVal.comp measurable_snd)
    (Filter.Eventually.of_forall fun θ ↦ mem_sphere_zero_iff_norm.mp θ.1.property)
    (Filter.Eventually.of_forall fun θ ↦ mem_sphere_zero_iff_norm.mp θ.2.property)
    n hn (sphericalPosterior_coordinate_equations n p q S ρ hS)

/-- The diagonal blocks have identity corrections. The two off-diagonal blocks
have the corresponding posterior cross-moment corrections. -/
theorem sphericalPosterior_matrix_identity_blocks (hn : 0 < n) (hS : S.IsHermitian) :
    let C := posteriorSecondMoment μ U V
    let K := posteriorOracleMatrix S (((p+1 : ℕ) : ℝ)/n) (((q+1 : ℕ) : ℝ)/n) ρ
    let R := posteriorRadialMoment μ U V (fun θ ↦ posteriorRadialX S ρ (U θ) (V θ))
      (fun θ ↦ posteriorRadialY S ρ (U θ) (V θ))
    (K*C).toBlocks₁₁ = (n : ℝ)⁻¹ • (1 : Matrix I I ℝ) - R.toBlocks₁₁ ∧
    (K*C).toBlocks₁₂ = (n : ℝ)⁻¹ • C.toBlocks₁₂ - R.toBlocks₁₂ ∧
    (K*C).toBlocks₂₁ = (n : ℝ)⁻¹ • C.toBlocks₂₁ - R.toBlocks₂₁ ∧
    (K*C).toBlocks₂₂ = (n : ℝ)⁻¹ • (1 : Matrix J J ℝ) - R.toBlocks₂₂ := by
  intro C K R
  have h := sphericalPosterior_matrix_identity n p q S ρ hn hS
  unfold PosteriorMatrixIdentity at h
  simp only [Fintype.card_fin] at h
  exact ⟨congrArg Matrix.toBlocks₁₁ h, congrArg Matrix.toBlocks₁₂ h,
    congrArg Matrix.toBlocks₂₁ h, congrArg Matrix.toBlocks₂₂ h⟩

/-- In the observed experiment the empirical Gram matrix is always symmetric. -/
theorem sphericalSample_posterior_matrix_identity (hn : 0 < n) (d : SphericalSample n p q) :
    let T := empiricalGram (fun i ↦ (d i).ofLp)
    PosteriorMatrixIdentity (sphericalQuadraticPosterior n p q T ρ) U V T ρ n :=
  sphericalPosterior_matrix_identity n p q _ ρ hn (empiricalGram_posSemidef _).isHermitian

end Papers.arxiv_2612_50207
