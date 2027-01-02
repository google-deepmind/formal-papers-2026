/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PosteriorQuadraticScore
public import Papers.arxiv_2612_50207.PosteriorCoordinateBlocks
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic

/-! # Tangential derivatives of a weight on two spheres -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp InnerProductSpace
open scoped RealInnerProductSpace

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
local notation "E" => EuclideanSpace ℝ ι
local notation "F" => EuclideanSpace ℝ κ

/-- A coordinate of the tangential gradient of a weight. On the sphere, projecting the
coordinate vector onto the tangent space at `u` gives `eᵢ − uᵢ u`, and likewise at `v`. -/
noncomputable def posteriorWeightTangent (g : E × F → ℝ) (u : E) (v : F) :
    ι ⊕ κ → ℝ
  | .inl i => fderiv ℝ (fun x ↦ g (x,v)) u (EuclideanSpace.single i 1 - u i • u)
  | .inr i => fderiv ℝ (fun y ↦ g (u,y)) v (EuclideanSpace.single i 1 - v i • v)

private theorem projected_gradient_apply {k : Type*} [Fintype k] [DecidableEq k]
    (L : EuclideanSpace ℝ k →L[ℝ] ℝ) (x : EuclideanSpace ℝ k) (i : k) :
    let t := (toDual ℝ (EuclideanSpace ℝ k)).symm L
    L (EuclideanSpace.single i 1 - x i • x) = (t - ⟪t,x⟫ • x) i := by
  intro t
  have he : ∀ y, L y = ⟪t,y⟫ := fun y ↦ by
    rw [← toDual_apply_apply, show toDual ℝ _ t = L from (toDual ℝ _).apply_symm_apply L]
  rw [he, inner_sub_right, real_inner_smul_right, EuclideanSpace.inner_single_right]
  change 1 * t i - x i * ⟪t,x⟫ = t i - ⟪t,x⟫ * x i
  ring

/-- The ambient gradients are the Riesz representatives of the partial derivatives.
Subtracting their radial components gives the two vectors in the weighted identity. -/
theorem posteriorWeightTangent_eq_projected_gradients (g : E × F → ℝ) (u : E) (v : F) :
    let a := (toDual ℝ E).symm (fderiv ℝ (fun x ↦ g (x,v)) u)
    let b := (toDual ℝ F).symm (fderiv ℝ (fun y ↦ g (u,y)) v)
    posteriorWeightTangent g u v = posteriorJoined (a - ⟪a,u⟫ • u) (b - ⟪b,v⟫ • v) := by
  intro a b
  funext i
  cases i with
  | inl i => exact projected_gradient_apply (fderiv ℝ (fun x ↦ g (x,v)) u) u i
  | inr i => exact projected_gradient_apply (fderiv ℝ (fun y ↦ g (u,y)) v) v i

/-- Every component of the tangential gradient is continuous for an ambient C¹ weight. -/
theorem continuous_posteriorWeightTangent (g : E × F → ℝ) (hg : ContDiff ℝ 1 g) (i : ι ⊕ κ) :
    Continuous (fun z : E × F ↦ posteriorWeightTangent g z.1 z.2 i) := by
  cases i with
  | inl i =>
    have h (z : E × F) : fderiv ℝ (fun x ↦ g (x,z.2)) z.1 =
        (fderiv ℝ g z).comp (ContinuousLinearMap.inl ℝ E F) :=
      ((hg.differentiable (by decide) z).hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left _ _)).fderiv
    simp only [posteriorWeightTangent, h]
    exact (hg.continuous_fderiv_apply (by decide)).comp
      (show Continuous (fun z : E × F ↦ (z, (EuclideanSpace.single i 1 - z.1 i • z.1, (0:F)))) by
        fun_prop)
  | inr i =>
    have h (z : E × F) : fderiv ℝ (fun y ↦ g (z.1,y)) z.2 =
        (fderiv ℝ g z).comp (ContinuousLinearMap.inr ℝ E F) :=
      ((hg.differentiable (by decide) z).hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right _ _)).fderiv
    simp only [posteriorWeightTangent, h]
    exact (hg.continuous_fderiv_apply (by decide)).comp
      (show Continuous (fun z : E × F ↦ (z, ((0:E), EuclideanSpace.single i 1 - z.2 i • z.2))) by
        fun_prop)

omit [Fintype ι] [Fintype κ] in
/-- A constant unit weight has zero tangential derivative in both views. -/
@[simp] theorem posteriorWeightTangent_one (u : E) (v : F) (i : ι ⊕ κ) :
    posteriorWeightTangent (fun _ ↦ 1) u v i = 0 := by
  cases i <;> simp [posteriorWeightTangent]

private theorem projected_coordinate {k : Type*} [Fintype k] [DecidableEq k]
    (x : EuclideanSpace ℝ k) (i j : k) :
    fderiv ℝ (fun a : EuclideanSpace ℝ k ↦ a j) x (EuclideanSpace.single i 1 - x i • x) =
      (1 : Matrix k k ℝ) i j - x i * x j := by
  rw [show fderiv ℝ (fun a : EuclideanSpace ℝ k ↦ a j) x =
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : k ↦ ℝ) j from
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : k ↦ ℝ) j).fderiv]
  by_cases h : i = j
  · subst j
    simp [PiLp.proj_apply]
  · simp [PiLp.proj_apply, h, Ne.symm h]

/-- Product rule for a weight times a coordinate, differentiated tangentially in the first view. -/
theorem posterior_weighted_coordinate_tangent_left (g : E × F → ℝ) (hg : ContDiff ℝ 1 g)
    (u : E) (v : F) (i : ι) (j : ι ⊕ κ) :
    fderiv ℝ (fun x ↦ g (x,v) * posteriorJoined x v j) u (EuclideanSpace.single i 1 - u i • u) =
      g (u,v) * posteriorCoordinateTest u v (.inl i) j +
        posteriorWeightTangent g u v (.inl i) * posteriorJoined u v j := by
  have h₁ : ContDiff ℝ 1 (fun x : E ↦ g (x,v)) := hg.comp (contDiff_id.prodMk contDiff_const)
  have h₂ : ContDiff ℝ 1 (fun x : E ↦ posteriorJoined x v j) :=
    (posteriorJoined_coordinate_contDiff j).comp (contDiff_id.prodMk contDiff_const)
  rw [fderiv_fun_mul (h₁.differentiable (by decide) u) (h₂.differentiable (by decide) u)]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, posteriorWeightTangent]
  have ht : fderiv ℝ (fun x ↦ posteriorJoined x v j) u
      (EuclideanSpace.single i 1 - u i • u) = posteriorCoordinateTest u v (.inl i) j := by
    cases j with
    | inl j => exact projected_coordinate u i j
    | inr j => simp [posteriorJoined, posteriorCoordinateTest]
  rw [ht]
  ring

/-- Product rule for a weight times a coordinate, differentiated tangentially in the second view. -/
theorem posterior_weighted_coordinate_tangent_right (g : E × F → ℝ) (hg : ContDiff ℝ 1 g)
    (u : E) (v : F) (i : κ) (j : ι ⊕ κ) :
    fderiv ℝ (fun y ↦ g (u,y) * posteriorJoined u y j) v (EuclideanSpace.single i 1 - v i • v) =
      g (u,v) * posteriorCoordinateTest u v (.inr i) j +
        posteriorWeightTangent g u v (.inr i) * posteriorJoined u v j := by
  have h₁ : ContDiff ℝ 1 (fun y : F ↦ g (u,y)) := hg.comp (contDiff_const.prodMk contDiff_id)
  have h₂ : ContDiff ℝ 1 (fun y : F ↦ posteriorJoined u y j) :=
    (posteriorJoined_coordinate_contDiff j).comp (contDiff_const.prodMk contDiff_id)
  rw [fderiv_fun_mul (h₁.differentiable (by decide) v) (h₂.differentiable (by decide) v)]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, posteriorWeightTangent]
  have ht : fderiv ℝ (fun y ↦ posteriorJoined u y j) v
      (EuclideanSpace.single i 1 - v i • v) = posteriorCoordinateTest u v (.inr i) j := by
    cases j with
    | inl j => simp [posteriorJoined, posteriorCoordinateTest]
    | inr j => exact projected_coordinate v i j
  rw [ht]
  ring

end Papers.arxiv_2612_50207
