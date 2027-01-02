/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PosteriorGaussianInnovations
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-! # Determinant and precision quadratic form for the spherical Gaussian likelihood -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp

variable {p q : ℕ}
local notation "X" => Fin (p+1)
local notation "Y" => Fin (q+1)
local notation "I" => X ⊕ Y

private theorem unit_dot_self {k : ℕ} (u : EuclideanSpace ℝ (Fin k)) (hu : ‖u‖ = 1) :
    u.ofLp ⬝ᵥ u.ofLp = 1 := by rw [dot_self_eq_normSq, toLp_ofLp, hu, one_pow]

/-- The Gaussian determinant is independent of both unit directions. -/
theorem spherical_covariance_det (u : EuclideanSpace ℝ X) (v : EuclideanSpace ℝ Y) (ρ : ℝ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : (SphericalDesign.covariance ρ u v).det = 1 - ρ^2 := by
  let A : Matrix Y Unit ℝ := fun i _ ↦ ρ^2 * v i
  let B : Matrix Unit Y ℝ := fun _ j ↦ v j
  have hAB : ((ρ • vecMulVec v.ofLp u.ofLp) * (ρ • vecMulVec u.ofLp v.ofLp)) = A * B := by
    rw [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, unit_dot_self u hu, one_smul]
    ext i j
    rw [Matrix.mul_apply]; simp [A, B, vecMulVec_apply]
    ring
  rw [SphericalDesign.covariance, det_fromBlocks_one₁₁, hAB, det_one_sub_mul_comm, det_unique]
  change 1 - ∑ i, v i * (ρ^2 * v i) = 1 - ρ^2
  simp_rw [mul_left_comm (v _) (ρ^2)]
  rw [← Finset.mul_sum]
  change 1 - ρ^2 * (v.ofLp ⬝ᵥ v.ofLp) = _
  rw [unit_dot_self v hv, mul_one]

/-- Strictly subunit correlations give a positive definite joint covariance. -/
theorem spherical_covariance_posDef (u : EuclideanSpace ℝ X) (v : EuclideanSpace ℝ Y) (ρ : ℝ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hρ : |ρ| < 1) : (SphericalDesign.covariance ρ u v).PosDef := by
  apply (posterior_spherical_covariance_posSemidef u v ρ hu hv hρ.le).posDef_iff_det_ne_zero.mpr
  rw [spherical_covariance_det u v ρ hu hv]
  exact (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).2 hρ)).ne'

/-- The precision correction depends only on the projections of the row onto the
two signal directions. -/
theorem spherical_precision_quadratic (u : EuclideanSpace ℝ X) (v : EuclideanSpace ℝ Y) (ρ : ℝ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hρ : |ρ| < 1) (z : EuclideanSpace ℝ I) :
    let a := u.ofLp ⬝ᵥ (fun k ↦ z (Sum.inl k))
    let b := v.ofLp ⬝ᵥ (fun k ↦ z (Sum.inr k))
    z.ofLp ⬝ᵥ ((1 - (SphericalDesign.covariance ρ u v)⁻¹) *ᵥ z.ofLp) =
      (2*ρ*a*b - ρ^2*(a^2+b^2)) / (1-ρ^2) := by
  intro a b
  let w := (SphericalDesign.covariance ρ u v)⁻¹ *ᵥ z.ofLp
  let x := z.ofLp ∘ Sum.inl
  let y := z.ofLp ∘ Sum.inr
  let s := w ∘ Sum.inl
  let t := w ∘ Sum.inr
  let c := u.ofLp ⬝ᵥ s
  let d := v.ofLp ⬝ᵥ t
  have hpos : 0 < 1-ρ^2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).2 hρ)
  have hdet : IsUnit (SphericalDesign.covariance ρ u v).det := by rw [spherical_covariance_det u v ρ hu hv, isUnit_iff_ne_zero]; exact hpos.ne'
  have hcov : (SphericalDesign.covariance ρ u v) *ᵥ w = z.ofLp := by
    dsimp only [w]
    rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  rw [SphericalDesign.covariance, fromBlocks_mulVec] at hcov
  have hx : x = s + (ρ*d) • u.ofLp := by
    funext i
    simpa [x,s,d,t,smul_mulVec,vecMulVec_mulVec,op_smul_eq_mul,mul_assoc]
      using (congrFun hcov (Sum.inl i)).symm
  have hy : y = t + (ρ*c) • v.ofLp := by
    funext i
    simpa [y,t,c,s,smul_mulVec,vecMulVec_mulVec,op_smul_eq_mul,mul_assoc,add_comm]
      using (congrFun hcov (Sum.inr i)).symm
  have ha : a = c + ρ*d := by
    change u.ofLp ⬝ᵥ x = _
    rw [hx, dotProduct_add, dotProduct_smul, unit_dot_self u hu, smul_eq_mul, mul_one]
  have hb : b = d + ρ*c := by
    change v.ofLp ⬝ᵥ y = _
    rw [hy, dotProduct_add, dotProduct_smul, unit_dot_self v hv, smul_eq_mul, mul_one]
  have hxs : x - s = (ρ*d) • u.ofLp := by rw [hx, add_sub_cancel_left]
  have hyt : y - t = (ρ*c) • v.ofLp := by rw [hy, add_sub_cancel_left]
  rw [sub_mulVec, one_mulVec, dotProduct_block]
  change x ⬝ᵥ (x-s) + y ⬝ᵥ (y-t) = _
  rw [hxs, hyt, dotProduct_smul, dotProduct_smul, dotProduct_comm x u.ofLp,
    dotProduct_comm y v.ofLp]
  change ρ*d*a + ρ*c*b = _
  rw [ha,hb]
  field_simp [hpos.ne']
  ring

end Papers.arxiv_2612_50207
