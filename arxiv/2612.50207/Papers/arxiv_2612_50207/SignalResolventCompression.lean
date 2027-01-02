/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SchurRootCount
public import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-! # Restricting a resolvent bound to the two signal coordinates -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix
open scoped MatrixOrder

variable {d κ : Type*} [Fintype d] [DecidableEq d] [Fintype κ] [DecidableEq κ]

/-- The principal block of the inverse on the signal coordinates is the
inverse of the signal Schur complement. -/
theorem signal_inverse_block_eq_schur_inverse
    (K : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) ℝ) (hK : K.PosDef) :
    (K⁻¹).toBlocks₁₁ = (signalSchurComplement K)⁻¹ := by
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, K = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks K).symm⟩
  have hD : D.PosDef := hK.submatrix (e := Sum.inr) Sum.inr_injective
  let := hD.isUnit.invertible
  let := hK.isUnit.invertible
  let := invertibleOfFromBlocks₂₂Invertible A B C D
  have hf := congrArg Matrix.toBlocks₁₁ (invOf_fromBlocks₂₂_eq A B C D)
  change (⅟(fromBlocks A B C D)).toBlocks₁₁ = ⅟(A - B * ⅟D * C) at hf
  have hDi : @Inv.inv (Matrix κ κ ℝ) (@Matrix.inv κ ℝ _ (Classical.decEq κ) _) D = D⁻¹ := by
    rw [Subsingleton.elim (Classical.decEq κ) (inferInstance : DecidableEq κ)]
  simpa only [signalSchurComplement, invOf_eq_nonsing_inv, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, hDi] using hf

/-- An outer-product bound by a positive definite inverse also bounds the
squared length of the projection of the vector onto two signal coordinates. -/
theorem signal_projection_outer_trace_le
    (H U : Matrix d d ℝ) (e : (Fin 2 ⊕ κ) ≃ d) (hU : Uᵀ * U = 1) (hH : H.PosDef)
    {w : d → ℝ} {a : ℝ} (horder : vecMulVec w w ≤ a • H⁻¹) :
    let K := (Uᵀ * H * U).submatrix e e
    let l : Fin 2 → ℝ := fun i ↦ (Uᵀ *ᵥ w) (e (Sum.inl i))
    vecMulVec l l ≤ a • (signalSchurComplement K)⁻¹ ∧
      l 0 ^ 2 + l 1 ^ 2 ≤ a * ((signalSchurComplement K)⁻¹).trace := by
  let K := (Uᵀ * H * U).submatrix e e
  let l : Fin 2 → ℝ := fun i ↦ (Uᵀ *ᵥ w) (e (Sum.inl i))
  change vecMulVec l l ≤ a • (signalSchurComplement K)⁻¹ ∧ _
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  have hinj : Function.Injective U.mulVec := by
    intro x y h
    simpa only [mulVec_mulVec, hU, one_mulVec] using congrArg Uᵀ.mulVec h
  have hpos : (Uᵀ * H * U).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hH.conjTranspose_mul_mul_same hinj
  have hK : K.PosDef := hpos.submatrix e.injective
  have hrot : (Uᵀ * H * U)⁻¹ = Uᵀ * H⁻¹ * U := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv hU, inv_eq_left_inv hU',
      Matrix.mul_assoc]
  have hkinv : (signalSchurComplement K)⁻¹ =
      ((Uᵀ * H⁻¹ * U).submatrix e e).toBlocks₁₁ := by
    rw [← signal_inverse_block_eq_schur_inverse K hK]
    simp only [K, inv_submatrix_equiv, hrot]
  have hm : Uᵀ * vecMulVec w w * U = vecMulVec (Uᵀ *ᵥ w) (Uᵀ *ᵥ w) := by
    rw [mul_vecMulVec, vecMulVec_mul, mulVec_transpose]
  have hsmall : vecMulVec l l ≤ a • (signalSchurComplement K)⁻¹ := by
    rw [hkinv, Matrix.le_iff]
    have hc := ((Matrix.le_iff.mp horder).conjTranspose_mul_mul_same U).submatrix
      (fun i : Fin 2 ↦ e (Sum.inl i))
    have heq :
        a • ((Uᵀ * H⁻¹ * U).submatrix e e).toBlocks₁₁ - vecMulVec l l =
        (a • (Uᵀ * H⁻¹ * U) - vecMulVec (Uᵀ *ᵥ w) (Uᵀ *ᵥ w)).submatrix
          (fun i : Fin 2 ↦ e (Sum.inl i)) (fun i : Fin 2 ↦ e (Sum.inl i)) := by
      ext i j
      simp only [l, submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply,
        Matrix.toBlocks₁₁, of_apply]
    rw [heq]
    simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, hm] using hc
  refine ⟨hsmall, ?_⟩
  have ht := (Matrix.le_iff.mp hsmall).trace_nonneg
  rw [trace_sub, trace_smul, smul_eq_mul] at ht
  simpa only [Matrix.trace, diag_apply, Fin.sum_univ_two, vecMulVec_apply, sq] using
    (sub_nonneg.mp ht)

end Papers.arxiv_2612_50207
