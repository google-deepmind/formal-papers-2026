/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.RidgeDataWhitenedSample
public import Papers.arxiv_2612_50207.WhitenedRidgePencil
import Mathlib.Tactic

/-! # Sample cross-products of the whitened ridge data -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {n p q : ℕ}
local notation "XMat" => Matrix (Fin n) (Fin p) ℝ
local notation "YMat" => Matrix (Fin n) (Fin q) ℝ

/-- In the joint Gram matrix the cross block uses the same divisor as each marginal. -/
theorem empiricalGram_fromCols_eq_blocks (X : XMat) (Y : YMat) :
    empiricalGram (fromCols X Y) = fromBlocks (empiricalGram X) ((n:ℝ)⁻¹ • (Xᵀ*Y))
      ((n:ℝ)⁻¹ • (Yᵀ*X)) (empiricalGram Y) := by
  simp only [empiricalGram, transpose_fromCols, fromRows_mul_fromCols, fromBlocks_smul]

/-- Cross-products of the scaled data amount to whitening the sample cross-covariance
on its left and right. This identity also applies to marginal Gram matrices. -/
theorem ridgeWhitenedSample_transpose_mul (X : XMat) (Y : YMat) (x y : ℝ) :
    (ridgeWhitenedSample X x)ᵀ * ridgeWhitenedSample Y y =
      CFC.sqrt ((empiricalGram X + x • 1)⁻¹) * ((n:ℝ)⁻¹ • (Xᵀ*Y)) *
        CFC.sqrt ((empiricalGram Y + y • 1)⁻¹) := by
  have hs (A : Matrix (Fin p) (Fin p) ℝ) : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq
  have hsq : (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ = (n:ℝ)⁻¹ := by
    rw [← _root_.mul_inv_rev, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  simp only [ridgeWhitenedSample, transpose_mul, transpose_smul, hs, Matrix.mul_assoc,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]

/-- The whitened empirical ridge pencil is the symmetric dilation of the
cross-product of the two whitened data matrices, for any positive penalties. -/
theorem whitenedRidgePencil_eq_dilation (X : XMat) (Y : YMat) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    whitenedRidgePencil (empiricalGram (fromCols X Y)) x y =
      ridgeDataDilation ((ridgeWhitenedSample X x)ᵀ * ridgeWhitenedSample Y y) := by
  rw [whitenedRidgePencil, empiricalGram_fromCols_eq_blocks]
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₂,
    ridgeWhitening_eq_fromBlocks _ _ (empiricalGram_posSemidef X) (empiricalGram_posSemidef Y) hx hy,
    ridgeCrossMatrix, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, ridgeDataDilation]
  rw [transpose_mul, transpose_transpose, ridgeWhitenedSample_transpose_mul,
    ridgeWhitenedSample_transpose_mul]

end Papers.arxiv_2612_50207
