/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.WhitenedTraceWeights
public import Papers.arxiv_2612_50207.WhitenedPencilProducts
public import Papers.arxiv_2612_50207.RidgeWhiteningBounds
import Mathlib.Tactic

/-! # Operator norms of the weights in the whitened trace formulas -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix
open scoped Matrix.Norms.L2Operator

variable {n p q : ℕ}

private theorem real_gram_opNorm (A : Matrix (Fin n) (Fin p) ℝ) :
    ‖Aᵀ * A‖ = ‖A‖^2 := by
  simpa only [conjTranspose_eq_transpose_of_trivial, sq] using l2_opNorm_conjTranspose_mul_self A

private theorem real_transpose_opNorm (A : Matrix (Fin n) (Fin p) ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose A

/-- The symmetric dilation of a rectangular matrix has operator norm at most that
of the rectangular matrix, including when either index type is empty. -/
theorem ridgeDataDilation_opNorm_le (W : Matrix (Fin p) (Fin q) ℝ) :
    ‖ridgeDataDilation W‖ ≤ ‖W‖ := by
  have h₁ : ‖W * Wᵀ‖ = ‖W‖^2 := by
    simpa only [transpose_transpose, real_transpose_opNorm] using real_gram_opNorm Wᵀ
  have h₂ := (real_gram_opNorm W).le
  have hb := blockDiag_norm_le (W * Wᵀ) (Wᵀ * W) h₁.le h₂
  have hs := l2_opNorm_conjTranspose_mul_self (ridgeDataDilation W)
  rw [(ridgeDataDilation_isHermitian W).eq] at hs
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sq, ← hs]
  simpa only [ridgeDataDilation, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    zero_add, add_zero] using hb

private theorem crossGram_opNorm_le_one (A : Matrix (Fin n) (Fin p) ℝ)
    (B : Matrix (Fin n) (Fin q) ℝ) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) : ‖Aᵀ * B‖ ≤ 1 := by
  have hc := l2_opNorm_mul Aᵀ B
  rw [real_transpose_opNorm] at hc
  simpa only [one_mul] using hc.trans (mul_le_mul hA hB (norm_nonneg _) zero_le_one)

/-- Whitened cross-Gram matrices give symmetric pencils of operator norm at most one. -/
theorem ridgeDataDilation_crossGram_opNorm_le_one (A : Matrix (Fin n) (Fin p) ℝ)
    (B : Matrix (Fin n) (Fin q) ℝ) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖ridgeDataDilation (Aᵀ * B)‖ ≤ 1 :=
  (ridgeDataDilation_opNorm_le _).trans (crossGram_opNorm_le_one A B hA hB)

/-- The XX weight is the Gram matrix of the first view on its coefficient block. -/
theorem whitenedWeightXX_opNorm_le_one (A : Matrix (Fin n) (Fin p) ℝ) (q : ℕ) (hA : ‖A‖ ≤ 1) :
    ‖whitenedWeightXX A q‖ ≤ 1 :=
  blockDiag_norm_le _ _ (crossGram_opNorm_le_one A A hA hA) (by simp)

/-- The YY weight is the Gram matrix of the second view on its coefficient block. -/
theorem whitenedWeightYY_opNorm_le_one (p : ℕ) (B : Matrix (Fin n) (Fin q) ℝ) (hB : ‖B‖ ≤ 1) :
    ‖whitenedWeightYY p B‖ ≤ 1 :=
  blockDiag_norm_le _ _ (by simp) (crossGram_opNorm_le_one B B hB hB)

/-- The factor one half accounts for the two transpose cross blocks. -/
theorem whitenedWeightXY_opNorm_le_half (A : Matrix (Fin n) (Fin p) ℝ)
    (B : Matrix (Fin n) (Fin q) ℝ) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖whitenedWeightXY A B‖ ≤ 1/2 := by
  rw [whitenedWeightXY, norm_smul, Real.norm_of_nonneg (by norm_num)]
  exact mul_le_of_le_one_right (by norm_num) (ridgeDataDilation_crossGram_opNorm_le_one A B hA hB)

/-- Operator bounds for the empirical whitened pencil and its three distinct
trace weights, for every pair of data matrices and positive penalties. -/
theorem whitenedSamplePencilWeights_opNorm_le (X : Matrix (Fin n) (Fin p) ℝ)
    (Y : Matrix (Fin n) (Fin q) ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let A := ridgeWhitenedSample X x
    let B := ridgeWhitenedSample Y y
    ‖whitenedRidgePencil (empiricalGram (fromCols X Y)) x y‖ ≤ 1 ∧
      ‖whitenedWeightXX A q‖ ≤ 1 ∧ ‖whitenedWeightYY p B‖ ≤ 1 ∧
      ‖whitenedWeightXY A B‖ ≤ 1/2 := by
  intro A B
  have hA := ridgeWhitenedSample_opNorm_le_one X hx
  have hB := ridgeWhitenedSample_opNorm_le_one Y hy
  rw [whitenedRidgePencil_eq_dilation X Y hx hy]
  exact ⟨ridgeDataDilation_crossGram_opNorm_le_one A B hA hB,
    whitenedWeightXX_opNorm_le_one A q hA, whitenedWeightYY_opNorm_le_one p B hB,
    whitenedWeightXY_opNorm_le_half A B hA hB⟩

end Papers.arxiv_2612_50207
