/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.RidgeMatrixBounds
public import Papers.arxiv_2612_50207.ScoreCovarianceNorm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Total squared row score in Appendix B.1

The two columns of Uᵢ contain the two residual observations in disjoint blocks, each
divided by √n. Summing the squared Euclidean norms of Uᵢᵀw gives the empirical
quadratic forms from both views. The ridge quadratic form adds the two penalties.
-/

@[expose] public section

namespace Papers.arxiv_2612_50207

open Matrix WithLp

variable {n p q : ℕ}
variable (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin n) (Fin q) ℝ)

/-- The two-column matrix Uᵢ from the deletion formula with divisor n. -/
noncomputable def rowDeletionMatrix (i : Fin n) : Matrix (Fin p ⊕ Fin q) (Fin 2) ℝ :=
  ((Real.sqrt n)⁻¹ • scoreMap (X i) (Y i))ᵀ

/-- The score hᵢ = Uᵢᵀw, with the Euclidean norm on its two coordinates. -/
noncomputable def rowScore (w : Fin p ⊕ Fin q → ℝ) (i : Fin n) :
    EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ((rowDeletionMatrix X Y i)ᵀ *ᵥ w)

/-- The two coordinates of hᵢ are the fitted row scores divided by √n. -/
theorem rowScore_eq (w : Fin p ⊕ Fin q → ℝ) (i : Fin n) :
    rowScore X Y w i = toLp 2 ![(Real.sqrt n)⁻¹ * (X *ᵥ (w ∘ Sum.inl)) i,
      (Real.sqrt n)⁻¹ * (Y *ᵥ (w ∘ Sum.inr)) i] := by
  unfold rowScore rowDeletionMatrix
  rw [transpose_transpose, smul_mulVec]
  congr 1
  ext j
  fin_cases j <;> simp [scoreMap, mulVec, dotProduct_block]

private theorem sum_scaled_scores_sq (a : Fin p → ℝ) :
    ∑ i, ((Real.sqrt n)⁻¹ * (X *ᵥ a) i) ^ 2 = a ⬝ᵥ (empiricalGram X *ᵥ a) := by
  rw [empiricalGram, smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec,
    dotProduct_transpose_mulVec]
  simp only [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← Finset.mul_sum]
  simp only [dotProduct, sq]

/-- The total squared score equals the sum of the empirical quadratic forms of the two views. -/
theorem sum_rowScore_normSq (w : Fin p ⊕ Fin q → ℝ) :
    ∑ i, ‖rowScore X Y w i‖ ^ 2 =
      (w ∘ Sum.inl) ⬝ᵥ (empiricalGram X *ᵥ (w ∘ Sum.inl)) +
      (w ∘ Sum.inr) ⬝ᵥ (empiricalGram Y *ᵥ (w ∘ Sum.inr)) := by
  simp_rw [rowScore_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rw [Finset.sum_add_distrib]
  simpa using
    congrArg₂ (· + ·) (sum_scaled_scores_sq X (w ∘ Sum.inl)) (sum_scaled_scores_sq Y (w ∘ Sum.inr))

/-- The ridge quadratic form is the sum of the squared row scores and the two penalties. -/
theorem ridge_quadratic_eq_sum_rowScore_normSq (w : Fin p ⊕ Fin q → ℝ) (x y : ℝ) :
    w ⬝ᵥ (ridgeMatrix (empiricalGram X) (empiricalGram Y) x y *ᵥ w) =
      (∑ i, ‖rowScore X Y w i‖ ^ 2) +
        x * ‖toLp 2 (w ∘ Sum.inl)‖ ^ 2 + y * ‖toLp 2 (w ∘ Sum.inr)‖ ^ 2 := by
  rw [sum_rowScore_normSq, ridgeMatrix, fromBlocks_mulVec, dotProduct_block]
  simp [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dot_self_eq_normSq]
  ring

/-- Every direction normalized in the ridge metric has total squared row score at most one. -/
theorem sum_rowScore_normSq_le_one (w : Fin p ⊕ Fin q → ℝ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hw : w ⬝ᵥ (ridgeMatrix (empiricalGram X) (empiricalGram Y) x y *ᵥ w) = 1) :
    ∑ i, ‖rowScore X Y w i‖ ^ 2 ≤ 1 := by
  rw [ridge_quadratic_eq_sum_rowScore_normSq] at hw
  linarith only [hw, mul_nonneg hx (sq_nonneg ‖toLp 2 (w ∘ Sum.inl)‖),
    mul_nonneg hy (sq_nonneg ‖toLp 2 (w ∘ Sum.inr)‖)]

end Papers.arxiv_2612_50207
