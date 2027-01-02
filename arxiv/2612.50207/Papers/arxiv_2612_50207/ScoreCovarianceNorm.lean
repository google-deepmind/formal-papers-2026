/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.RidgeNormalization
public import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Operator norm of the population score covariance

The rows of the score map act on different views. Their orthogonality gives the
exact norm needed to bound the two-score covariance uniformly over ridge penalties.
-/

@[expose] public section

namespace Papers.arxiv_2612_50207

open Matrix WithLp
open scoped Matrix.Norms.L2Operator

variable {p q : ℕ}

/-- The map taking a joint observation to its two fitted scores. -/
def scoreMap (a : Fin p → ℝ) (b : Fin q → ℝ) :
    Matrix (Fin 2) (Fin p ⊕ Fin q) ℝ :=
  ![Sum.elim a 0, Sum.elim 0 b]

/-- The covariance of the two scores is the joint covariance multiplied on the left
by the score map and on the right by its transpose (eq:population-matrix). -/
theorem scoreCovariance_eq_congruence
    (xx : Matrix (Fin p) (Fin p) ℝ) (xy : Matrix (Fin p) (Fin q) ℝ)
    (yy : Matrix (Fin q) (Fin q) ℝ) (a : Fin p → ℝ) (b : Fin q → ℝ) :
    scoreCovariance xx xy yy a b =
      scoreMap a b * fromBlocks xx xy xyᵀ yy * (scoreMap a b)ᵀ := by
  rw [Matrix.mul_assoc]
  ext i j
  change _ = scoreMap a b i ⬝ᵥ (fromBlocks xx xy xyᵀ yy *ᵥ scoreMap a b j)
  fin_cases i <;> fin_cases j <;>
    simp [scoreMap, scoreCovariance, fromBlocks_mulVec, dotProduct_transpose_mulVec]

private theorem scoreMap_gram (a : Fin p → ℝ) (b : Fin q → ℝ) :
    scoreMap a b * (scoreMap a b)ᵀ = diagonal ![‖toLp 2 a‖ ^ 2, ‖toLp 2 b‖ ^ 2] := by
  ext i j
  change scoreMap a b i ⬝ᵥ scoreMap a b j = _
  fin_cases i <;> fin_cases j <;> simp [scoreMap, diagonal] <;>
    rw [EuclideanSpace.real_norm_sq_eq] <;> simp only [dotProduct, sq]

private theorem norm_pair_of_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖(![x, y] : Fin 2 → ℝ)‖ = max x y := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (hx.trans (le_max_left x y))).2
    intro i
    fin_cases i <;> simp [Real.norm_eq_abs, abs_of_nonneg hx, abs_of_nonneg hy]
  · apply max_le
    · simpa [Real.norm_eq_abs, abs_of_nonneg hx] using norm_le_pi_norm (![x, y]) (0 : Fin 2)
    · simpa [Real.norm_eq_abs, abs_of_nonneg hy] using norm_le_pi_norm (![x, y]) (1 : Fin 2)

/-- The squared operator norm of the score map is the larger squared row length. -/
theorem scoreMap_opNorm_sq (a : Fin p → ℝ) (b : Fin q → ℝ) :
    ‖scoreMap a b‖ ^ 2 = max (‖toLp 2 a‖ ^ 2) (‖toLp 2 b‖ ^ 2) := by
  have hgram : ‖scoreMap a b * (scoreMap a b)ᵀ‖ = ‖scoreMap a b‖ ^ 2 := by
    have h := l2_opNorm_conjTranspose_mul_self (scoreMap a b)ᴴ
    rw [conjTranspose_conjTranspose, l2_opNorm_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at h
    simpa only [sq] using h
  rw [← hgram, scoreMap_gram, l2_opNorm_diagonal]
  exact norm_pair_of_nonneg _ _ (sq_nonneg _) (sq_nonneg _)

/-- The bound for arbitrary directions before imposing ridge normalization. -/
theorem scoreCovariance_opNorm_le
    (xx : Matrix (Fin p) (Fin p) ℝ) (xy : Matrix (Fin p) (Fin q) ℝ)
    (yy : Matrix (Fin q) (Fin q) ℝ) (a : Fin p → ℝ) (b : Fin q → ℝ) :
    ‖scoreCovariance xx xy yy a b‖ ≤
      ‖fromBlocks xx xy xyᵀ yy‖ * max (‖toLp 2 a‖ ^ 2) (‖toLp 2 b‖ ^ 2) := by
  let T := scoreMap a b
  let P := fromBlocks xx xy xyᵀ yy
  have ht : ‖Tᵀ‖ = ‖T‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose T
  rw [scoreCovariance_eq_congruence, ← scoreMap_opNorm_sq]
  calc
    ‖T * P * Tᵀ‖ ≤ ‖T * P‖ * ‖Tᵀ‖ := l2_opNorm_mul _ _
    _ ≤ (‖T‖ * ‖P‖) * ‖Tᵀ‖ := mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
    _ = ‖P‖ * ‖T‖ ^ 2 := by rw [ht]; ring

/-- The pointwise bound used for each candidate in the covariance consistency theorem. -/
theorem ridge_scoreCovariance_opNorm_bound
    (Sxx xx : Matrix (Fin p) (Fin p) ℝ) (Syy yy : Matrix (Fin q) (Fin q) ℝ)
    (xy : Matrix (Fin p) (Fin q) ℝ) (a : Fin p → ℝ) (b : Fin q → ℝ)
    {penaltyX penaltyY ℓ : ℝ} (hℓ : 0 < ℓ) (hSx : Sxx.PosSemidef) (hSy : Syy.PosSemidef)
    (hx : ℓ ≤ penaltyX) (hy : ℓ ≤ penaltyY)
    (hax : a ⬝ᵥ ((Sxx + penaltyX • 1) *ᵥ a) = 1 / 2)
    (hby : b ⬝ᵥ ((Syy + penaltyY • 1) *ᵥ b) = 1 / 2) :
    ‖scoreCovariance xx xy yy a b‖ ≤ ‖fromBlocks xx xy xyᵀ yy‖ / (2 * ℓ) := by
  have ha := (ridge_direction_normSq_bounds Sxx a hSx le_rfl hℓ ⟨hx, le_rfl⟩ hax).2
  have hb := (ridge_direction_normSq_bounds Syy b hSy le_rfl hℓ ⟨hy, le_rfl⟩ hby).2
  exact (scoreCovariance_opNorm_le xx xy yy a b).trans
    ((mul_le_mul_of_nonneg_left (max_le ha hb) (norm_nonneg _)).trans_eq (by ring))

/-- Uniform bound on the population score covariance under the two ridge normalizations.
Only a common positive lower bound on the penalties is required. -/
theorem ridge_scoreCovariance_uniform_opNorm_bound {I : Type*} [Nonempty I]
    (Sxx xx : Matrix (Fin p) (Fin p) ℝ) (Syy yy : Matrix (Fin q) (Fin q) ℝ)
    (xy : Matrix (Fin p) (Fin q) ℝ) (a : I → Fin p → ℝ) (b : I → Fin q → ℝ)
    (penaltyX penaltyY : I → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hSx : Sxx.PosSemidef) (hSy : Syy.PosSemidef)
    (hx : ∀ k, ℓ ≤ penaltyX k) (hy : ∀ k, ℓ ≤ penaltyY k)
    (hax : ∀ k, a k ⬝ᵥ ((Sxx + penaltyX k • 1) *ᵥ a k) = 1 / 2)
    (hby : ∀ k, b k ⬝ᵥ ((Syy + penaltyY k • 1) *ᵥ b k) = 1 / 2) :
    (⨆ k, ‖scoreCovariance xx xy yy (a k) (b k)‖) ≤ ‖fromBlocks xx xy xyᵀ yy‖ / (2 * ℓ) := by
  exact ciSup_le fun k ↦ ridge_scoreCovariance_opNorm_bound Sxx xx Syy yy xy (a k) (b k)
    hℓ hSx hSy (hx k) (hy k) (hax k) (hby k)

end Papers.arxiv_2612_50207
