/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.RidgeHatContraction
import Mathlib.Tactic

/-! # The ridge hat matrix and the observation Gram matrix -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix

/-- The observation Gram matrix is positive semidefinite for every rectangular design. -/
theorem rowGram_posSemidef {r q : ℕ} (n : ℕ) (Y : Matrix (Fin r) (Fin q) ℝ) :
    ((n : ℝ)⁻¹ • (Y * Yᵀ)).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_self_mul_conjTranspose Y).smul (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Multiplication by the shifted row Gram matrix cancels the ridge inverse. The number
of rows can differ from the divisor, as it does for centered contrasts. -/
theorem ridgeHatMatrix_mul_add_rowGram {r q n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 0 < y)
    (Y : Matrix (Fin r) (Fin q) ℝ) :
    let S := (n : ℝ)⁻¹ • (Y * Yᵀ)
    ridgeHatMatrix n Y y * (S + y • 1) = S := by
  intro S
  let c := (n : ℝ) * y
  let D := Yᵀ * Y + c • (1 : Matrix (Fin q) (Fin q) ℝ)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd : D.PosDef := PosDef.posSemidef_add
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self Y)
    (PosDef.one.smul (mul_pos hn' hy))
  have hshift : S + y • 1 = (n : ℝ)⁻¹ • (Y * Yᵀ + c • 1) := by
    simp only [S, smul_add, smul_smul, c, inv_mul_cancel_left₀ hn'.ne']
  have hpush : Yᵀ * (Y * Yᵀ + c • 1) = D * Yᵀ := by
    simp only [D, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  change (Y * D⁻¹ * Yᵀ) * (S + y • 1) = _
  rw [hshift, Matrix.mul_smul, Matrix.mul_assoc (Y * D⁻¹), hpush,
    ← Matrix.mul_assoc (Y * D⁻¹), Matrix.mul_assoc Y D⁻¹, nonsing_inv_mul D
      (D.isUnit_iff_isUnit_det.mp hd.isUnit), Matrix.mul_one]

end Papers.arxiv_2612_50207
