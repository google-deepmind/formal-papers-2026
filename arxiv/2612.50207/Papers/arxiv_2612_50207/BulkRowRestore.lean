/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BulkGaussianRowTrace
public import Papers.arxiv_2612_50207.SphericalDysonSchur
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases

/-! # Restoring one row in the two score coordinates -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix WithLp
open scoped MatrixOrder

variable {p q r : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "M" => Matrix I I ℝ
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The four normalized quadratic forms obtained by applying the two parts
of a paired row to a matrix on the coefficient coordinates. -/
noncomputable def bulkScoreCompression (n : ℕ) (v : I → ℝ) (R : M) : Two :=
  let S := scoreMap (v ∘ Sum.inl) (v ∘ Sum.inr)
  (n : ℝ)⁻¹ • (S * R * Sᵀ)

/-- With a retained inverse, the entries are the Gaussian row forms. -/
theorem bulkScoreCompression_apply (n : ℕ) (v : I → ℝ) (D : Matrix (Fin r) I ℝ)
    (x y t : ℝ) (a b : Fin 2) :
    bulkScoreCompression n v (bulkShiftedPencil n D x y t)⁻¹ a b =
      bulkRowForm n D x y t a b (toLp 2 v) := by
  rw [bulkRowForm_eq_scoreMap, div_eq_inv_mul]
  rfl

/-- The coefficient in the row update is the coefficient in the bulk Dyson equations. -/
theorem deletionScoreMatrix_eq_dysonCoefficient (t : ℝ) :
    deletionScoreMatrix t = dysonCoefficient t := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [deletionScoreMatrix, scoreExchange, dysonCoefficient]

private theorem inverse_update_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (G H : Matrix ι ι ℝ) (U : Matrix ι κ ℝ) (V : Matrix κ ι ℝ)
    (hG : IsUnit G.det) (hH : IsUnit H.det) (h : H = G + U*V) :
    let T := 1 + V*G⁻¹*U
    IsUnit T ∧ H⁻¹*U = G⁻¹*U*T⁻¹ := by
  intro T
  have hdet : H.det = G.det * T.det := by rw [h]; exact det_add_mul U V hG
  have hT : IsUnit T.det := isUnit_iff_ne_zero.mpr fun hzero ↦
    hH.ne_zero (by rw [hdet, hzero, mul_zero])
  have hright : H * (G⁻¹*U) = U * T := by
    rw [h, Matrix.add_mul, ← Matrix.mul_assoc G, Matrix.mul_nonsing_inv G hG, Matrix.one_mul]
    simp only [T, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
  have hc : G⁻¹*U = H⁻¹*U*T := by
    have he := congrArg (H⁻¹ * ·) hright
    simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul H hH, Matrix.one_mul] using he
  refine ⟨T.isUnit_iff_isUnit_det.mpr hT, ?_⟩
  rw [hc, Matrix.mul_nonsing_inv_cancel_right T _ hT]

/-- The full score compression follows by solving a two-dimensional system
in the deleted compression. The denominator is invertible even at t=1. -/
theorem bulkScoreCompression_restore_row (n : ℕ) (Z : Matrix (Fin (r+1)) I ℝ)
    (i : Fin (r+1)) {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 1 ≤ t) :
    let D := Z.submatrix i.succAbove id
    let Mᵢ := bulkScoreCompression n (Z i) (bulkShiftedPencil n D x y t)⁻¹
    let Cᵢ := bulkScoreCompression n (Z i) (bulkShiftedPencil n Z x y t)⁻¹
    IsUnit (1 + deletionScoreMatrix t * Mᵢ) ∧
      Cᵢ = Mᵢ * (1 + deletionScoreMatrix t * Mᵢ)⁻¹ := by
  intro D Mᵢ Cᵢ
  let G := bulkShiftedPencil n D x y t
  let H := bulkShiftedPencil n Z x y t
  let S := scoreMap (Z i ∘ Sum.inl) (Z i ∘ Sum.inr)
  let V := ((n : ℝ)⁻¹ • deletionScoreMatrix t) * S
  have floor_pos : 0 < t * min x y := mul_pos (zero_lt_one.trans_le ht) (lt_min hx hy)
  have pos {k : ℕ} (W : Matrix (Fin k) I ℝ) : (bulkShiftedPencil n W x y t).PosDef :=
    (posDef_and_inverse_norm_of_lower_bound _ floor_pos
      (bulkShiftedPencil_lower_bound n W (min_le_left x y) (min_le_right x y) ht)).1
  have hrestore : H = G + Sᵀ*V := by
    simpa only [H, G, D, S, V, transpose_transpose, Matrix.mul_assoc] using
      bulkShiftedPencil_restore_row n Z i x y t
  have hd : V*G⁻¹*Sᵀ = deletionScoreMatrix t * Mᵢ := by
    simp only [V, Mᵢ, bulkScoreCompression, S, G, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  obtain ⟨hu, he⟩ := inverse_update_mul G H Sᵀ V
    (G.isUnit_iff_isUnit_det.mp (pos D).isUnit) (H.isUnit_iff_isUnit_det.mp (pos Z).isUnit) hrestore
  rw [hd] at hu he
  refine ⟨hu, ?_⟩
  change (n : ℝ)⁻¹ • (S * H⁻¹ * Sᵀ) = ((n : ℝ)⁻¹ • (S*G⁻¹*Sᵀ)) * _
  rw [Matrix.mul_assoc S H⁻¹, he, Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

end Papers.arxiv_2612_50207.SphericalDesign
