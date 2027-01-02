/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BulkRowRestore
public import Papers.arxiv_2612_50207.BulkScoreTraces
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Exact sample equations for the two marginal bulk traces -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix

variable {p q r : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- Contribution of a paired row to the two block trace equations, expressed
in terms of the score compression M computed after deleting the row. -/
noncomputable def bulkDysonRowTerm (t : ℝ) (M : Two) : Two :=
  let E := dysonCoefficient t
  E * (M * (1 + E*M)⁻¹)

/-- The exact finite-sample equations, with the original divisor n in the
two block traces and every row contribution. Each Mᵢ uses the inverse
computed after row i is deleted. -/
theorem bulkResolventTraces_deleted_row_equations (n : ℕ)
    (Z : Matrix (Fin (r+1)) I ℝ) {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 1 ≤ t) :
    let u := bulkResolventTraces n Z x y t
    let Mᵢ := fun i ↦ bulkScoreCompression n (Z i)
      (bulkShiftedPencil n (Z.submatrix i.succAbove id) x y t)⁻¹
    (p : ℝ)/n = t*x*u.1 + (∑ i, bulkDysonRowTerm t (Mᵢ i) 0 0)/n ∧
    (q : ℝ)/n = t*y*u.2 + (∑ i, bulkDysonRowTerm t (Mᵢ i) 1 1)/n := by
  intro u Mᵢ
  let R := (bulkShiftedPencil n Z x y t)⁻¹
  let C := fun i ↦ bulkScoreCompression n (Z i) R
  have he (i) : deletionScoreMatrix t * C i = bulkDysonRowTerm t (Mᵢ i) := by
    have h := (bulkScoreCompression_restore_row n Z i hx hy ht).2
    change C i = Mᵢ i * (1 + deletionScoreMatrix t * Mᵢ i)⁻¹ at h
    change deletionScoreMatrix t * C i = dysonCoefficient t *
      (Mᵢ i * (1 + dysonCoefficient t * Mᵢ i)⁻¹)
    rw [h, deletionScoreMatrix_eq_dysonCoefficient]
  have h := bulkResolventTraces_full_row_equations n Z hx hy ht
  change (p : ℝ)/n = t*x*u.1 + (∑ i, (deletionScoreMatrix t * C i) 0 0)/n ∧
    (q : ℝ)/n = t*y*u.2 + (∑ i, (deletionScoreMatrix t * C i) 1 1)/n at h
  simpa only [he] using h

/-- At a diagonal matrix U of nonnegative traces the exact row term is F U,
where F is the trace matrix in the manuscript's Dyson equations.
The identity also holds at t=1. -/
theorem bulkDysonRowTerm_diagonal {t u v : ℝ} (ht : 1 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let U := diagonal ![u,v]
    bulkDysonRowTerm t U = dysonTraceMatrix t u v * U := by
  intro U
  let E := dysonCoefficient t
  let A := 1 + U*E
  let B := 1 + E*U
  have hD : 0 < dysonDenom t u v := by
    have ht' : 0 ≤ t := zero_le_one.trans ht
    have hsq : 0 ≤ t^2-1 := by nlinarith only [ht, sq_nonneg (t-1)]
    unfold dysonDenom
    positivity
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr ((det_dysonDenominator t u v) ▸ hD.ne')
  have hB : IsUnit B.det := by
    change IsUnit (1 + E*U).det
    rw [det_one_add_mul_comm E U]
    exact hA
  have he : A*U = U*B := by simp only [A, B, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hmove : U*B⁻¹ = A⁻¹*U := calc
    U*B⁻¹ = A⁻¹*(A*U)*B⁻¹ := by rw [← Matrix.mul_assoc A⁻¹, nonsing_inv_mul A hA, Matrix.one_mul]
    _ = A⁻¹*U := by rw [he, Matrix.mul_assoc A⁻¹, Matrix.mul_nonsing_inv_cancel_right B U hB]
  change E*(U*B⁻¹) = (E*A⁻¹)*U
  rw [hmove, Matrix.mul_assoc]

/-- In particular, the diagonal replacement can use the actual full traces,
even when one view is empty or the supplied array consists of contrasts. -/
theorem bulkDysonRowTerm_at_traces (n : ℕ) (Z : Matrix (Fin r) I ℝ)
    {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 1 ≤ t) :
    let u := bulkResolventTraces n Z x y t
    let U := diagonal ![u.1,u.2]
    bulkDysonRowTerm t U = dysonTraceMatrix t u.1 u.2 * U := by
  intro u U
  have h := (posDef_and_inverse_norm_of_lower_bound _
    (mul_pos (zero_lt_one.trans_le ht) (lt_min hx hy))
    (bulkShiftedPencil_lower_bound n Z (min_le_left x y) (min_le_right x y) ht)).1
  exact bulkDysonRowTerm_diagonal ht
    (div_nonneg ((h.inv.posSemidef.submatrix Sum.inl).trace_nonneg) (Nat.cast_nonneg n))
    (div_nonneg ((h.inv.posSemidef.submatrix Sum.inr).trace_nonneg) (Nat.cast_nonneg n))

end Papers.arxiv_2612_50207.SphericalDesign
