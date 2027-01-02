/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SchurWeightedFinite
public import Papers.arxiv_2612_50207.NormalizedTraceBounds
import Mathlib.Tactic

/-! # The coefficient-space inverse in the finite Schur trace identity -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Matrix

variable {p q r : ℕ}
local notation "I" => Fin p ⊕ Fin q

private theorem weighted_mode_trace (S : Matrix I I ℝ) (hS : S.IsHermitian) (w : I → ℝ)
    (i j : Fin 2) :
    (viewProjection i * vecMulVec w w * viewProjection j * S).trace = edgeModeWeight S w i j := by
  have h := projected_trace_entry 1 (vecMulVec w w) S i j
  simp only [Nat.cast_one, inv_one, one_mul] at h
  rw [← h]
  let a := w ∘ Sum.inl
  let b := w ∘ Sum.inr
  have hxy : S.toBlocks₂₁ = S.toBlocks₁₂ᵀ := by
    ext l k
    exact (hS.apply (.inr l) (.inl k)).symm
  have tr {a b : Type} [Fintype a] [Fintype b] (A : Matrix b a ℝ) (u : a → ℝ) (v : b → ℝ) :
      (vecMulVec u v * A).trace = v ⬝ᵥ (A *ᵥ u) := by
    rw [vecMulVec_mul, trace_vecMulVec, dotProduct_mulVec, dotProduct_comm]
  rw [edgeModeWeight_eq_blocks hS]
  simp only [normalizedTraceMatrix, Nat.cast_one, inv_one, one_smul]
  fin_cases i <;> fin_cases j
  · exact tr S.toBlocks₁₁ a a
  · change (vecMulVec a b * S.toBlocks₂₁).trace = a ⬝ᵥ (S.toBlocks₁₂ *ᵥ b)
    rw [tr, hxy, dotProduct_transpose_mulVec]
  · change (vecMulVec b a * S.toBlocks₁₂).trace = b ⬝ᵥ (S.toBlocks₂₁ *ᵥ a)
    rw [tr, hxy, dotProduct_transpose_mulVec]
  · exact tr S.toBlocks₂₂ b b

/-- Off the finite spectrum, the spectral test at (d−t)⁻¹ is precisely the four
normalized covariance-weighted traces of (C−tB)⁻¹. -/
theorem bulk_weighted_resolvent_eq_trace_test (n : ℕ) (W : Matrix (Fin r) I ℝ)
    {x y t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : ∀ k, t ≠ selectedRidgeRoot x y k (bulkGram n W)) :
    normalizedTraceMatrix n (-(bulkShiftedPencil n W x y t)⁻¹) (bulkGram n W) =
      ridgeMatrixTraceTest n (bulkGram n W) x y (fun d ↦ (d-t)⁻¹) := by
  let S := bulkGram n W
  have hS : S.PosSemidef := by
    simpa only [S, bulkGram, conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_conjTranspose_mul_self W).smul (inv_nonneg.mpr (Nat.cast_nonneg n) : 0 ≤ (n:ℝ)⁻¹)
  let d := fun j ↦ selectedRidgeRoot x y j S
  let v := fun j ↦ selectedRidgeDirection x y j S
  have hsum : -(bulkShiftedPencil n W x y t)⁻¹ =
      ∑ j, (d j-t)⁻¹ • vecMulVec (v j) (v j) := by
    rw [bulkShiftedPencil_inverse_spectral_sum n W hx hy ht, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change -((t-d j)⁻¹ • vecMulVec (v j) (v j)) = _
    rw [show t-d j = -(d j-t) by ring, inv_neg, neg_smul, neg_neg]
  ext i j
  change normalizedTraceMatrix n _ S i j = _
  rw [projected_trace_entry, hsum]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, trace_sum,
    trace_smul, smul_eq_mul, weighted_mode_trace S hS.isHermitian, ridgeMatrixTraceTest,
    Matrix.smul_apply, Matrix.sum_apply, d, v, S]

/-- The observation-space normalized traces expressed directly using the signed
inverse of the coefficient-space pencil and the empirical covariance. -/
theorem effectiveBlock_trace_eq_normalizedTraceMatrix (n : ℕ) (W : Matrix (Fin r) I ℝ)
    {x y t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : ∀ k, t ≠ selectedRidgeRoot x y k (bulkGram n W)) :
    let E := dysonCoefficient t
    let G := normalizedTraceMatrix n (-(bulkShiftedPencil n W x y t)⁻¹) (bulkGram n W)
    (fun i j ↦ (effectiveBlock n x y t i j W).trace/n) = ((r:ℝ)/n) • E + E*G*E := by
  dsimp only
  rw [bulk_weighted_resolvent_eq_trace_test n W hx hy ht]
  exact effectiveBlock_trace_eq_weighted_resolvent n W hx hy ht

/-- With n data rows and covariance divisor n, the constant term is exactly E. -/
theorem effectiveBlock_trace_eq_normalizedTraceMatrix_same_rows {n : ℕ} (hn : 0 < n)
    (W : Matrix (Fin n) I ℝ) {x y t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : ∀ k, t ≠ selectedRidgeRoot x y k (bulkGram n W)) :
    let E := dysonCoefficient t
    let G := normalizedTraceMatrix n (-(bulkShiftedPencil n W x y t)⁻¹) (bulkGram n W)
    (fun i j ↦ (effectiveBlock n x y t i j W).trace/n) = E + E*G*E := by
  simpa only [div_self (Nat.cast_ne_zero.mpr hn.ne' : (n:ℝ) ≠ 0), one_smul] using
    effectiveBlock_trace_eq_normalizedTraceMatrix n W hx hy ht

end Papers.arxiv_2612_50207.SphericalDesign
