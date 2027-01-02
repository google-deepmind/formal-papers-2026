/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BulkTraceEquations
import Mathlib.Tactic

/-! # The four effective block traces as sums of paired row contributions -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix
variable {p q r : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "Obs" => Fin r ⊕ Fin r
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

private def rowAt (i : Fin r) (a : Fin 2) : Obs := ![Sum.inl i, Sum.inr i] a

private def pick (i : Fin r) : Matrix (Fin 2) Obs ℝ :=
  (1 : Matrix Obs Obs ℝ).submatrix (rowAt i) id

private theorem pick_mul {κ : Type*} (i : Fin r) (A : Matrix Obs κ ℝ) (a : Fin 2) (j : κ) :
    (pick i * A) a j = A (rowAt i a) j := by
  change ((1 : Matrix Obs Obs ℝ) * A) (rowAt i a) j = _
  rw [Matrix.one_mul]

private theorem pick_gram (i : Fin r) : pick i * (pick i)ᵀ = 1 := by
  ext a b
  rw [pick_mul]
  fin_cases a <;> fin_cases b <;> simp [pick, rowAt, Matrix.one_apply]

private theorem pick_observation (i : Fin r) (t : ℝ) :
    pick i * observationForm r t = dysonCoefficient t * pick i := by
  ext a j
  rw [pick_mul]
  fin_cases a <;> cases j <;>
    simp [observationForm, dysonCoefficient, pick, rowAt, fromBlocks, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.one_apply, smul_eq_mul] <;> split_ifs <;> simp

private theorem pick_viewDesign (n : ℕ) (Z : Matrix (Fin r) I ℝ) (i : Fin r) :
    pick i * viewDesign n Z =
      (Real.sqrt n)⁻¹ • scoreMap (Z i ∘ Sum.inl) (Z i ∘ Sum.inr) := by
  ext a j
  rw [pick_mul]
  fin_cases a <;> cases j <;> rfl

private theorem select_signal_row (i : Fin r) (a : Fin 2) (j : Obs) :
    sphericalSignalMap (Fin r) 0 a i j = pick i a j := by
  fin_cases a <;> cases j <;> simp [sphericalSignalMap, rowAt, pick, fromCols, Matrix.one_apply]

private theorem effectiveBlock_diag (n : ℕ) (Z : Matrix (Fin r) I ℝ) (x y t : ℝ)
    (i : Fin r) (a b : Fin 2) :
    let C := bulkScoreCompression n (Z i) (bulkShiftedPencil n Z x y t)⁻¹
    let E := dysonCoefficient t
    effectiveBlock n x y t a b Z i i = (E - E*C*E) a b := by
  let O := observationForm r t
  let V := viewDesign n Z
  let E := dysonCoefficient t
  let R := (bulkShiftedPencil n Z x y t)⁻¹
  let P := pick i
  let S := scoreMap (Z i ∘ Sum.inl) (Z i ∘ Sum.inr)
  let c := (Real.sqrt n)⁻¹
  have hO : Oᵀ = O := by simp [O, observationForm, fromBlocks_transpose]
  have hE : Eᵀ = E := by ext a b; fin_cases a <;> fin_cases b <;> rfl
  have hL : P*O*V = E*(c • S) := by
    rw [pick_observation, Matrix.mul_assoc, pick_viewDesign]
  have hR : Vᵀ*O*Pᵀ = (P*O*V)ᵀ := by simp only [transpose_mul, hO, Matrix.mul_assoc]
  have hcenter : P*O*Pᵀ = E := by
    rw [pick_observation, Matrix.mul_assoc, pick_gram, Matrix.mul_one]
  have hc : c*c = (n : ℝ)⁻¹ := by
    dsimp [c]
    rw [← sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hmat : P*(O-O*V*R*Vᵀ*O)*Pᵀ = E-E*(bulkScoreCompression n (Z i) R)*E := by
    calc
      _ = P*O*Pᵀ - (P*O*V)*R*(Vᵀ*O*Pᵀ) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = E - (E*(c • S))*R*(E*(c • S))ᵀ := by rw [hcenter, hR, hL]
      _ = _ := by
        simp only [bulkScoreCompression, transpose_mul, transpose_smul, hE, Matrix.mul_smul,
          Matrix.smul_mul, smul_smul, hc, Matrix.mul_assoc, S]
  let K := O-O*V*R*Vᵀ*O
  have hker : effectiveBlock n x y t a b Z i i = (P*K*Pᵀ) a b := by
    unfold effectiveBlock
    rw [← pencil_design n Z x y t]
    change (sphericalSignalMap (Fin r) 0 a * K * (sphericalSignalMap (Fin r) 0 b)ᵀ) i i = _
    simp only [Matrix.mul_apply, Matrix.transpose_apply, select_signal_row, P]
  exact hker.trans (congrArg (fun A : Two ↦ A a b) hmat)

/-- Each normalized effective-block trace is the sum of the row contributions
from the deleted bulk inverses, divided by the original Gram divisor. -/
theorem effectiveBlock_trace_deleted_rows (n : ℕ) (Z : Matrix (Fin (r+1)) I ℝ)
    {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 1 ≤ t) (a b : Fin 2) :
    let E := dysonCoefficient t
    let M := fun i ↦ bulkScoreCompression n (Z i)
      (bulkShiftedPencil n (Z.submatrix i.succAbove id) x y t)⁻¹
    (effectiveBlock n x y t a b Z).trace/n =
      (∑ i, (E - bulkDysonRowTerm t (M i)*E) a b)/n := by
  intro E M
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have h := (bulkScoreCompression_restore_row n Z i hx hy ht).2
  rw [deletionScoreMatrix_eq_dysonCoefficient] at h
  exact (effectiveBlock_diag n Z x y t i a b).trans (by rw [h]; rfl)

private theorem dyson_at_diagonal {t u v : ℝ} (ht : 1 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let E := dysonCoefficient t
    let U := diagonal ![u,v]
    E - bulkDysonRowTerm t U * E = dysonTraceMatrix t u v := by
  intro E U
  let F := dysonTraceMatrix t u v
  let A := (1 : Two) + U*E
  have hD : 0 < dysonDenom t u v := by
    have ht' : 0 ≤ t := zero_le_one.trans ht
    have hs : 0 ≤ t^2-1 := by nlinarith only [ht, sq_nonneg (t-1)]
    unfold dysonDenom
    positivity
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr ((det_dysonDenominator t u v) ▸ hD.ne')
  have hFA : F*A = E := by
    exact Matrix.nonsing_inv_mul_cancel_right A E hA
  have hs : F + F*U*E = E := by
    simpa only [A, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc] using hFA
  rw [bulkDysonRowTerm_diagonal ht hu hv]
  exact sub_eq_of_eq_add hs.symm

/-- The error from replacing every deleted compression with the two full
traces is an average of row differences. The factor m/n retains the actual
number m of independent rows for both centering conventions. -/
theorem effectiveBlock_trace_sub_dyson_eq (n : ℕ) (Z : Matrix (Fin (r+1)) I ℝ)
    {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 1 ≤ t) (a b : Fin 2) :
    let u := bulkResolventTraces n Z x y t
    let U := diagonal ![u.1,u.2]
    let M := fun i ↦ bulkScoreCompression n (Z i)
      (bulkShiftedPencil n (Z.submatrix i.succAbove id) x y t)⁻¹
    (effectiveBlock n x y t a b Z).trace/n -
      (((r+1 : ℕ) : ℝ)/n)*dysonTraceMatrix t u.1 u.2 a b =
      (∑ i, ((bulkDysonRowTerm t U - bulkDysonRowTerm t (M i))*dysonCoefficient t) a b)/n := by
  intro u U M
  have h := (posDef_and_inverse_norm_of_lower_bound _
    (mul_pos (zero_lt_one.trans_le ht) (lt_min hx hy))
    (bulkShiftedPencil_lower_bound n Z (min_le_left x y) (min_le_right x y) ht)).1
  have hu : 0 ≤ u.1 := div_nonneg ((h.inv.posSemidef.submatrix Sum.inl).trace_nonneg)
    (Nat.cast_nonneg n)
  have hv : 0 ≤ u.2 := div_nonneg ((h.inv.posSemidef.submatrix Sum.inr).trace_nonneg)
    (Nat.cast_nonneg n)
  rw [effectiveBlock_trace_deleted_rows n Z hx hy ht, ← dyson_at_diagonal ht hu hv]
  simp only [Matrix.sub_mul, Matrix.sub_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end Papers.arxiv_2612_50207.SphericalDesign
