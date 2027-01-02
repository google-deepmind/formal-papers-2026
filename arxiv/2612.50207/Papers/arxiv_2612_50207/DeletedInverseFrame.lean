/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalExteriorLimit
import Mathlib.Tactic

/-! # Recovery of the view rotation from the restored penalized pencil -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix MeasureTheory

variable {p q n r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
local notation "X" => Fin (p+1)
local notation "Y" => Fin (q+1)
local notation "I" => X ⊕ Y

private theorem split_view_projection :
    (penalty (p+1) (q+1) 1 0).submatrix (order p q) (order p q) =
      fromBlocks (signalPenalty 1 1 0) 0 0 (penalty p q 1 0) := by
  ext a b
  rcases a with a | (i|i) <;> rcases b with b | (j|j)
  all_goals try fin_cases a
  all_goals try fin_cases b
  all_goals simp [order, penalty, signalPenalty, frame, Matrix.one_apply, fromBlocks,
    submatrix, Ne.symm (Fin.succ_ne_zero _)]

/-- An orthogonal rotation that restores the pencil at every pair of penalties preserves
each view. Subtracting the zero-penalty pencil from the one with unit first penalty
identifies the rotated first-view projector. -/
theorem RestoredPencil.rotation_frame {P : Measure Ω} {T : Ω → Matrix (Fin n) I ℝ}
    {U : Matrix I I ℝ} {ρ : ℝ} (H : RestoredPencil r P T U ρ) (ω : Ω) (hU : Uᵀ*U=1) :
    ∃ (A : Matrix X X ℝ) (B : Matrix Y Y ℝ), Aᵀ*A=1 ∧ Bᵀ*B=1 ∧ U=frame A B := by
  let V := penalty (p+1) (q+1) 1 0
  let e := order p q
  have hl : empiricalShiftedBlocks (T ω) 1 0 1 U e - empiricalShiftedBlocks (T ω) 0 0 1 U e =
      (Uᵀ * V * U).submatrix e e := by
    let S := empiricalGram (T ω)
    have hdiff : (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ 1 0 - ridgeCrossMatrix S) -
        (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ 0 0 - ridgeCrossMatrix S) = V := by
      ext (i|i) (j|j) <;> simp [V, ridgeMatrix, penalty, frame, Matrix.sub_apply]
    have h := congrArg (fun Z ↦ (Uᵀ*Z*U).submatrix e e) hdiff
    ext i j
    simpa only [empiricalShiftedBlocks, one_smul, S, Matrix.mul_sub, Matrix.sub_mul,
      submatrix_apply, Matrix.sub_apply] using congrFun (congrFun h i) j
  rw [H.blocks ω 1 0 1, H.blocks ω 0 0 1] at hl
  have he : (Uᵀ*V*U).submatrix e e = V.submatrix e e := by
    rw [← hl, show V.submatrix e e = _ from split_view_projection]
    ext (a|a) (b|b)
    all_goals simp [signalPenalty, penalty, frame, fromBlocks_zero, Matrix.add_apply]
    fin_cases a <;> fin_cases b <;> rfl
  have hrot : Uᵀ*V*U = V := by
    ext i j
    simpa only [submatrix_apply, Equiv.apply_symm_apply] using congrFun (congrFun he (e.symm i)) (e.symm j)
  have hcomm := congrArg (U * ·) hrot
  simp only [← Matrix.mul_assoc, mul_eq_one_comm.mp hU, one_mul] at hcomm
  obtain ⟨A,B,C,D,h⟩ : ∃ A B C D, U=fromBlocks A B C D :=
    ⟨_,_,_,_,(fromBlocks_toBlocks U).symm⟩
  subst U
  simp only [V, penalty, frame, one_smul, zero_smul, fromBlocks_multiply, Matrix.one_mul,
    Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero] at hcomm
  have hB := congrArg Matrix.toBlocks₁₂ hcomm
  have hC := congrArg Matrix.toBlocks₂₁ hcomm
  simp only [toBlocks_fromBlocks₁₂] at hB
  simp only [toBlocks_fromBlocks₂₁] at hC
  subst B
  subst C
  simp only [fromBlocks_transpose, transpose_zero, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    zero_add, add_zero, ← fromBlocks_one] at hU
  exact ⟨A,D,congrArg Matrix.toBlocks₁₁ hU,congrArg Matrix.toBlocks₂₂ hU,rfl⟩

end Papers.arxiv_2612_50207.SphericalDesign
