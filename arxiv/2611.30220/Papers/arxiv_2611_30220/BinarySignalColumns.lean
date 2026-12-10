/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Papers.arxiv_2611_30220.BinaryPureHelstrom

/-! Two-column factorizations of the equal-prior mixture and its classical
record. The record columns are orthogonal even when the signal vectors coincide. -/
public section
noncomputable section
open Matrix Set
open scoped BigOperators Kronecker
namespace Papers.arxiv_2611_30220.BinarySpectra
open Measurement

open Papers.arxiv_2611_30220.Helstrom
open Papers.arxiv_2611_30220.Pinching
variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The equal prior on two labels. -/
abbrev halfPrior := binaryPrior (1/2)
theorem halfPrior_nonneg (i : Fin 2) : 0 ≤ halfPrior i :=
  binary_prior_nonneg (by constructor <;> norm_num) i
theorem halfPrior_sum : ∑ i, halfPrior i = 1 := binary_prior_sum _

/-- The matrix with the two signal vectors as columns. -/
@[expose] def columns (v w : D → ℂ) : Matrix D (Fin 2) ℂ := fun i => ![v i,w i]
/-- A signal vector supported on one classical label. -/
@[expose] def tagged (x : Fin 2) (v : D → ℂ) (i : Fin 2 × D) : ℂ := if i.1=x then v i.2 else 0

omit [DecidableEq D] in
theorem tagged_normalized (x : Fin 2) (v : D → ℂ) (hv : amplitude v v = 1) :
    amplitude (tagged x v) (tagged x v) = 1 := by
  simpa [amplitude, dotProduct, tagged, Fintype.sum_prod_type] using hv

omit [DecidableEq D] in
theorem tagged_orthogonal (v w : D → ℂ) : amplitude (tagged 0 v) (tagged 1 w) = 0 := by
  simp [amplitude,dotProduct,tagged,Fintype.sum_prod_type]

omit [DecidableEq D] in
theorem column_gram (v w : D → ℂ) (hv : amplitude v v = 1) (hw : amplitude w w = 1) :
    (columns v w).conjTranspose * columns v w =
      !![1, amplitude v w; star (amplitude v w), 1] := by
  have hc : amplitude w v = star (amplitude v w) := by
    simp [amplitude,dotProduct,star_sum,mul_comm]
  ext i j
  fin_cases i <;> fin_cases j
  · exact hv
  · rfl
  · exact hc
  · exact hw

omit [DecidableEq D] [Fintype D] in
theorem average_factorization (v w : D → ℂ) :
    (∑ x, binaryBlocks (1 / 2) v w x) =
      ((1 / 2 : ℂ) • columns v w) * (columns v w).conjTranspose := by
  rw [Fin.sum_univ_two]
  ext i j
  change (1/2 : ℝ) • (v i * star (v j)) + (1-1/2 : ℝ) • (w i * star (w j)) = _
  simp only [one_div, RCLike.star_def, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_one, Matrix.mul_apply,
    Matrix.smul_apply, columns, smul_eq_mul, conjTranspose_apply, Fin.sum_univ_two, Fin.isValue,
    cons_val_zero, cons_val_one, cons_val_fin_one]
  ring

omit [DecidableEq D] [Fintype D] in
theorem joint_factorization (v w : D → ℂ) :
    let V := columns (tagged 0 v) (tagged 1 w)
    jointState (binaryBlocks (1/2) v w) = ((1/2 : ℂ) • V) * V.conjTranspose := by
  dsimp only
  ext ⟨x,i⟩ ⟨y,j⟩
  fin_cases x <;> fin_cases y <;>
    norm_num [jointState, binaryBlocks, signalBlocks, binaryPrior, purePair, projector,
      Matrix.mul_apply, Fin.sum_univ_two, columns, tagged, Matrix.conjTranspose_apply,
      Complex.real_smul, Matrix.vecMulVec_apply] <;> ring

end Papers.arxiv_2611_30220.BinarySpectra
