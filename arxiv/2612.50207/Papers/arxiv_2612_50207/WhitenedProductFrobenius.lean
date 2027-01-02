/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FrobeniusSpectralLipschitz
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic

/-! # Frobenius bounds for products of rectangular contractions -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp
open scoped Matrix.Norms.Frobenius

private theorem frobenius_sq_columns {r p : Type*} [Fintype r] [Fintype p] (A : Matrix r p ℝ) :
    ‖A‖^2 = ∑ j, ‖toLp 2 (fun i ↦ A i j)‖^2 := by
  rw [frobenius_norm_sq_eq_sum_sq,Finset.sum_comm]
  simp only [EuclideanSpace.real_norm_sq_eq]

/-- Left multiplication by a Euclidean contraction contracts the Frobenius norm,
by applying the Euclidean bound to each column and summing the squared norms. -/
theorem frobenius_mul_le_of_opNorm_le_one {r p q : Type*} [Fintype r] [Fintype p] [Fintype q]
    [DecidableEq p] (Q : Matrix r p ℝ) (W : Matrix p q ℝ)
    (hQ : Matrix.instL2OpNormedAddCommGroup.norm Q ≤ 1) : ‖Q*W‖ ≤ ‖W‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [frobenius_sq_columns,frobenius_sq_columns]
  apply Finset.sum_le_sum
  intro j _
  let z := toLp 2 (fun i ↦ W i j)
  have hz := (Q.l2_opNorm_mulVec z).trans ((mul_le_mul_of_nonneg_right hQ (norm_nonneg z)).trans_eq
    (one_mul _))
  exact pow_le_pow_left₀ (norm_nonneg _) hz 2

/-- For two pairs of rectangular factors the Frobenius change of their cross product is
at most the sum of the two factor changes when the retained factors are contractions. -/
theorem whitenedProduct_frobenius_sub_le {r p q : Type*} [Fintype r] [Fintype p] [Fintype q]
    [DecidableEq r] [DecidableEq p] [DecidableEq q]
    (A A' : Matrix r p ℝ) (B B' : Matrix r q ℝ)
    (hA' : Matrix.instL2OpNormedAddCommGroup.norm A' ≤ 1)
    (hB : Matrix.instL2OpNormedAddCommGroup.norm B ≤ 1) :
    ‖Aᵀ*B-A'ᵀ*B'‖ ≤ ‖A-A'‖ + ‖B-B'‖ := by
  have hAt : Matrix.instL2OpNormedAddCommGroup.norm A'ᵀ ≤ 1 := by
    simpa only [← conjTranspose_eq_transpose_of_trivial,l2_opNorm_conjTranspose] using hA'
  have hBt : Matrix.instL2OpNormedAddCommGroup.norm Bᵀ ≤ 1 := by
    simpa only [← conjTranspose_eq_transpose_of_trivial,l2_opNorm_conjTranspose] using hB
  have ha : ‖(A-A')ᵀ*B‖ ≤ ‖A-A'‖ := by
    rw [← frobenius_norm_transpose ((A-A')ᵀ*B),transpose_mul,transpose_transpose]
    exact frobenius_mul_le_of_opNorm_le_one Bᵀ (A-A') hBt
  have hb := frobenius_mul_le_of_opNorm_le_one A'ᵀ (B-B') hAt
  have heq : Aᵀ*B-A'ᵀ*B' = (A-A')ᵀ*B + A'ᵀ*(B-B') := by
    rw [transpose_sub,Matrix.sub_mul,Matrix.mul_sub]
    abel
  rw [heq]
  exact (norm_add_le ..).trans (add_le_add ha hb)

end Papers.arxiv_2612_50207
