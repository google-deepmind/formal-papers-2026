/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OrderedPencil
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Spectral expansion for a symmetric definite pencil -/

@[expose] public section
namespace Papers.arxiv_2612_50207.OrderedPencilBasis
open Matrix

variable {d : Type*} [Fintype d] [DecidableEq d] {C B : Matrix d d ℝ}

private theorem weighted_outer_mulVec (F : OrderedPencilBasis C B)
    (a : Fin (Fintype.card d) → ℝ) (i : Fin (Fintype.card d)) :
    (∑ j, a j • vecMulVec (F.basis j) (F.basis j)) *ᵥ (B *ᵥ F.basis i) =
      a i • F.basis i := by
  rw [Matrix.sum_mulVec, Finset.sum_eq_single i]
  · rw [smul_mulVec, vecMulVec_mulVec, F.orth, ite_eq_left rfl]
    simp
  · intro j _ hji
    rw [smul_mulVec, vecMulVec_mulVec, F.orth, ite_eq_right hji]
    simp
  · simp

private theorem matrix_eq_one_of_basis_action (F : OrderedPencilBasis C B)
    (A : Matrix d d ℝ) (h : ∀ i, A *ᵥ F.basis i = F.basis i) : A = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [one_mulVec, ← F.basis.sum_repr v, mulVec_sum]
  simp only [mulVec_smul, h]

/-- At every parameter outside the generalized spectrum, the resolvent is a
sum of rank-one matrices formed from the metric-orthonormal eigenvectors. -/
theorem shifted_inverse_eq_sum (F : OrderedPencilBasis C B) {t : ℝ}
    (ht : ∀ j, t ≠ F.root j) :
    (t • B - C)⁻¹ = ∑ j, (t - F.root j)⁻¹ • vecMulVec (F.basis j) (F.basis j) := by
  apply Matrix.inv_eq_left_inv
  apply F.matrix_eq_one_of_basis_action
  intro i
  rw [← mulVec_mulVec, sub_mulVec, smul_mulVec, F.eigen, ← sub_smul, mulVec_smul,
    F.weighted_outer_mulVec, smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr (ht i)), one_smul]

/-- The unweighted rank-one matrices sum to the inverse of the metric. -/
theorem metric_inverse_eq_sum (F : OrderedPencilBasis C B) :
    B⁻¹ = ∑ j, vecMulVec (F.basis j) (F.basis j) := by
  apply Matrix.inv_eq_left_inv
  apply F.matrix_eq_one_of_basis_action
  intro i
  rw [← mulVec_mulVec]
  simpa only [one_smul] using F.weighted_outer_mulVec (fun _ ↦ 1) i

end Papers.arxiv_2612_50207.OrderedPencilBasis
