/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.RidgeMatrixBounds
import Mathlib.Tactic.Linarith

/-! # The regularized roots in Appendix B.1

For a positive semidefinite joint covariance and positive ridge penalties, both
the sum and the difference of the pencil matrices are positive definite.
Their quadratic forms bound every signed generalized eigenvalue.
-/

@[expose] public section

namespace Papers.arxiv_2612_50207

open Matrix Set
open scoped MatrixOrder

variable {p q : ℕ}

/-- The matrix C of the ridge pencil retains just the cross-covariance blocks of S. -/
def ridgeCrossMatrix (S : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  fromBlocks 0 S.toBlocks₁₂ S.toBlocks₂₁ 0

/-- A signed generalized eigenvalue of the ridge pencil in eq:pencil. -/
def IsRidgeRoot (S : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) (x y d : ℝ) : Prop :=
  ∃ w ≠ 0, ridgeCrossMatrix S *ᵥ w = d • (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y *ᵥ w)

/-- Adding the penalties to the joint covariance gives B+C. Reversing the sign of
the second view before adding the same penalties gives B−C. -/
theorem ridgeMatrix_add_sub_cross_posDef (S : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ)
    (hS : S.PosSemidef) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
    (B + ridgeCrossMatrix S).PosDef ∧ (B - ridgeCrossMatrix S).PosDef := by
  let P := ridgeMatrix (p := p) (q := q) 0 0 x y
  have hP : P.PosDef := (posDef_and_inverse_norm_of_lower_bound P (lt_min hx hy)
    (ridgeMatrix_lower_bound 0 0 .zero .zero (min_le_left x y) (min_le_right x y))).1
  let J : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
    diagonal (Sum.elim (fun _ ↦ 1) (fun _ ↦ -1))
  constructor
  · convert hP.add_posSemidef hS using 1
    ext (i|i) (j|j) <;>
      simp [P, ridgeMatrix, ridgeCrossMatrix, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂,
        add_comm]
  · convert hP.add_posSemidef (hS.conjTranspose_mul_mul_same J) using 1
    ext (i|i) (j|j) <;>
      simp [P, J, ridgeMatrix, ridgeCrossMatrix, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂,
        mul_diagonal, diagonal_mul, add_comm]

/-- With both penalties positive, every regularized root lies strictly between −1 and 1. -/
theorem ridgeRoot_mem_Ioo (S : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ)
    (hS : S.PosSemidef) {x y d : ℝ} (hx : 0 < x) (hy : 0 < y) (hd : IsRidgeRoot S x y d) :
    d ∈ Ioo (-1) 1 := by
  obtain ⟨w, hw, heig⟩ := hd
  obtain ⟨hplus, hminus⟩ := ridgeMatrix_add_sub_cross_posDef S hS hx hy
  have hp := hplus.dotProduct_mulVec_pos hw
  have hm := hminus.dotProduct_mulVec_pos hw
  simp only [star_trivial, add_mulVec, dotProduct_add, heig, dotProduct_smul, smul_eq_mul] at hp
  simp only [star_trivial, sub_mulVec, dotProduct_sub, heig, dotProduct_smul, smul_eq_mul] at hm
  have hb : 0 < w ⬝ᵥ (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y *ᵥ w) := by linarith only [hp, hm]
  exact ⟨(mul_lt_mul_iff_left₀ hb).mp (by linarith only [hp]),
    (mul_lt_mul_iff_left₀ hb).mp (by linarith only [hm])⟩

/-- The closed interval bound stated after eq:opbounds in Appendix B.1. -/
theorem ridgeRoot_mem_Icc (S : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ)
    (hS : S.PosSemidef) {x y d : ℝ} (hx : 0 < x) (hy : 0 < y) (hd : IsRidgeRoot S x y d) :
    d ∈ Icc (-1) 1 :=
  Ioo_subset_Icc_self (ridgeRoot_mem_Ioo S hS hx hy hd)

/-- The appendix bound for every rectangular joint data matrix, including centered rows. -/
theorem empirical_ridgeRoot_mem_Icc {n : ℕ} (Z : Matrix (Fin n) (Fin p ⊕ Fin q) ℝ)
    {x y d : ℝ} (hx : 0 < x) (hy : 0 < y) (hd : IsRidgeRoot (empiricalGram Z) x y d) :
    d ∈ Icc (-1) 1 :=
  ridgeRoot_mem_Icc _ (empiricalGram_posSemidef Z) hx hy hd

end Papers.arxiv_2612_50207
