/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.PositiveBlockSegment

/-! Tensoring each block of a CQ ensemble with the same independent ancillary state. -/
public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Kronecker
namespace Papers.arxiv_2611_30220.ConditionalContinuity

variable {X D C : Type*} [Fintype X] [Fintype D] [DecidableEq D]
  [Fintype C]

/-- Append the same independent quantum state to every subnormalized CQ block. -/
@[expose] def ancillaBlocks (τ : Matrix C C ℂ) (A : X →
  Matrix D D ℂ) (x : X) : Matrix (D × C) (D × C) ℂ :=
  A x ⊗ₖ τ

omit [Fintype X] [DecidableEq D] [Fintype D] [Fintype C] in
theorem ancillaBlocks_posSemidef (τ : Matrix C C ℂ) (A : X → Matrix D D ℂ)
    (hτ : τ.PosSemidef) (ha : ∀ x, (A x).PosSemidef) (x : X) : (ancillaBlocks τ A x).PosSemidef :=
  (ha x).kronecker hτ

omit [Fintype D] [DecidableEq D] [Fintype C] in
theorem sum_ancillaBlocks (τ : Matrix C C ℂ) (A : X → Matrix D D ℂ) :
    ∑ x, ancillaBlocks τ A x = (∑ x, A x) ⊗ₖ τ := by
  ext ⟨i,c⟩ ⟨j,b⟩
  simp only [ancillaBlocks, Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]

omit [DecidableEq D] in
theorem ancillaBlocks_trace (τ : Matrix C C ℂ) (A : X → Matrix D D ℂ)
    (hτ : τ.trace = 1) (ht : (∑ x, A x).trace = 1) : (∑ x, ancillaBlocks τ A x).trace = 1 := by
  rw [sum_ancillaBlocks, trace_kronecker, ht, hτ, mul_one]

omit [Fintype D] [DecidableEq D] [Fintype C] in
/-- Along the segment between extended endpoints the marginal is the extension of the
original marginal at the same parameter. -/
theorem ancilla_segment_marginal (τ : Matrix C C ℂ) (A B : X → Matrix D D ℂ) (s : ℝ) :
    (∑ x, blockSegment (ancillaBlocks τ A) (ancillaBlocks τ B) s x) =
      (∑ x, blockSegment A B s x) ⊗ₖ τ := by
  rw [← sum_ancillaBlocks]
  apply Finset.sum_congr rfl
  intro x _
  simp only [blockSegment, ancillaBlocks, Matrix.add_kronecker, Matrix.smul_kronecker]

end Papers.arxiv_2611_30220.ConditionalContinuity
