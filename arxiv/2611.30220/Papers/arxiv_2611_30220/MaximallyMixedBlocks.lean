/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.PositiveBlockSegment

/-! Mixing CQ blocks with the maximally mixed joint state. -/
public section
noncomputable section
open Matrix Set
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2611_30220.ConditionalContinuity

/-- Each label receives the same block of the maximally mixed joint state. -/
@[expose] def uniformBlocks (X D : Type*) [Fintype X] [Fintype D] [DecidableEq D] : X →
  Matrix D D ℂ :=
  fun _ ↦ (1 / (Fintype.card (D × X) : ℝ)) • 1

variable (X D : Type*) [Fintype X] [Fintype D] [DecidableEq X] [DecidableEq D]
  [Nonempty X] [Nonempty D]

omit [DecidableEq X] in
theorem uniformBlocks_posDef (x : X) : (uniformBlocks X D x).PosDef := by
  have hp : 0 < (Fintype.card (D × X) : ℝ) := by exact_mod_cast Fintype.card_pos
  exact Matrix.PosDef.one.smul (one_div_pos.mpr hp)

omit [Nonempty X] [Nonempty D] in
/-- The regularizing blocks have joint density equal to the uniform matrix. -/
theorem uniformBlocks_blockDiagonal :
    blockDiagonal (uniformBlocks X D) =
      (1 / (Fintype.card (D × X) : ℝ)) • (1 : Matrix (D × X) (D × X) ℂ) := by
  change blockDiagonal ((1 / (Fintype.card (D × X) : ℝ)) • (1 : X → Matrix D D ℂ)) = _
  rw [blockDiagonal_smul, blockDiagonal_one]

omit [DecidableEq X] in
theorem uniformBlocks_trace : (∑ x, uniformBlocks X D x).trace = 1 := by
  classical
  rw [trace_sum, ← trace_blockDiagonal, uniformBlocks_blockDiagonal]
  have hc : (Fintype.card (D × X) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Matrix.trace_smul, Matrix.trace_one, Complex.real_smul]
  push_cast
  simpa only [one_div] using inv_mul_cancel₀ hc

omit [DecidableEq X] in
/-- A positive mixing weight gives positive definite blocks, including at any zero input block. -/
theorem uniformMix_posDef (A : X → Matrix D D ℂ) (ha : ∀ x, (A x).PosSemidef)
    {e : ℝ} (he : e ∈ Ioc 0 1) (x : X) :
    (blockSegment A (uniformBlocks X D) e x).PosDef :=
  Matrix.PosDef.posSemidef_add ((ha x).smul (sub_nonneg.mpr he.2))
    ((uniformBlocks_posDef X D x).smul he.1)

end Papers.arxiv_2611_30220.ConditionalContinuity
