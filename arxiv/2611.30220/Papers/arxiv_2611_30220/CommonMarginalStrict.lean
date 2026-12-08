/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.CQPathBound
public import Papers.arxiv_2611_30220.OptimalContinuity

/-! Strictness of conditional subentropy when the two quantum marginals agree. -/
public section
noncomputable section
open Matrix Set
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2611_30220.ConditionalContinuity
open Representations
open Papers.arxiv_2611_30220.MixedQubit (traceDistance)

/-- This includes the common pure marginal case of Theorem 14. The equal marginal
terms cancel, leaving the ordinary subentropy difference of the two joint states. -/
theorem cq_strict_of_same_marginal {X D : Type*} [Fintype X] [DecidableEq X]
    [Fintype D] [DecidableEq D] (A B : X → Matrix D D ℂ)
    (ha : ∀ x, (A x).PosSemidef) (hb : ∀ x, (B x).PosSemidef)
    (hta : (∑ x, A x).trace = 1) (htb : (∑ x, B x).trace = 1)
    (he : (∑ x, A x) = ∑ x, B x) (hne : blockDiagonal A ≠ blockDiagonal B) :
    |blockConditionalQ B - blockConditionalQ A| <
      traceDistance (blockDiagonal A) (blockDiagonal B) := by
  have trA : (blockDiagonal A).trace = 1 := by simpa only [trace_blockDiagonal, trace_sum] using hta
  have trB : (blockDiagonal B).trace = 1 := by simpa only [trace_blockDiagonal, trace_sum] using htb
  have h := (SpectralContinuity.quantum_lipschitz (blocks_posSemidef A ha) trA
    (blocks_posSemidef B hb) trB).2 hne
  change |matrixSubentropy (blockDiagonal A) - matrixSubentropy (blockDiagonal B)| < _ at h
  rw [blockConditionalQ, blockConditionalQ, he, sub_sub_sub_cancel_right, abs_sub_comm]
  exact h

end Papers.arxiv_2611_30220.ConditionalContinuity
