/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.PositiveBlockSegment
public import Papers.arxiv_2611_30220.MixedQubitDistance

/-! Exact scaling of the joint trace distance under common mixing. -/
public section
noncomputable section
open Matrix Set
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2611_30220.ConditionalContinuity
open Papers.arxiv_2611_30220.MixedQubit (traceDistance)

variable {X D : Type*} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]

omit [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D] in
/-- Every convex combination of positive semidefinite blocks is positive semidefinite. -/
theorem blockSegment_posSemidef (A B : X → Matrix D D ℂ)
    (ha : ∀ x, (A x).PosSemidef) (hb : ∀ x, (B x).PosSemidef)
    {s : ℝ} (hs : s ∈ Icc 0 1) (x : X) : (blockSegment A B s x).PosSemidef :=
  ((ha x).smul (sub_nonneg.mpr hs.2)).add ((hb x).smul hs.1)

omit [DecidableEq D] in
/-- A common admixture scales the trace distance by the retained weight. -/
theorem commonMix_traceDistance (A B U : X → Matrix D D ℂ) {e : ℝ} (he : e ∈ Icc 0 1) :
    traceDistance (blockDiagonal (blockSegment A U e)) (blockDiagonal (blockSegment B U e)) =
      (1 - e) * traceDistance (blockDiagonal A) (blockDiagonal B) := by
  classical
  have h : blockDiagonal (blockSegment A U e) - blockDiagonal (blockSegment B U e) =
      (1 - e) • (blockDiagonal A - blockDiagonal B) := by
    rw [← blockDiagonal_sub, ← blockDiagonal_sub, ← blockDiagonal_smul]
    congr 1
    funext x
    change ((1 - e) • A x + e • U x) - ((1 - e) • B x + e • U x) = (1 - e) • (A x - B x)
    rw [add_sub_add_right_eq_sub, smul_sub]
  rw [traceDistance, h, CFC.abs_smul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr he.2), traceDistance, mul_div_assoc]

end Papers.arxiv_2611_30220.ConditionalContinuity
