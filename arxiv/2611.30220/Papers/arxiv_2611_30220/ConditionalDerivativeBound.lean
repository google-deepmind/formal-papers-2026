/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.HalfTracePairing
public import Papers.arxiv_2611_30220.PositiveBlockSegment
public import Papers.arxiv_2611_30220.ExtremalEigenbasis

/-! A trace-zero perturbation of a normalized CQ state gains a factor of one half. -/
public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2611_30220.ConditionalContinuity
open Papers.arxiv_2611_30220.MixedQubit (traceDistance)
open Papers.arxiv_2611_30220.SpectralContinuity (traceDistance_comm)

variable {X D : Type*} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]

/-- The trace pairing with the conditional gradient costs at most κ times half the trace norm
of the joint perturbation. Only the total trace of all the blocks must vanish. -/
theorem conditionalGradient_pairing_bound (A H : X → Matrix D D ℂ)
    (ha : ∀ x, (A x).PosSemidef) (hh : ∀ x, (H x).IsHermitian) (hz : (∑ x, H x).trace = 0) :
    |∑ x, (((spatialSign (∑ y, A y) - blockSpatialSign A x) * H x).trace).re| ≤
      ‖spatialSign (∑ x, A x)‖ * ((CFC.abs (blockDiagonal H)).trace.re / 2) := by
  apply block_pairing_half_bound _ H _ (norm_nonneg _) _ _ hh hz
  · exact fun x ↦ (spatialSign_block_gradient_order A ha x).1
  · exact fun x ↦ (spatialSign_block_gradient_order A ha x).2.1.trans
      (spatialSign_block_gradient_order A ha x).2.2

/-- The derivative of conditional subentropy itself at a positive definite normalized family,
in an arbitrary Hermitian direction of total trace zero. -/
theorem conditionalSubentropy_derivative_bound [Nonempty X] (A H : X → Matrix D D ℂ)
    (ha : ∀ x, (A x).PosDef) (ht : (∑ x, A x).trace = 1)
    (hh : ∀ x, (H x).IsHermitian) (hz : (∑ x, H x).trace = 0) :
    |deriv (fun s : ℝ ↦ blockConditionalQ (fun x ↦ A x + s • H x)) 0| ≤
      ‖spatialSign (∑ x, A x)‖ * ((CFC.abs (blockDiagonal H)).trace.re / 2) := by
  unfold blockConditionalQ
  rw [(conditionalSubentropy_gradient A H ha ht hh hz).deriv]
  exact conditionalGradient_pairing_bound A H (fun x ↦ (ha x).posSemidef) hh hz

open scoped Classical in
/-- For the segment direction this is exactly the joint trace distance. -/
theorem blockDifference_half_eq_traceDistance {F : Type*} [Fintype F] (A B : X → Matrix F F ℂ) :
    (CFC.abs (blockDiagonal (fun x ↦ B x - A x))).trace.re / 2 =
      traceDistance (blockDiagonal A) (blockDiagonal B) := by
  classical
  rw [traceDistance_comm]
  exact congrArg (fun H ↦ (CFC.abs H).trace.re / 2) (blockDiagonal_sub B A)

end Papers.arxiv_2611_30220.ConditionalContinuity
