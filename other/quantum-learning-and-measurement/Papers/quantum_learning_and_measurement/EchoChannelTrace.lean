/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.EchoChannelDual

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Trace norm estimates for coherent success and the reset remainder

A rank-independent estimate follows by testing against an arbitrary
contraction and moving both amplitudes to the observable side. The
success term is linear in the operator distance. The reset term is
controlled by the norm of the positive defect.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

open QuantumLearning.Block.Lower (pair pair_sub trace_dual trace_dual_bound traceNorm_nonneg)

variable {a h : Type} [Fintype a] [DecidableEq a] [Fintype h] [DecidableEq h]

lemma channelTraceNorm_outer (x : Ket a) : channelTraceNorm (outerKet x) = ‖x‖ ^ 2 := by
  rw [channelTraceNorm, QuantumLearning.Block.Lower.traceNorm,
    CFC.abs_of_nonneg _ (outer_positive x).nonneg, outer_normal, Complex.ofReal_re]

lemma channelTraceNorm_remainder (T S F : Mat h) :
    channelTraceNorm (T - (S + F)) ≤ channelTraceNorm (T - S) + channelTraceNorm F := by
  obtain ⟨M,hm,he⟩ := trace_dual (T - (S + F))
  have hp : pair M (T - (S + F)) = pair M (T - S) + pair (-M) F := by
    simp only [pair, Matrix.mul_sub, Matrix.mul_add, Matrix.neg_mul, Matrix.trace_sub,
      Matrix.trace_add, Matrix.trace_neg, Complex.sub_re, Complex.add_re, Complex.neg_re]
    ring
  unfold channelTraceNorm
  rw [← he, hp]
  exact add_le_add (trace_dual_bound _ hm) (trace_dual_bound _ (by rwa [norm_neg]))

lemma channel_cross_bound (A B : Matrix h a ℂ) (M : Mat h) (hm : ‖M‖ ≤ 1) :
    ‖Aᴴ * M * B‖ ≤ ‖A‖ * ‖B‖ := by
  have h := (Matrix.l2_opNorm_mul Aᴴ M).trans
    (mul_le_of_le_one_right (norm_nonneg _) hm)
  rw [Matrix.l2_opNorm_conjTranspose] at h
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

lemma channel_dual_difference {S T : Matrix h a ℂ} (ht : ‖T‖ ≤ 1) (hs : ‖S‖ ≤ 1)
    {M : Mat h} (hm : ‖M‖ ≤ 1) :
    ‖Tᴴ * M * T - Sᴴ * M * S‖ ≤ 2 * ‖S - T‖ := by
  have h₁ := (channel_cross_bound (T - S) T M hm).trans
    (mul_le_of_le_one_right (norm_nonneg _) ht)
  have h₂ := (channel_cross_bound S (T - S) M hm).trans
    (mul_le_of_le_one_left (norm_nonneg _) hs)
  have h := norm_add_le_of_le h₁ h₂
  rw [conjTranspose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub,
    sub_add_sub_cancel, ← two_mul, norm_sub_rev T S] at h
  exact h

theorem channel_success_traceNorm {S T : Matrix h a ℂ} (ht : ‖T‖ ≤ 1) (hs : ‖S‖ ≤ 1)
    (X : Mat a) :
    channelTraceNorm (T * X * Tᴴ - S * X * Sᴴ) ≤
      2 * ‖S - T‖ * channelTraceNorm X := by
  obtain ⟨M,hm,he⟩ := trace_dual (T * X * Tᴴ - S * X * Sᴴ)
  have hp : pair M (T * X * Tᴴ - S * X * Sᴴ) = pair (Tᴴ * M * T - Sᴴ * M * S) X := by
    rw [pair_sub, channel_pair_push, channel_pair_push]
    simp only [pair, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  unfold channelTraceNorm
  rw [← he, hp]
  exact (channel_pair_estimate _ _).trans
    (mul_le_mul_of_nonneg_right (channel_dual_difference ht hs hm) (traceNorm_nonneg _))


end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
