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

public import Papers.quantum_learning_and_measurement.CertRefactor

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A matrix witness for separation from a unitary channel

For any fixed unit reference vector the overlap-weighted matrix B is
contractive and the half diamond distance is at most twice the operator
distance between B and the target unitary.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.Certification
open Phase.UnitaryMemory

open QuantumLearning.Block.Lower (trace_dual trace_dual_bound pair)

variable {D κ : Type} [Fintype D] [DecidableEq D] [Fintype κ]

lemma cert_defect_norm {U B : Mat D} (hu : Uᴴ * U = 1) (hb : ‖B‖ ≤ 1) :
    ‖1 - Bᴴ * B‖ ≤ 2 * ‖U - B‖ := by
  have hs := (norm_mul_le Uᴴ (U - B)).trans (mul_le_of_le_one_left (norm_nonneg _)
    (by rw [Matrix.l2_opNorm_conjTranspose]; exact echo_op_unitary hu))
  have ht := (norm_mul_le (U - B)ᴴ B).trans (mul_le_of_le_one_right (norm_nonneg _) hb)
  rw [Matrix.l2_opNorm_conjTranspose] at ht
  have h := norm_add_le_of_le hs ht
  rw [Matrix.mul_sub, hu, Matrix.conjTranspose_sub, Matrix.sub_mul, sub_add_sub_cancel,
    ← two_mul] at h
  exact h

lemma cert_trace_reverse (X Y : Mat D) :
    channelTraceNorm (X - Y) ≤ channelTraceNorm (Y - X) := by
  obtain ⟨M,hm,he⟩ := trace_dual (X - Y)
  have h := trace_dual_bound (Y - X) (show ‖-M‖ ≤ 1 by rwa [norm_neg])
  rw [pair, Matrix.neg_mul, ← Matrix.mul_neg, neg_sub] at h
  rw [pair] at he
  unfold channelTraceNorm
  rw [← he]
  exact h

theorem cert_unitary (K : κ → Mat D) (hk : ∑ j, (K j)ᴴ * K j = 1)
    {U : Mat D} (hu : Uᴴ * U = 1) {r : Ket D} (hr : ‖r‖ = 1) :
    echoHalfDiamond (∑ j, choiOp (K j)) (choiOp U) ≤
      2 * ‖U - ∑ j, conj ⟪act U r,act (K j) r⟫_ℂ • K j‖ := by
  obtain ⟨H,he,hh,hc⟩ := cert_refactor K hk hu hr
  have hb := cert_contraction K hk hu hr
  rw [← hc, echoHalfDiamond]
  apply csSup_le
  · have hz : channelTraceNorm (0 : Mat (D × D)) ≤ 1 := by
      rw [channelTraceNorm, QuantumLearning.Block.Lower.traceNorm,
        CFC.abs_of_nonneg _ le_rfl, Matrix.trace_zero, Complex.zero_re]
      exact zero_le_one
    exact ⟨_,0,hz,rfl⟩
  rintro _ ⟨X,hX,rfl⟩
  rw [cert_choi_amplify, cert_choi_apply]
  refine (div_le_div_of_nonneg_right (cert_trace_reverse _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  refine (channelAmplify_error hh hu X).trans ?_
  rw [he, norm_sub_rev]
  refine (mul_le_of_le_one_right (by positivity) hX).trans ?_
  change _ ≤ 2 * ‖U - certAmplitude K U r‖
  linarith only [cert_defect_norm hu hb]


end Phase.Certification

end

end Papers.quantum_learning_and_measurement
