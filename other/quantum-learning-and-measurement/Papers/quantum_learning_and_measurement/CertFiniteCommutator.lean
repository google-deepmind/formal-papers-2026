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

public import Papers.quantum_learning_and_measurement.CertFiniteNoise
public import Papers.quantum_learning_and_measurement.BlockTraceTests

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The diamond distance of a unitary channel from the identity
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker

open UnitaryMemory
open scoped Matrix InnerProductSpace
variable {D : Type} [Fintype D] [DecidableEq D]

variable {A Y X : Mat D}

open QuantumLearning.Block.Lower (traceNorm trace_dual traceNorm_nonneg)

theorem commutator (ha : Aᴴ * A = 1) (ht : ‖Y‖ ≤ 1) (c : ℂ) :
    ‖Aᴴ * Y * A - Y‖ ≤ 2 * ‖A - c • 1‖ := by
  let B := A - c • (1:Mat D)
  have he : Aᴴ * Y * A - Y = Aᴴ * (Y * B - B * Y) := by
    unfold B
    rw [Matrix.mul_sub Y,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,
      Matrix.one_mul,sub_sub_sub_cancel_right,Matrix.mul_sub,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,ha,Matrix.one_mul]
  rw [he]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (show ‖Aᴴ‖ ≤ 1 by rw [l2_opNorm_conjTranspose]; exact echo_op_unitary ha)).trans ?_)
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ht))
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ht)))

theorem commutator_trace (ha : Aᴴ * A = 1) (X : Mat D) (c : ℂ) :
    traceNorm (A*X*Aᴴ-X) ≤ 2*‖A-c • 1‖*traceNorm X := by
  obtain ⟨M,hm,he⟩ := trace_dual (A*X*Aᴴ-X)
  have h : QuantumLearning.Block.Lower.pair M (A*X*Aᴴ-X) =
      QuantumLearning.Block.Lower.pair (Aᴴ*M*A-M) X := by
    rw [QuantumLearning.Block.Lower.pair_sub,channel_pair_push]
    simp only [QuantumLearning.Block.Lower.pair,Matrix.sub_mul,trace_sub,Complex.sub_re]
  rw [← he,h]
  exact (channel_pair_estimate _ _).trans
    (mul_le_mul_of_nonneg_right (commutator ha hm c) (traceNorm_nonneg _))

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
