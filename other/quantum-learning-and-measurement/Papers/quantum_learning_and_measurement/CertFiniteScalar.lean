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

public import Papers.quantum_learning_and_measurement.CertFiniteCommutator

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Distance to any scalar matrix controls the error of a unitary channel
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker

open UnitaryMemory
open QuantumLearning.Block.Lower (traceNorm trace_dual traceNorm_nonneg)
open scoped Matrix InnerProductSpace
variable {D : Type} [Fintype D] [DecidableEq D]

variable {A Y X : Mat D}

omit [Fintype D] in
theorem tail_one : channelTail (r := D) (1:Mat D) = 1 := one_kronecker_one

omit [Fintype D] in
theorem tail_scalar (c : ℂ) : channelTail (r := D) (c • (1:Mat D)) = c • 1 := by
  rw [channelTail,smul_kronecker,one_kronecker_one]

theorem scalar_bound (ha : Aᴴ * A = 1) (c : ℂ) :
    echoHalfDiamond (choiOp A) (choiOp 1) ≤ ‖A-c • 1‖ := by
  apply csSup_le
  · have hz : traceNorm (0 : Mat (D × D)) ≤ 1 := by
      rw [QuantumLearning.Block.Lower.traceNorm,CFC.abs_of_nonneg _ le_rfl,Matrix.trace_zero,
        Complex.zero_re]
      exact zero_le_one
    exact ⟨_,0,hz,rfl⟩
  rintro _ ⟨X,hX,rfl⟩
  rw [cert_choi_apply,cert_choi_apply,channelTarget,channelTarget,tail_one,
    conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  have hi := commutator_trace (channelTail_iso ha) X c
  rw [← tail_scalar,← channelTail_sub] at hi
  have hh := (mul_le_of_le_one_right (by positivity) hX :
    2*‖channelTail (r := D) (A-c • 1)‖*traceNorm X ≤ 2*‖channelTail (r := D) (A-c • 1)‖)
  have hu := channelTail_norm D (A-c • 1)
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    ((hi.trans hh).trans (by rw [mul_comm _ (2:ℝ)]; exact mul_le_mul_of_nonneg_left hu (by
        norm_num)))

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
