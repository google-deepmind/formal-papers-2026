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

public import Papers.quantum_learning_and_measurement.CertFiniteFill

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The output state orthogonal to a certifying input
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker

open UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix InnerProductSpace
variable {D : Type} [Fintype D] [DecidableEq D]

variable {A Y X : Mat D}

theorem noise_trace (A : Mat D) (ht : Y.trace = 1) (X : Mat D) :
    (unitAmpApply (fill A Y) X).trace = X.trace := by
  rw [noise_action,trace_add,trace_smul,ht,smul_eq_mul,mul_one,Matrix.sub_mul,
    Matrix.one_mul,trace_sub,Matrix.trace_mul_cycle,add_sub_cancel]

theorem reflected {P : Mat D} (hp : P.PosSemidef) (hi : P * P = P) :
    (1-(P+P))ᴴ * (1-(P+P)) ≤ 1 := by
  rw [conjTranspose_sub,conjTranspose_one,conjTranspose_add,hp.isHermitian.eq,
    Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.add_mul,
    Matrix.mul_add,hi]
  apply le_of_eq
  abel

theorem separated (A : Mat D) (hx : X.PosSemidef) (ht : X.trace = 1)
    (hi : X * X = X) (hy : Y.trace = 1) (ho : X * Y = 0) (hz : X * A * X = 0) :
    1 ≤ echoHalfDiamond (fill A Y) (choiOp 1) := by
  have he : X * unitAmpApply (fill A Y) X = 0 := by
    rw [noise_action,Matrix.mul_add,Matrix.mul_smul,ho,smul_zero,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,hz,Matrix.zero_mul,add_zero]
  have hh := Radius.diamond_test (fill A Y) (choiOp 1) hx ht hi
    (show Xᴴ * X = X by rw [hx.isHermitian.eq,hi]) (reflected hx hi)
  rw [unitAmpApply_choi,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,
    Matrix.sub_mul,Matrix.one_mul,Matrix.add_mul,he,add_zero,sub_zero,
    noise_trace A hy,Matrix.sub_mul,Matrix.one_mul,Matrix.add_mul,hi,
    trace_sub,trace_add,ht] at hh
  norm_num at hh
  exact hh

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
