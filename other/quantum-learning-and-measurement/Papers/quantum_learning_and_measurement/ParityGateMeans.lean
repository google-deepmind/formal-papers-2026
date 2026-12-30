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

public import Papers.quantum_learning_and_measurement.ParityGateOverlap
public import Papers.quantum_learning_and_measurement.ParityGatePolarize
public import Papers.quantum_learning_and_measurement.ParityGateRoutes

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The eight expected answers of the one-pair experiment
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
    InnerProductSpace

lemma ol_neg (v w : LVec) : overlapL (-v) w = -overlapL v w := by
  rw [overlapL,Matrix.conjTranspose_neg,Matrix.neg_mul,Matrix.neg_apply]
  rfl

lemma expected_XX : expectation (out X X) = 1 := by
  rw [out_XX,expectation]
  norm_num [Matrix.mul_smul,Matrix.mul_add,Matrix.mul_sub,on00,on31,on10,on21,on12,on20,on11,on23,
    ol_scale,or_scale,ol_add,or_add,ol_sub,or_sub,or_neg,ol_neg,overlap_basis,tau_self,tau_square]

lemma expected_YY : expectation (out Y Y) = 1 := by
  rw [out_YY,expectation]
  norm_num [Matrix.mul_smul,Matrix.mul_add,Matrix.mul_sub,on00,on31,on10,on21,on12,on20,on11,on23,
    ol_scale,or_scale,ol_add,or_add,ol_sub,or_sub,or_neg,ol_neg,overlap_basis,tau_self,tau_square]

lemma expected_XI : expectation (out X 1) = τ := by
  rw [out_XI,expectation]
  norm_num [Matrix.mul_smul,Matrix.mul_add,Matrix.mul_sub,on00,on31,on10,on21,on12,on20,on11,on23,
    ol_scale,or_scale,ol_add,or_add,ol_sub,or_sub,or_neg,ol_neg,overlap_basis,tau_self,tau_square]

lemma expected_IX : expectation (out 1 X) = 1 := by
  rw [out_IX,expectation]
  norm_num [Matrix.mul_smul,Matrix.mul_add,Matrix.mul_sub,on00,on31,on10,on21,on12,on20,on11,on23,
    ol_scale,or_scale,ol_add,or_add,ol_sub,or_sub,or_neg,ol_neg,overlap_basis,tau_self,tau_square]

lemma expected_YZ : expectation (out Y Z) = -τ := by
  rw [out_YZ,expectation]
  norm_num [Matrix.mul_smul,Matrix.mul_add,Matrix.mul_sub,on00,on31,on10,on21,on12,on20,on11,on23,
    ol_scale,or_scale,ol_add,or_add,ol_sub,or_sub,or_neg,ol_neg,overlap_basis,tau_self,tau_square]
  ring_nf

lemma expected_ZY : expectation (out Z Y) = -1 := by
  rw [out_ZY,expectation]
  norm_num [Matrix.mul_smul,Matrix.mul_add,Matrix.mul_sub,on00,on31,on10,on21,on12,on20,on11,on23,
    ol_scale,or_scale,ol_add,or_add,ol_sub,or_sub,or_neg,ol_neg,overlap_basis,tau_self,tau_square]

lemma expected_PQ : expectation (out P Q) = -τ := by
  rw [out_PQ,out_XX,out_YY,out_XY,out_YX,expectation]
  norm_num [Matrix.mul_smul,Matrix.mul_add,Matrix.mul_sub,on00,on31,on10,on21,on12,on20,on11,on23,
    ol_scale,or_scale,ol_add,or_add,ol_sub,or_sub,or_neg,ol_neg,overlap_basis,tau_self,tau_square]
  ring_nf

lemma expected_QP : expectation (out Q P) = -τ := by
  rw [out_QP,out_XX,out_YY,out_XY,out_YX,expectation]
  norm_num [Matrix.mul_smul,Matrix.mul_add,Matrix.mul_sub,on00,on31,on10,on21,on12,on20,on11,on23,
    ol_scale,or_scale,ol_add,or_add,ol_sub,or_sub,or_neg,ol_neg,overlap_basis,tau_self,tau_square]
  ring_nf
end QuantumLearning.SwitchParity

end

end Papers.quantum_learning_and_measurement
