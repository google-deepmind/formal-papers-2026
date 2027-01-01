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

public import Papers.quantum_learning_and_measurement.ParityGatePaths

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Bilinearity of the ordered output and the two rotated assignments
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
    InnerProductSpace

lemma out_mix1 (a c : ℂ) (A C B : G) :
    out (a • A + c • C) B = a • out A B + c • out C B := by
  have h : bell (a • A + c • C) = a • bell A + c • bell C := by
    ext i j
    simp only [bell,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  unfold out applyGate
  rw [h]
  simp only [Matrix.mul_add,Matrix.mul_smul]

lemma out_mix2 (a c : ℂ) (A B C : G) :
    out A (a • B + c • C) = a • out A B + c • out A C := by
  have h (x : Col Joint) :
      applyGate (a • B + c • C) x = a • applyGate B x + c • applyGate C x := by
    ext ⟨i,k⟩ j
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,applyGate_val,Fin.sum_univ_two]
    ring
  unfold out
  rw [h,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul]

lemma P_linear : P = τ • X + τ • Y := by rw [P,smul_add]
lemma Q_linear : Q = τ • X + -τ • Y := by rw [Q,smul_sub,neg_smul,sub_eq_add_neg]

lemma out_PQ : out P Q =
    (1/2:ℂ) • (out X X - out Y Y - out X Y + out Y X) := by
  rw [P_linear,Q_linear,out_mix1,out_mix2,out_mix2]
  simp only [neg_smul,smul_add,smul_neg,smul_smul,tau_self]
  module

lemma out_QP : out Q P =
    (1/2:ℂ) • (out X X - out Y Y + out X Y - out Y X) := by
  rw [P_linear,Q_linear,out_mix1,out_mix2,out_mix2]
  simp only [smul_add,smul_smul,neg_mul,tau_self]
  module
end QuantumLearning.SwitchParity

end

end Papers.quantum_learning_and_measurement
