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

public import Papers.quantum_learning_and_measurement.ParityGateColumns

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Bell basis and normalized input used by the ordered strategy
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
    InnerProductSpace

/-- `pauli` is given by `![1,X,Y,Z] j`. -/
def pauli (j : Flag) : G := ![1,X,Y,Z] j
/-- `bell` is given by `Matrix.of fun i _ => τ * A i.1 i.2`. -/
def bell (A : G) : Col Port := Matrix.of fun i _ => τ * A i.1 i.2
/-- `bellBasis` is given by `Matrix.of fun i j => bell (pauli j) i ()`. -/
def bellBasis : Matrix Port Flag ℂ := Matrix.of fun i j => bell (pauli j) i ()

lemma tau_self : τ*τ = 1/2 := by rw [← sq,tau_square]

lemma bell_complete : bellBasis * bellBasisᴴ = 1 := by
  ext ⟨r,s⟩ ⟨u,v⟩
  fin_cases r <;> fin_cases s <;> fin_cases u <;> fin_cases v <;>
    norm_num [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ,
      bellBasis,bell,pauli,X,Y,Z,Matrix.one_apply,tau_self,tau_square]

lemma bell_ortho : bellBasisᴴ * bellBasis = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,Fin.sum_univ_two,
      bellBasis,bell,pauli,X,Y,Z,Matrix.one_apply,tau_self,tau_square]

lemma bell_start : (bell 1)ᴴ * bell 1 = 1 := by
  ext i j
  cases i; cases j
  norm_num [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
    Fin.sum_univ_two,bell,Matrix.one_apply,tau_self,tau_square]

lemma first_action (A : G) : applyGate A (bell 1) = bell A := by
  ext ⟨r,s⟩ j
  rw [applyGate_val]
  simp [bell,Matrix.one_apply,mul_comm]

/-- `unitCol` is given by `Matrix.of fun x _ => if x=a then 1 else 0`. -/
def unitCol {A : Type} [DecidableEq A] (a : A) : Col A :=
  Matrix.of fun x _ => if x=a then 1 else 0

lemma mul_unitCol {A B : Type} [Fintype A] [DecidableEq A] (M : Matrix B A ℂ)
    (a : A) (u : B) (k : Unit) : (M * unitCol a) u k = M u a := by
  simp [Matrix.mul_apply,unitCol]

lemma bell_coordinate (i : Flag) : bellBasisᴴ * bell (pauli i) = unitCol i := by
  have he : bell (pauli i) = bellBasis * unitCol i := by
    ext u k
    rw [mul_unitCol]
    rfl
  rw [he,← Matrix.mul_assoc,bell_ortho,Matrix.one_mul]

end QuantumLearning.SwitchParity

end

end Papers.quantum_learning_and_measurement
