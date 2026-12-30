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

public import Papers.quantum_learning_and_measurement.ParityGateBell

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Changing between the physical and the Bell coordinates of a flagged output
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
    InnerProductSpace

/-- Abbreviation for `Flag × Flag`. -/
abbrev Logical := Flag × Flag
/-- `decoder` is given by `Matrix.of fun x i => bellBasis (x.1,x.2.1) i.1 * (1:Mat Flag) x.2.2
i.2`. -/
def decoder : Matrix Joint Logical ℂ :=
  Matrix.of fun x i => bellBasis (x.1,x.2.1) i.1 * (1:Mat Flag) x.2.2 i.2

lemma decoder_unit : decoderᴴ*decoder = 1 := by
  ext ⟨i,k⟩ ⟨j,l⟩
  have h : (bellBasisᴴ*bellBasis) i j = (1:Mat Flag) i j := by rw [bell_ortho]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type] at h
  by_cases he : k=l
  · subst l
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,decoder,
      Matrix.one_apply] using h
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,decoder,
    Matrix.one_apply,he,Ne.symm he]

lemma decoder_complete : decoder*decoderᴴ = 1 := by
  ext ⟨i,a,k⟩ ⟨j,b,l⟩
  have h : (bellBasis*bellBasisᴴ) (i,a) (j,b) = (1:Mat Port) (i,a) (j,b) := by
    rw [bell_complete]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply] at h
  by_cases he : k=l
  · subst l
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,decoder,
      Matrix.one_apply] using h
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,decoder,
    Matrix.one_apply,he]

/-- `payload` is given by `Matrix.of fun i _ => τ*A i.1 i.2.1 * (1:Mat Flag) i.2.2 f`. -/
def payload (A : G) (f : Flag) : Col Joint :=
  Matrix.of fun i _ => τ*A i.1 i.2.1 * (1:Mat Flag) i.2.2 f

lemma decoder_col (i f : Flag) :
    decoder * unitCol (i,f) = payload (pauli i) f := by
  ext x j
  rw [mul_unitCol]
  rfl

lemma payload_gate (A B : G) (f : Flag) :
    applyGate B (payload A f) = payload (B*A) f := by
  ext ⟨i,j,k⟩ l
  rw [applyGate_val]
  simp only [payload,Matrix.of_apply,Matrix.mul_apply,Fin.sum_univ_two]
  ring

lemma payload_negative (A : G) (f : Flag) : payload (-A) f = -payload A f := by
  ext i j
  simp [payload]

end QuantumLearning.SwitchParity

end

end Papers.quantum_learning_and_measurement
