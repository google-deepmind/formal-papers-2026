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

public import Papers.quantum_learning_and_measurement.ParityGatePlates

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Hermiticity and normalization of the ordered measurement
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
    InnerProductSpace

lemma observable_left (i : Logical) : observable i leftKey =
    τ * ((if i = leftKey then 1 else 0) - (if i = rightKey then 1 else 0)) := by
  rw [← mul_unitCol observable leftKey i (),axis_left]
  rfl
lemma observable_right (i : Logical) : observable i rightKey =
    -(τ * ((if i = leftKey then 1 else 0) + (if i = rightKey then 1 else 0))) := by
  rw [← mul_unitCol observable rightKey i (),axis_right]
  rfl
lemma observable_other (i j : Logical) (hl : j ≠ leftKey) (hr : j ≠ rightKey) :
    observable i j = (bitSign (dark j):ℂ) * (if i = j then 1 else 0) := by
  rw [← mul_unitCol observable j i (),axis_other j hl hr]
  rfl

lemma observable_hermitian : observableᴴ = observable := by
  have hk : leftKey ≠ rightKey := by decide
  ext i j
  rw [Matrix.conjTranspose_apply]
  by_cases hl : i = leftKey
  · subst i
    by_cases hg : j = leftKey
    · subst j
      simp [observable_left,hk]
    by_cases hd : j = rightKey
    · subst j
      simp [observable_left,observable_right,hk,Ne.symm hk]
    rw [observable_left,observable_other _ _ hg hd]
    simp [hg,hd,Ne.symm hg]
  by_cases hr : i = rightKey
  · subst i
    by_cases hg : j = leftKey
    · subst j
      simp [observable_left,observable_right,hk,Ne.symm hk]
    by_cases hd : j = rightKey
    · subst j
      simp [observable_right,Ne.symm hk]
    rw [observable_right,observable_other _ _ hg hd]
    simp [hg,hd,Ne.symm hd]
  rw [observable_other _ _ hl hr]
  by_cases hg : j = leftKey
  · subst j
    rw [observable_left]
    simp [hl,hr,Ne.symm hl]
  by_cases hd : j = rightKey
  · subst j
    rw [observable_right]
    simp [hl,hr,Ne.symm hr]
  rw [observable_other _ _ hg hd]
  by_cases he : i = j
  · subst j
    simp
  simp [he,Ne.symm he]

/-- `signedMeter` is given by `decoder * observable * decoderᴴ`. -/
def signedMeter := decoder * observable * decoderᴴ

lemma meter_hermitian : signedMeterᴴ = signedMeter := by
  simp only [signedMeter,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    observable_hermitian,Matrix.mul_assoc]

lemma meter_iso : signedMeterᴴ * signedMeter = 1 := by
  rw [meter_hermitian]
  simp only [signedMeter,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc decoderᴴ decoder,decoder_unit,Matrix.one_mul,
    ← Matrix.mul_assoc observable observable,observable_square,Matrix.one_mul,decoder_complete]
end QuantumLearning.SwitchParity

end

end Papers.quantum_learning_and_measurement
