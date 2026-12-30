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

public import Papers.quantum_learning_and_measurement.GateTetraMask
public import Papers.quantum_learning_and_measurement.GateTetraSector0
public import Papers.quantum_learning_and_measurement.GateTetraSector1

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A positive total on all 81 input and output indices
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker


theorem sectors : ∀ i j : Space,
    h i j = masked part0 addr0 (· = 0) i j + masked part1 addr1 (· ≠ 0) i j := by
  decide +kernel

theorem integer_pos : (ofInt h).PosSemidef := by
  have he : ofInt h = ofInt (masked part0 addr0 (· = 0)) + ofInt (masked part1 addr1 (· ≠ 0)) := by
    ext i j
    simp only [ofInt,of_apply,sectors,Int.cast_add,Matrix.add_apply]
  rw [he]
  exact (mask_pos part0_positive _ _).add (mask_pos part1_positive _ _)

theorem positive : W.PosSemidef := by
  have he : W = ((Z:ℂ)⁻¹) • ((V:ℂ) • ofInt h + (R:ℂ) • (1 : Mat Space)) := by
    ext i j
    simp only [W,of_apply,w,Int.cast_add,Int.cast_mul,Matrix.smul_apply,smul_eq_mul,
      Matrix.add_apply,ofInt,Matrix.one_apply]
    split <;> simp [div_eq_mul_inv,mul_comm]
  rw [he]
  exact ((integer_pos.smul (by norm_num [V] : (0:ℂ) ≤ V)).add
    (PosSemidef.one.smul (by norm_num [R] : (0:ℂ) ≤ R))).smul
      (by apply inv_nonneg.mpr; norm_num [Z] : (0:ℂ) ≤ (Z:ℂ)⁻¹)

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
