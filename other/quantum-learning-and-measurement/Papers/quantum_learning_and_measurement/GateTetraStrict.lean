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

public import Papers.quantum_learning_and_measurement.GateTetraMargin0
public import Papers.quantum_learning_and_measurement.GateTetraMargin1
public import Papers.quantum_learning_and_measurement.GateTetraMask

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A rational eigenvalue margin for the integer certificate
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker


/-- `margin` is given by `7 * h i j - if i = j then 1 else 0`. -/
def margin (i j : Space) : ℤ := 7 * h i j - if i = j then 1 else 0

theorem margin_sectors : ∀ i j : Space,
    margin i j = masked nudge0 addr0 (· = 0) i j + masked nudge1 addr1 (· ≠ 0) i j := by
  decide +kernel

theorem margin_positive : (ofInt margin).PosSemidef := by
  have he : ofInt margin = ofInt (masked nudge0 addr0 (· = 0)) +
      ofInt (masked nudge1 addr1 (· ≠ 0)) := by
    ext i j
    simp only [ofInt,of_apply,margin_sectors,Int.cast_add,Matrix.add_apply]
  rw [he]
  exact (mask_pos nudge0_positive _ _).add (mask_pos nudge1_positive _ _)

theorem strict_positive : (ofInt h).PosDef := by
  have hh : ofInt h = ((7:ℂ)⁻¹) • (1 + ofInt margin) := by
    ext i j
    simp only [ofInt,of_apply,margin,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,
      Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.one_apply]
    split <;> push_cast <;> ring
  rw [hh]
  exact (PosDef.one.add_posSemidef margin_positive).smul (inv_pos.mpr (by norm_num))

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
