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

public import Papers.quantum_learning_and_measurement.ParityGateAccuracy

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Numerical enclosures for the best score at forty and two hundred pairs
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
    InnerProductSpace

lemma price_bounds :
    853553390593273762/10^18 ≤ b ∧ b ≤ 853553390593273763/10^18 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hp := Real.sqrt_nonneg 2
  unfold b
  constructor <;> nlinarith only [h,hp]

theorem forty :
    50088755991114/10^14 < ceiling 40 ∧ ceiling 40 < 50088755991115/10^14 := by
  obtain ⟨l,h⟩ := price_bounds
  unfold ceiling
  constructor
  · apply lt_of_lt_of_le (b:=(1+(853553390593273762/10^18)^40)/2) (by norm_num)
    exact div_le_div_of_nonneg_right (add_le_add_right
      (pow_le_pow_left₀ (by norm_num) l 40) 1) (by norm_num)
  apply lt_of_le_of_lt (b:=(1+(853553390593273763/10^18)^40)/2) _ (by norm_num)
  exact div_le_div_of_nonneg_right (add_le_add_right
    (pow_le_pow_left₀ price_pos.le h 40) 1) (by norm_num)

theorem two_hundred : ceiling 200 - 1/2 < 9/10^15 := by
  have hu : b ≤ 853554/10^6 := price_bounds.2.trans (by norm_num)
  have h := pow_le_pow_left₀ price_pos.le hu 200
  rw [ceiling,show ∀ t : ℝ, (1+t)/2 - 1/2 = t/2 by intro t; ring]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right h (by norm_num)) (by norm_num)

end QuantumLearning.SwitchParity

end

end Papers.quantum_learning_and_measurement
