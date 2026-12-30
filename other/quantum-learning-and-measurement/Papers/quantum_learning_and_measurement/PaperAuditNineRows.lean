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

public import Papers.quantum_learning_and_measurement.PaperAuditNineSecant

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Seven rational certificates for the joint cost
-/

noncomputable section
namespace QuantumLearning.Nine

open Finset WordContour


theorem rowLow :
    covers (45/53) 1.439 5 1 ∧ lineCap (45/53) 1.325 1.439 0 0.12 := by
  constructor
  · apply certify (45/53) (28/53) 1.439 5 1 0.67463 <;>
      norm_num [poly,tangent,abs_le]
  · apply slice <;> norm_num

theorem rowMid :
    covers (45/53) 1.757 3.2 1 ∧ lineCap (45/53) 1.287 1.757 0.12 0.284 := by
  constructor
  · apply certify (45/53) (28/53) 1.757 3.2 1 0.65798 <;>
      norm_num [poly,tangent,abs_le]
  · apply slice <;> norm_num

theorem rowNext :
    covers (4/5) 1.68 3.3 0.79 ∧ lineCap (4/5) 1.40625 1.68 0 0.25 := by
  constructor
  · apply certify (4/5) (3/5) 1.68 3.3 0.79 0.71904 <;>
      norm_num [poly,tangent,abs_le]
  · apply slice <;> norm_num

theorem rowTurn :
    covers (4/5) 2.378 2.1 1 ∧ lineCap (4/5) 1.232 2.378 0.25 0.48 := by
  constructor
  · apply certify (4/5) (3/5) 2.378 2.1 1 0.68289 <;>
      norm_num [poly,tangent,abs_le]
  · apply slice <;> norm_num

theorem rowFar :
    covers (48/73) 2.492 4 0.66 ∧ lineCap (48/73) 1.7109375 2.492 0 0.5 := by
  constructor
  · apply certify (48/73) (55/73) 2.492 4 0.66 0.8281 <;>
      norm_num [poly,tangent,abs_le]
  · apply slice <;> norm_num

theorem rowEnd :
    covers (8/17) 3.481 6 0.45 ∧ lineCap (8/17) 2.390625 3.481 0 0.5 := by
  constructor
  · apply certify (8/17) (15/17) 3.481 6 0.45 0.91668 <;>
      norm_num [poly,tangent,abs_le]
  · apply slice <;> norm_num

theorem rowTail :
    covers (8/17) 8.262 2 1 := by
  apply certify (8/17) (15/17) 8.262 2 1 0.83581 <;>
      norm_num [poly,tangent,abs_le]

end QuantumLearning.Nine
end

end Papers.quantum_learning_and_measurement
