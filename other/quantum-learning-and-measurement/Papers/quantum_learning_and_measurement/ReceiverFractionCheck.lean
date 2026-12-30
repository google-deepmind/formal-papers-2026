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

public import Papers.quantum_learning_and_measurement.ReceiverCorrected
public import Papers.quantum_learning_and_measurement.ReceiverDual
public import Papers.quantum_learning_and_measurement.ReceiverScale

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Integer comparisons for the three protected precision endpoints
-/

noncomputable section
namespace QuantumLearning.Receiver

/-- `units17` is given by `100000000000000000`. -/
def units17 : ℕ := 100000000000000000
/-- `left17` is given by `197843810502303`. -/
def left17 : ℕ := 197843810502303
/-- `right17` is given by `197843810502304`. -/
def right17 : ℕ := 197843810502304
/-- `cut17` is given by `197450153181512`. -/
def cut17 : ℕ := 197450153181512


theorem protected_left_check :
    (left17*highScale)^2*(controlScale^2*totalCost controlScale correctedEntries) ≤
      (correctedSignal^2*(scaledCost controlScale)^200)*units17^2 := by decide +kernel

theorem protected_right_check :
    protectedCeiling*units17^2 ≤ (right17*lowScale)^2 := by decide +kernel

theorem protected_cut_check :
    cutCeiling*units17^2 ≤ (cut17*lowScale)^2 := by decide +kernel

theorem protected_gap_check : cut17 < left17 := by decide +kernel

theorem units17_pos : 0 < units17 := by decide +kernel

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
