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

public import Papers.quantum_learning_and_measurement.ReceiverStabilityBudget
public import Papers.quantum_learning_and_measurement.ReceiverStabilityCeiling

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The coefficients for the five chosen block lengths and the one-readout cost
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust


/-- `errorRate` is given by `298463/10^6`. -/
def errorRate : ℝ := 298463/10^6
/-- `kept` is given by `low - errorRate * δ`. -/
def kept (δ : ℝ) := low - errorRate * δ
/-- `tolerance` is given by `1/10000`. -/
def tolerance : ℝ := 1/10000

theorem errorRate_pos : 0 < errorRate := by norm_num [errorRate]

theorem budget_five : budget [46,38,33,37,46] < (200*errorRate)^2 := by
  norm_num [budget,visibility,errorRate]

theorem tolerance_pos : 0 < tolerance := by norm_num [tolerance]

theorem residual_pos : 0 < kept tolerance := by norm_num [kept,low,tolerance,errorRate]

theorem nominal_comparison :
    433183/100000 * (penalty*oneRate tolerance)^2 < (kept tolerance)^2 := by
  norm_num [penalty,limit,oneRate,tolerance,visibility,high,kept,low,errorRate]

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
