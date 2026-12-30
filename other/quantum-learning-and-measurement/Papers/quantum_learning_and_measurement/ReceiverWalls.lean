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

public import Papers.quantum_learning_and_measurement.ReceiverMinimum
public import Papers.quantum_learning_and_measurement.ReceiverStoreWest
public import Papers.quantum_learning_and_measurement.ReceiverStoreEast
public import Papers.quantum_learning_and_measurement.ReceiverStoreSouth
public import Papers.quantum_learning_and_measurement.ReceiverStoreNorth
public import Papers.quantum_learning_and_measurement.ReceiverGuardWest
public import Papers.quantum_learning_and_measurement.ReceiverGuardEast
public import Papers.quantum_learning_and_measurement.ReceiverGuardSouth
public import Papers.quantum_learning_and_measurement.ReceiverGuardNorth

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Rigorous minimizer enclosures for both memory models
-/

noncomputable section
namespace QuantumLearning.Receiver

/-- `storeWalls` in rigorous minimizer enclosures for both memory models. -/
def storeWalls : Face → Plane
  | .west => storeWest
  | .east => storeEast
  | .south => storeSouth
  | .north => storeNorth

theorem store_outside (w : Fit)
    (hw : ¬Inside storeFit.center storedRadius w) :
    (storeCeiling:ℝ) < planValue w selected := by
  refine four_faces (P := storeWalls) (Q := fun v => planValue v selected) ?_ ?_ w hw
  · intro b
    cases b
    · exact storeWest_high
    · exact storeEast_high
    · exact storeSouth_high
    · exact storeNorth_high
  · intro b
    cases b
    · exact stored_under storeWest_feasible
    · exact stored_under storeEast_feasible
    · exact stored_under storeSouth_feasible
    · exact stored_under storeNorth_feasible

/-- `guardWalls` in rigorous minimizer enclosures for both memory models. -/
def guardWalls : Face → Plane
  | .west => guardWest
  | .east => guardEast
  | .south => guardSouth
  | .north => guardNorth

theorem guard_outside (w : Fit)
    (hw : ¬Inside protectedFit.center protectedRadius w) :
    (protectedCeiling:ℝ) < fullPrice w := by
  refine four_faces (P := guardWalls) (Q := fullPrice) ?_ ?_ w hw
  · intro b
    cases b
    · exact guardWest_high
    · exact guardEast_high
    · exact guardSouth_high
    · exact guardNorth_high
  · intro b
    cases b
    · exact shielded_under guardWest_feasible
    · exact shielded_under guardEast_feasible
    · exact shielded_under guardSouth_feasible
    · exact shielded_under guardNorth_feasible

theorem stored_minimizer :
    ∃ w, Inside storeFit.center storedRadius w ∧
      ∀ v, planValue w selected ≤ planValue v selected :=
  captured_min (continuous_price selected) stored_radius_pos.le value_at_store store_outside

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
