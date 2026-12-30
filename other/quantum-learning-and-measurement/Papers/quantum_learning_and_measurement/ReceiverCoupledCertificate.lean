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

public import Papers.quantum_learning_and_measurement.ReceiverCoupledProof

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The five enclosures for all 600 weighted samples
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust



/-- `rows` is given by `[ ⟨46, 199668837, 199668842, 613921706⟩, ⟨38, 76303406, 76303409,
188215757⟩, ⟨33, 15479077, 15479081, 2829514⟩, ⟨37, 73858172, 73858175, 186701817⟩, ⟨46,
202666015, 202666020, 612790352⟩]`. -/
def rows : List Row := [
  ⟨46, 199668837, 199668842, 613921706⟩,
  ⟨38, 76303406, 76303409, 188215757⟩,
  ⟨33, 15479077, 15479081, 2829514⟩,
  ⟨37, 73858172, 73858175, 186701817⟩,
  ⟨46, 202666015, 202666020, 612790352⟩]

/-- `groups` is given by `[storeTable.take 46, (storeTable.drop 46).take 38, (storeTable.drop
84).take 33, (storeTable.drop 117).take 37, storeTable.drop 154]`. -/
def groups : List (List Cell) :=
  [storeTable.take 46, (storeTable.drop 46).take 38, (storeTable.drop 84).take 33,
    (storeTable.drop 117).take 37, storeTable.drop 154]

theorem groups_valid : check rows groups = true := by decide +kernel

theorem groups_match : groups.map (List.map Cell.data) = selected := by
  apply same_groups
  · rw [selected_inputs,← List.map_flatten]
    decide +kernel
  · rw [selected_lengths]
    decide +kernel

theorem certified {w : Fit} (hw : Window storeFit.center storedRadius w) :
    List.Forall₂ (Envelope w) rows selected := by
  rw [← groups_match]
  exact all_rows hw groups_valid

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
