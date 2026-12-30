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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionCutoffVerify

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform error needed to absorb the signal in the offset model
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift.Cutoff

open Set Filter Topology
open scoped RealInnerProductSpace Real


/-- `fitOffset` is given by
`⟨offset,⟨⟨-267202151191556458571000000,41091752373905823321000000⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩,1,
    3071418123985085517813200⟩`.
-/
def fitOffset : FitData := ⟨offset,⟨⟨-267202151191556458571000000,41091752373905823321000000⟩,⟨0,0⟩,
    ⟨0,0⟩,⟨0,0⟩⟩,1,3071418123985085517813200⟩

/-- `idsOffset` is given by `[(0,5000000000000000000000),(400,5000000000000000000000)]`. -/
def idsOffset : List (ℕ × ℕ) := [(0,5000000000000000000000),(400,5000000000000000000000)]

theorem boundOffset : Thresholds offset 1135928586452451496 1135928586452451497 := by
  exact verified fitOffset idsOffset (by decide +kernel)

end QuantumLearning.Receiver.Decision.Drift.Cutoff


end

end Papers.quantum_learning_and_measurement
