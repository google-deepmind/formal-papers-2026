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
# Uniform error needed to absorb the signal in the drift model
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift.Cutoff

open Set Filter Topology
open scoped RealInnerProductSpace Real


/-- `fitDrift` has type `FitData` in uniform error needed to absorb the signal in the drift model.
-/
def fitDrift : FitData := ⟨drift,
    ⟨⟨-0x64d49d64f57a7ef0b54d60fe38d82a789a34585e3e807351ceff4114bf7d00,
    0xf816da2aa1af3fc0f9ee33d60e0abe9babff865621e8873eee3502acd0e80⟩,
    ⟨9716425086274843128258624433789831704352176813803450397878713682000000,
    3225480389075874406865463015482210946194541887671877839600427968000000⟩,
    ⟨0,
    0⟩,
    ⟨0,
    0⟩⟩,
    666649999999997260070900000002815274684252160027,
    21913691369844815021768394649093886284223514087126328712360459430223649⟩

/-- `idsDrift` is given by
`[(0,2487499999999994888192),(201,4999999999999989725009),(400,2512499999999994836817)]`. -/
def idsDrift : List (ℕ × ℕ) := [(0,2487499999999994888192),(201,4999999999999989725009),(400,
    2512499999999994836817)]

theorem boundDrift : Thresholds drift 12157093131954391 12157093131954392 := by
  exact verified fitDrift idsDrift (by decide +kernel)

end QuantumLearning.Receiver.Decision.Drift.Cutoff


end

end Papers.quantum_learning_and_measurement
