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
# Uniform error needed to absorb the signal in the foreground model
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift.Cutoff

open Set Filter Topology
open scoped RealInnerProductSpace Real


/-- `fitForeground` has type `FitData` in uniform error needed to absorb the signal in the
foreground model. -/
def fitForeground : FitData := ⟨foreground,⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,
    ⟨-19460402262842958239510264739936411021308617154772492826224747,
    -105127716837268341891144021859633778079185513002403266484950000⟩⟩,
    783097126843848095472996303600295290361938201196863284386308524747,
    213061169729779872594982984662618477035549795930115167265581187032689569727548941638301972408⟩

/-- `idsForeground` is given by
`[(0,5308028513768460779520),(144,2088293108850245089166),(145,2603678377384160267772)]`. -/
def idsForeground : List (ℕ × ℕ) := [(0,5308028513768460779520),(144,2088293108850245089166),(145,
    2603678377384160267772)]

theorem boundForeground : Thresholds foreground 100623811269651780983 100623811269651780984 := by
  exact verified fitForeground idsForeground (by decide +kernel)

end QuantumLearning.Receiver.Decision.Drift.Cutoff


end

end Papers.quantum_learning_and_measurement
