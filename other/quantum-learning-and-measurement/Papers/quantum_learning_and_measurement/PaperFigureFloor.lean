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

public import Papers.quantum_learning_and_measurement.PaperFigureScore

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Checking the lower endpoints over all 12,870 register schedules
-/

noncomputable section
namespace Phase.MemorySchedule.Timing.Figure

open Set Filter Topology
open Phase.MemorySchedule Phase.MemorySchedule.Timing
open scoped BigOperators

theorem lower_tally : countCode 0 8 8 0 =
    ((0x20002000100010002001900080010001b00610042006500fa018a01e803b30537075c
    * 2 ^ 288 + 0xa110a0f067b0192000b0000000000000000000000000000000000000000000000000000)
    * 2 ^ 288 + 0x2184719693246) := by
  decide +kernel

end Phase.MemorySchedule.Timing.Figure

end

end Papers.quantum_learning_and_measurement
