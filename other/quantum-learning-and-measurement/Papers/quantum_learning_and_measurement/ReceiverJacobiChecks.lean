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

public import Papers.quantum_learning_and_measurement.ReceiverJacobiData

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Integer tests for the change of waveform and its projection
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust.Jacobi



/-- `marks` is given by `frames.flatMap Frame.list`. -/
def marks := frames.flatMap Frame.list

/-- `centered` is given by `decide ((fs.map fun f => f.a.d.x + 4*f.b.d.x + f.c.d.x).sum = bias.x)
&& decide ((fs.map fun f => f.a.d.y + 4*f.b.d.y + f.c.d.y).sum = bias.y)`. -/
def centered (fs : List Frame) : Bool :=
  decide ((fs.map fun f => f.a.d.x + 4*f.b.d.x + f.c.d.x).sum = bias.x) &&
  decide ((fs.map fun f => f.a.d.y + 4*f.b.d.y + f.c.d.y).sum = bias.y)

/-- `shared` in integer tests for the change of waveform and its projection. -/
def shared : List Frame → Bool
  | [] => true
  | [_] => true
  | f::g::fs => decide (f.c.x = g.a.x) && decide (f.c.d = g.a.d) && shared (g::fs)

theorem window_ok : acceptedAll limits split = true := by decide +kernel
theorem close_all : marks.all Mark.close = true := by decide +kernel
theorem wide_some : marks.any Mark.wide = true := by decide +kernel
theorem high_some : marks.any Mark.high = true := by decide +kernel
theorem shared_all : shared frames = true := by decide +kernel
theorem centered_all : centered frames = true := by decide +kernel

end QuantumLearning.Receiver.Robust.Jacobi


end

end Papers.quantum_learning_and_measurement
