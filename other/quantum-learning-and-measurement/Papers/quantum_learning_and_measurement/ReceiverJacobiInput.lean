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

public import Papers.quantum_learning_and_measurement.ReceiverLimitWorst

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An alternative Earth contribution and its common offset
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust.Jacobi



/-- `bias` is given by `⟨290906383860449100000000000,46357795557935731000000000⟩`. -/
def bias : Point := ⟨290906383860449100000000000,46357795557935731000000000⟩
/-- `common` is given by `(bias.x / 1200, bias.y / 1200)`. -/
def common : Fit := (bias.x / 1200, bias.y / 1200)
/-- `countScale` is given by `10^15`. -/
def countScale : ℤ := 10^15

/-- Fields of `Mark` for an alternative Earth contribution and its common offset: `x`, `d`, `r`,
`l`, `u`. -/
structure Mark where
  /-- `Mark.x` has type `Point`. -/
  x : Point
  /-- `Mark.d` has type `Point`. -/
  d : Point
  /-- `Mark.r` has type `ℕ`. -/
  r : ℕ
  /-- `Mark.l` has type `ℤ`. -/
  l : ℤ
  /-- `Mark.u` has type `ℤ`. -/
  u : ℤ

/-- `Mark.err` is given by `⟨1200*t.d.x - bias.x, 1200*t.d.y - bias.y⟩`. -/
def Mark.err (t : Mark) : Point :=
  ⟨1200*t.d.x - bias.x, 1200*t.d.y - bias.y⟩

/-- `Mark.change` is given by `(t.err.x / 1200,t.err.y / 1200)`. -/
def Mark.change (t : Mark) : Fit := (t.err.x / 1200,t.err.y / 1200)
/-- `Mark.pos` is given by `t.err.dot t.x - t.err.dot storeFit`. -/
def Mark.pos (t : Mark) := t.err.dot t.x - t.err.dot storeFit
/-- `Mark.width` is given by `(|t.err.x|+|t.err.y|)*storedRadius`. -/
def Mark.width (t : Mark) := (|t.err.x|+|t.err.y|)*storedRadius
/-- `Mark.a` is given by `(t.r-(pad:ℤ))*lowScale`. -/
def Mark.a (t : Mark) : ℤ := (t.r-(pad:ℤ))*lowScale
/-- `Mark.b` is given by `(t.r+(pad:ℤ))*highScale`. -/
def Mark.b (t : Mark) : ℤ := (t.r+(pad:ℤ))*highScale

/-- `Mark.support` has type `Bool` in an alternative Earth contribution and its common offset. -/
def Mark.support (t : Mark) : Bool :=
  covered ⟨0,0,0,0⟩ t.x t.r && decide (pad < t.r) &&
  decide (t.l*t.a ≤ countScale*(t.pos-t.width)) &&
  decide (t.l*t.b ≤ countScale*(t.pos-t.width)) &&
  decide (countScale*(t.pos+t.width) ≤ t.u*t.a) &&
  decide (countScale*(t.pos+t.width) ≤ t.u*t.b)

/-- `Mark.close` is given by `decide (1200^2*t.d.power*(10^9)^2 < (928978*lowScale)^2) && decide
(t.err.power*(10^10)^2 < (224267*lowScale)^2)`. -/
def Mark.close (t : Mark) : Bool :=
  decide (1200^2*t.d.power*(10^9)^2 < (928978*lowScale)^2) &&
  decide (t.err.power*(10^10)^2 < (224267*lowScale)^2)

/-- `Mark.wide` is given by `decide ((928977*highScale)^2 < 1200^2*t.d.power*(10^9)^2)`. -/
def Mark.wide (t : Mark) : Bool :=
  decide ((928977*highScale)^2 < 1200^2*t.d.power*(10^9)^2)
/-- `Mark.high` is given by `decide ((224266*highScale)^2 < t.err.power*(10^10)^2)`. -/
def Mark.high (t : Mark) : Bool :=
  decide ((224266*highScale)^2 < t.err.power*(10^10)^2)

theorem changed_sample (t : Mark) :
    perturbed t.x common t.change = ((t.x.x:ℝ)+t.d.x,(t.x.y:ℝ)+t.d.y) := by
  simp only [perturbed,common,Mark.change,Mark.err,Prod.mk.injEq]
  push_cast
  constructor <;> ring

theorem scale_value : (countScale:ℝ) = 10^15 := by norm_num [countScale]

end QuantumLearning.Receiver.Robust.Jacobi


end

end Papers.quantum_learning_and_measurement
