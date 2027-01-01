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

public import Papers.quantum_learning_and_measurement.ReceiverLimitVariance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The example uses one vector at each distinct time
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust



/-- `Nsig` is given by `2962752324549067799734003421450723343886419210711818000000`. -/
def Nsig : ℕ := 2962752324549067799734003421450723343886419210711818000000
/-- `signedPower` is given by `258482990913201581894420882182188931312725950584671697862340500`.
-/
def signedPower : ℤ := 258482990913201581894420882182188931312725950584671697862340500

/-- `positive` is given by `decide (92 ≤ t ∧ t ≤ 308)`. -/
def positive (t : ℕ) : Bool := decide (92 ≤ t ∧ t ≤ 308)

/-- `makePulse` has type `Pulse` in the example uses one vector at each distinct time. -/
def makePulse (i : ℕ) (input : Cell × Panel) : Pulse :=
  let (e,v) := input
  ⟨⟨e.data.a,v.a,positive (2*i),e.rad.a⟩,
    ⟨e.data.b,v.b,positive (2*i+1),e.rad.b⟩,
    ⟨e.data.c,v.c,positive (2*i+2),e.rad.c⟩⟩

/-- `points` is given by `List.zipWith makePulse (List.range 200) (storeTable.zip singleVectors)`.
-/
def points := List.zipWith makePulse (List.range 200) (storeTable.zip singleVectors)

/-- `parts` is given by `[points.take 46, (points.drop 46).take 38, (points.drop 84).take 33,
(points.drop 117).take 37, points.drop 154]`. -/
def parts := [points.take 46, (points.drop 46).take 38, (points.drop 84).take 33,
  (points.drop 117).take 37, points.drop 154]

/-- `tied` in the example uses one vector at each distinct time. -/
def tied : List Pulse → Bool
  | [] => true
  | [_] => true
  | p::q::ps =>
    decide (p.c.x = q.a.x) && decide (p.c.z = q.a.z) && decide (p.c.up = q.a.up) && tied (q::ps)

theorem point_ticks : points.length = 200 := by decide +kernel
theorem point_valid : points.all Pulse.valid = true := by decide +kernel
theorem point_tied : tied points = true := by decide +kernel
theorem point_centered : centered (points.map Pulse.entry) Nsig = true := by decide +kernel
theorem point_mass : sumMass points = signedPower := by decide +kernel
theorem point_count : counted rows parts = true := by decide +kernel
theorem point_old : points.map Pulse.base = template := by decide +kernel
theorem point_boundaries : parts.map List.length = [46,38,33,37,46] := by decide +kernel

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
