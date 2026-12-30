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

public import Papers.quantum_learning_and_measurement.LearnBridgeOperationalFacts

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Continuous calibration from physical settings and adaptive observations
-/

open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace QuantumLearning.Control

open Spin Calibration

universe u

variable {a T δ ε : ℝ} {n p q : ℕ} {X : Type*}
variable {U V W : Device.{u} a} {M : X → Device.{u} a}
open Device
variable {D : Device.{u} a → Device.{u} a → ℝ}

/-- `calibrationError` is given by `D (M x) ((M x).averaged hT m)`. -/
def calibrationError (hT : 0 < T) (D : Device.{u} a → Device.{u} a → ℝ)
    (M : X → Device.{u} a) (m : ℕ) (x : X) :=
  D (M x) ((M x).averaged hT m)

/-- `EquivalentConditions` in continuous calibration from physical settings and adaptive
observations. -/
def EquivalentConditions (ha : 0 < a) (hT : 0 < T) (M : X → Device.{u} a)
    (D : Device.{u} a → Device.{u} a → ℝ) (P : Rule.{_, 0} X) :=
  let d := fun x y => D (M x) (M y)
  let e := calibrationError hT D M
  (UniformCalibration P d ↔ Covered d) ∧
    (Covered d ↔ CompactMoments ha T M) ∧
    (CompactMoments ha T M ↔ DyadicSmall e) ∧
    (DyadicSmall e ↔ Calibrates (binary T M) d)

theorem Operational.continuous [Nonempty X] {P : Rule.{_, 0} X}
    (ha : 0 < a) (hT : 0 < T) (h : Operational T D)
    (hp : Includes P (binary T M)) (hr : Regular P) :
    EquivalentConditions ha hT M D P :=
  continuous_control ha hT (h.comparison ha hT.le M)
    (fun m _ x => h.lower (M x) ((M x).averaged hT m))
    (fun m _ x => h.truncation ha hT.le (M x) ((M x).averaged hT m))
    (fun x y => h.symm (M x) (M y)) (fun x y z => h.triangle (M x) (M y) (M z)) hp hr

theorem full_control [Nonempty X] (ha : 0 < a) (hT : 0 < T) (M : X → Device.{u} a) :
    EquivalentConditions ha hT M (fullDist T) (protocols.{_,u} X) :=
  Operational.continuous ha hT (Operational.full ha hT.le)
    (protocol_includes _) (protocol_regular _)

theorem qubit_control [Nonempty X] (ha : 0 < a) (hT : 0 < T) (M : X → Device.{u} a) :
    EquivalentConditions ha hT M (bitDist T) (protocols.{_,u} X) :=
  Operational.continuous ha hT (Operational.bit ha hT.le)
    (protocol_includes _) (protocol_regular _)


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
