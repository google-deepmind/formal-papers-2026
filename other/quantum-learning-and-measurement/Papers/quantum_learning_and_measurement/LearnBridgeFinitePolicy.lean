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

public import Papers.quantum_learning_and_measurement.LearnBridgePolicyDistance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# No shared bound on the accessible dimension is required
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

namespace Policy

variable {P : Set Trial}

/-- `finite` is given by `{S | FiniteDimensional ℂ S.H}`. -/
def finite : Set Trial := {S | FiniteDimensional ℂ S.H}

theorem rack_dimension {l r : ℝ} (L : Plan l r) (imag : Bool) :
    FiniteDimensional ℂ (L.purify imag).H := by
  induction L with
  | finish _ =>
    change FiniteDimensional ℂ ℂ
    infer_instance
  | step _ _ _ _ _ tail ih =>
    change FiniteDimensional ℂ (Q (tail.purify imag).H)
    infer_instance

theorem finite_includes (T : ℝ) : SpinComplete T finite :=
  fun L imag => rack_dimension L imag

/-- `metric` is given by `distinguish T finite U V`. -/
def metric (T : ℝ) (U V : Device.{u} a) := distinguish T finite U V

theorem metric_operational (ha : 0 < a) (hT : 0 ≤ T) :
    Operational T (a := a) (metric.{u} T) :=
  operational ha hT (finite_includes T)

theorem metric_inverse (ha : 0 < a) (hT : 0 < T) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ U V : Device.{u} a, bitDist T U V ≤ δ →
      bitDist T U V ≤ metric T U V ∧ metric T U V ≤ modulus δ := by
  filter_upwards [uniform_inverse.{u} ha hT] with δ h
  intro U V hb
  have hh := metric_operational.{u} ha hT.le
  exact ⟨hh.lower U V,h U V _ hb (hh.truncation ha hT.le U V)⟩

theorem metric_zero (ha : 0 < a) (hT : 0 < T) :
    metric T U V = 0 ↔ bitDist T U V = 0 :=
  (metric_operational ha hT.le).zero ha hT


end Policy
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
