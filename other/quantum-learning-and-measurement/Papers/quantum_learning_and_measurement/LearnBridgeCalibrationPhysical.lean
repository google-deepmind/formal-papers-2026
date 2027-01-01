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

public import Papers.quantum_learning_and_measurement.LearnBridgeDetectorDistance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The five calibration conditions for finite coherent control and arbitrary record spaces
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

open ProbabilityTheory ProductTest Readout
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {μ : X → Measure Ω}

/-- Interactive in the five calibration conditions for finite coherent control and arbitrary
record spaces. -/
inductive Interactive (T : ℝ) (M : X → Device.{u} a) :
    {Y : Type} → [MeasurableSpace Y] → (X → Measure Y) → Prop
  | start {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] :
      Interactive T M (fun _ => ν)
  | spins (m n : ℕ) (tests : Fin m → Bit T) :
      Interactive T M (fun x => record (sample (vector (binary T M) tests x) n))
  | observe {Y : Type} [MeasurableSpace Y] {ν : X → Measure Y} (h : Observed T M ν) :
      Interactive T M ν
  | randomize {H Y : Type} [MeasurableSpace H] [MeasurableSpace Y]
      {ν : X → Measure H} (old : Interactive T M ν)
      (K : Kernel H Y) [IsMarkovKernel K] :
      Interactive T M (fun x => K ∘ₘ ν x)
  | adaptive {H Y : Type} [MeasurableSpace H] [MeasurableSpace Y]
      {ν : X → Measure H} (old : Interactive T M ν)
      (K : X → Kernel H Y) [∀ x, IsMarkovKernel (K x)]
      (h : ∀ t, Observed T M (fun x => K x t)) :
      Interactive T M (fun x => K x ∘ₘ ν x)

/-- `experiments` is given by `fun {_} [_] ν => Interactive T M ν`. -/
def experiments (T : ℝ) (M : X → Device.{u} a) : Rule.{_,0} X :=
  fun {_} [_] ν => Interactive T M ν

theorem experiments_regular (ha : 0 < a) (hT : 0 ≤ T) (M : X → Device.{u} a) :
    Regular (experiments T M) := by
  intro H _ ν h
  change Interactive T M ν at h
  induction h with
  | start ν => exact Adaptive.single (Calibration.Dominated.common _)
  | spins m n tests => exact Adaptive.single Calibration.Dominated.finite
  | observe h => exact Adaptive.single (h.regular ha hT)
  | randomize old K ih => exact ih.next (fun _ => K) (fun t => Calibration.Dominated.common _)
  | adaptive old K hc ih => exact ih.next K (fun t => (hc t).regular ha hT)

theorem experiments_include (T : ℝ) (M : X → Device.{u} a) :
    Includes (experiments T M) (binary T M) :=
  fun m n tests => Interactive.spins m n tests

theorem continuous [Nonempty X] (ha : 0 < a) (hT : 0 < T) (M : X → Device.{u} a) :
    EquivalentConditions ha hT M (metric T) (experiments T M) :=
  Operational.continuous ha hT (metric_operational ha hT.le)
    (experiments_include T M) (experiments_regular ha hT.le M)


end Policy
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
