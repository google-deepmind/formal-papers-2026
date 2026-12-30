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

public import Papers.quantum_learning_and_measurement.LearnBridgeTrajectoryLaw
public import Papers.quantum_learning_and_measurement.LearnBridgeMeshEquivalence

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Adaptive settings, common randomization and history-specific trajectory laws
-/

open MeasureTheory Finset Filter ProbabilityTheory
open scoped Topology ENNReal
noncomputable section
namespace QuantumLearning.Calibration

universe u v w
variable {X : Type u} {H : Type v} {Y : Type w} [MeasurableSpace H] [MeasurableSpace Y]
  {μ : X → Measure H}

/-- Protocol in adaptive settings, common randomization and history-specific trajectory laws. -/
inductive Protocol (X : Type u) : {H : Type} → [MeasurableSpace H] → (X → Measure H) → Prop
  | start {H : Type} [MeasurableSpace H] (ν : Measure H) [IsProbabilityMeasure ν] :
      Protocol X (fun _ => ν)
  | finite {H : Type} [MeasurableSpace H] [Finite H] [MeasurableSingletonClass H]
      (ν : X → Measure H) [∀ x, IsProbabilityMeasure (ν x)] : Protocol X ν
  | random {H Y : Type} [MeasurableSpace H] [MeasurableSpace Y] {ν : X → Measure H}
      (old : Protocol X ν) (K : Kernel H Y) [IsMarkovKernel K] :
      Protocol X (fun x => K ∘ₘ ν x)
  | trial {H Y : Type} [MeasurableSpace H] [MeasurableSpace Y] {ν : X → Measure H}
      (old : Protocol X ν) (K : X → Kernel H Y) [∀ x, IsMarkovKernel (K x)]
      (conditional : ∀ t, TrajectoryLaw.{u,0,w} (fun x => K x t)) :
      Protocol X (fun x => K x ∘ₘ ν x)

/-- `protocols` is given by `fun {_} [_] ν => Protocol.{u,w} X ν`. -/
def protocols (X : Type u) : Rule.{u,0} X := fun {_} [_] ν => Protocol.{u,w} X ν

theorem protocol_regular (X : Type u) : Regular (protocols.{u,w} X) := by
  intro H _ ν h
  change Protocol.{u,w} X ν at h
  induction h with
  | start ν => exact Adaptive.single (Dominated.common _)
  | finite ν => exact Adaptive.single Dominated.finite
  | random old K ih => exact ih.next (fun _ => K) (fun t => Dominated.common _)
  | trial old K hc ih => exact ih.next K (fun t => (hc t).dominated)

theorem protocol_includes {S : Type*} (p : S → X → Set.Icc (0 : ℝ) 1) :
    Includes (protocols.{u,w} X) p :=
  fun _ _ _ => Protocol.finite _

theorem regular_of_protocols {P : Rule.{u, 0} X}
    (h : ∀ {Y : Type} [MeasurableSpace Y] {ν : X → Measure Y},
      P ν → Protocol.{u, w} X ν) : Regular P :=
  by
    intro Y _ ν hν
    exact (protocol_regular.{u,w} X) (h hν)


end QuantumLearning.Calibration
end

end Papers.quantum_learning_and_measurement
