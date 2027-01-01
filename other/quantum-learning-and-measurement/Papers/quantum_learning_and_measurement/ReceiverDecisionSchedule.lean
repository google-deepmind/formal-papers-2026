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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionAdaptive
public import Papers.quantum_learning_and_measurement.ReceiverDecisionActual

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Physical field comparison using a single schedule at the 600 exposures
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology

universe v
/-- `physicalPhase` is given by `∑ i, frequency (mass/2) diameter reduced (u i) (fieldAt (mass/2)
diameter reduced seconds i x) * seconds i`. -/
def physicalPhase (u : Index → ℂ) (x : Tape Index) :=
  ∑ i, frequency (mass/2) diameter reduced (u i)
    (fieldAt (mass/2) diameter reduced seconds i x) * seconds i

theorem schedule_phase (u : Index → ℂ) (x : Tape Index) :
    physicalPhase u x = phaseSum u x :=
  Finset.sum_congr rfl (fun i _ => pulse_phase i (u i) (scale_pos i) x)

theorem signal_only (u : Index → ℂ) :
    (∑ i, frequency (mass/2) diameter reduced (u i) (sampled i) * seconds i) =
      phaseSum u earth := by
  simp only [← incident]
  exact schedule_phase _ _

theorem admissible_train {u : Index → ℂ} (hu : ∀ i, ‖u i‖ ≤ 1) :
    Run (Tape Index) Qubit (fun x => rotated (physicalPhase u x)) (fun x y => ‖x-y‖) := by
  simp only [schedule_phase]
  exact physical_train (fun i => (seconds_pos i).le) scale_pos hu

/-- `observe` is given by `experiment (admissible_train hu) (implement M)`. -/
def observe {B : Type v} [Fintype B] {u : Index → ℂ}
    (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout B) :=
  experiment (admissible_train hu) (implement M)

theorem observe_law {B : Type v} [Fintype B] {u : Index → ℂ}
    (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout B) :
    (observe hu M).law = (tideReading hu M).law := by
  funext x
  change outcome (implement M) (rotated (physicalPhase u x)) =
    outcome (implement M) (rotated (phaseSum u x))
  rw [schedule_phase]

theorem scheduled_decisions (N : Submodule ℝ (Tape Index)) :
    ∃ (u : Index → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1),
      (∀ x ∈ N, physicalPhase u x = 0) ∧ physicalPhase u earth = separation earth N ∧
      ∀ (B : Type v) [Fintype B] (G : Set (Pair B)), Convex ℝ G → IsClosed G →
        (adaptive.{0,v} earth N G ↔ ∃ M : Readout B, meets (observe hu M) earth N G) ∧
        (adaptive.{0,v} earth N G ↔
          ∃ p ∈ G, Valid p ∧ Real.cos (separation earth N) ≤ affinity p.1 p.2) := by
  obtain ⟨u,hu,hn,he,h⟩ := adaptive_schedule.{v} earth N
  refine ⟨u,hu,fun x hx => (schedule_phase u x).trans (hn x hx),
    (schedule_phase u earth).trans he,fun B _ G hc hg => ?_⟩
  rw [(show (∃ M : Readout B, meets (observe hu M) earth N G) ↔
    ∃ M : Readout B, meets (tideReading hu M) earth N G from by simp only [meets,observe_law])]
  exact h B G hc hg

end QuantumLearning.Receiver.Decision.Confined


end

end Papers.quantum_learning_and_measurement
