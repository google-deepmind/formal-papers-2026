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

public import Papers.quantum_learning_and_measurement.ReceiverSkyCrossing

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Crossings on a given pass with and without the incident tide
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Tidal.Flow QuantumLearning.Tidal.Flow.Timing

/-- The contact rule assigns the two Kerr paths at the end of the
exposure. It is an intervention in this model, not a collision solver. -/
def withWave (p : Uniform.Run) (r : ℝ) := crossed (p.meets r) beta

/-- Identical initial positions, zero relative velocity and absent wave. -/
def withoutWave (r : ℝ) := crossed (reference r) beta

/-- The comparison tracks the same position in both experiments. -/
def gained (p : Uniform.Run) (r : ℝ) := withWave p r \ withoutWave r

/-- The reverse change has a different sign in the mass budget. -/
def lost (p : Uniform.Run) (r : ℝ) := withoutWave r \ withWave p r

/-- Timing and fate for a newly captured pair through the compared pass.
The clocks start at the interaction event and measure proper days. -/
theorem capture_on_pass (p : Uniform.Run) {r : ℝ} {z : ℂ} (hz : z ∈ gained p r) :
    r < ‖z‖ ∧ ‖p.endpoint z‖ ≤ r ∧
    (∃ t ∈ Ioc 0 p.T, ‖p.track z t‖ = r ∧ ∀ s ∈ Ico 0 t, r < ‖p.track z s‖) ∧
    TimedCrossing (daughter beta) ∧ TimedCrossing (daughter (-beta)) ∧
    TimedReturn 6 54.522 ∧ TimedReturn (-6) 54.523 ∧
    ¬ hits (pathAt 6) (clock 6 (extent 6)) ∧ ¬ hits (pathAt (-6)) (clock (-6) (extent (-6))) := by
  rw [gained,withWave,withoutWave,(timed_record _).1,(timed_record _).1] at hz
  obtain ⟨a,b,c⟩ := p.newly_cross hz
  obtain ⟨d,e,_,f,g,_⟩ := reported_days
  exact ⟨a,b,c,f,g,d,e,return_misses d.1,return_misses e.1⟩

/-- Gross changes and their signed difference in the same impact disk.
The causal baseline omits the circular Sun and Earth–Moon tide. -/
theorem on_pass (last phase : ℝ) {r : ℝ} (hr : 0 < r) :
    let p := Uniform.experiment last phase
    let g := Grain.fraction r (gained p r)
    let l := Grain.fraction r (lost p r)
    let c := Grain.fraction r (withWave p r)
    Grain.fraction r (withoutWave r) = 1/4 ∧
    323/10^38 < l ∧ l < g ∧ g < 2417/10^38 ∧
    g-l = c - 1/4 ∧ 6208/10^74 < g-l ∧ g-l < 38431/10^73 := by
  intro p g l c
  unfold g l c gained lost withWave withoutWave
  rw [(timed_record _).1,(timed_record _).1]
  obtain ⟨_,_,_,_,_,_,_,h⟩ := Uniform.epoch_contacts last phase hr
  exact h

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
