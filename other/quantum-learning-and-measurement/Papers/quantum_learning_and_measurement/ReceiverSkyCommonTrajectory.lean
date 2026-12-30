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

public import Papers.quantum_learning_and_measurement.ReceiverSkyContactGap
public import Papers.quantum_learning_and_measurement.ReceiverDecisionCircleHistory

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The same trajectory for displacement and endpoint contact
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver
open MeasureTheory

/-- The trajectory that defines membership in the final disk is the one in
the displacement estimate. A concrete unforced trajectory supplies the
control. Every transverse direction is allowed. -/
theorem track_displacement (last phase : ℝ) {b : ℂ} (hb : ‖b‖ = diameter) :
    let p := Uniform.experiment last phase
    Trajectory vacuum p.E p.T (p.track b) (p.speed b) ∧
    Trajectory vacuum absent p.T (fun _ => b) (fun _ => 0) ∧
    p.track b 0 = b ∧ p.speed b 0 = 0 ∧
    (∀ t ∈ Ioc 0 p.T, p.track b t ≠ b) ∧
    3/10^41 ≤ ‖p.endpoint b - b‖ ∧ ‖p.endpoint b - b‖ ≤ 228/10^42 := by
  intro p
  have c : Trajectory vacuum absent p.T (fun _ => b) (fun _ => 0) := by
    constructor
    · exact fun t _ => hasDerivAt_const t b
    · intro t _
      simpa [vacuum, absent, pull] using hasDerivAt_const t (0 : ℂ)
  obtain ⟨_,_,_,x,v,hx,hi,hv,_,h⟩ := solar_history last phase b hb
  have he := p.agrees hx hi hv
  obtain ⟨hd,hl,hu⟩ := h _ _ c rfl rfl
  have hw : x finish = p.endpoint b := he p.last_time
  refine ⟨(p.motion b).1,c,(p.motion b).2.1,(p.motion b).2.2,?_,?_⟩
  · intro t ht
    rw [← he ⟨ht.1.le,ht.2⟩]
    exact hd t ht
  · rw [← hw]
    exact ⟨hl,hu⟩

/-- Endpoint and any-time counts in the very same set of free trajectories.
The any-time count includes particles already inside the disk at release. -/
theorem endpoint_and_during (last phase : ℝ) {r : ℝ} (hr : 0 < r) :
    let p := Uniform.experiment last phase
    let Δ := Grain.fraction r (p.meets r) - Grain.fraction r (Grain.reference r)
    6208/10^74 < Δ ∧ Δ < 38431/10^73 ∧
    84*10^31*Δ < Grain.fraction r (anyContact p r) - Grain.fraction r (Grain.reference r) ∧
    ∃ z ∈ impact r, r < ‖z‖ ∧ ‖p.endpoint z‖ ≤ r ∧
      ∃ t ∈ Ioc 0 p.T, ‖p.track z t‖ = r ∧ ∀ s ∈ Ico 0 t, r < ‖p.track z s‖ := by
  intro p Δ
  obtain ⟨_,_,_,_,_,_,_,hb,_,_,_,he,hl,hu⟩ := Uniform.epoch_contacts last phase hr
  have heq : Δ = p.newly r - p.missed r := by unfold Δ; rw [hb,he]
  refine ⟨by rw [heq]; exact hl, by rw [heq]; exact hu, ?_, Uniform.crossings (solar (last-finish)
      phase) (in_band _ _) hr⟩
  unfold Δ
  rw [hb]
  exact (contact_gap last phase hr).2.2.2

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
