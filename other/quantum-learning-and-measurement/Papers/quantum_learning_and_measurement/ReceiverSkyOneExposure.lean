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

public import Papers.quantum_learning_and_measurement.ReceiverSkyCommonTrajectory
public import Papers.quantum_learning_and_measurement.ReceiverDecisionKeptCircle

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One dated circular wave, one receiver and the actual paths in the impact disk
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver
open Confined

/-- For a fixed receiver, the date, orbital phase and two constant offsets
are all chosen afterwards. The contact law and the displacement are evaluated
on the same map from the initial transverse plane to its final image.
The decision experiment samples the same tide. -/
theorem common_exposure :
    ∃ R : Sensor (Tape Times) Bool, Lab R ∧ Kept R ∧
    (∀ z ∈ constantSky, R.law z true = 0) ∧
    ∀ last phase : ℝ,
      let o := solar (last - finish) phase
      let p := Uniform.experiment last phase
      let V := sSup (guaranteed last)
      Radiates o.source p.E ∧ o.epoch + p.T = last ∧
      (∀ t ∈ Icc 0 p.T, o.epoch+t-o.delay < o.epoch+t ∧ o.epoch+t ≤ last) ∧
      (∀ i, received last phase i = (inertia/(2*reduced)*duration i.1) • p.E (sampleTime i)) ∧
      50001/10^73 ≤ V ∧ V < 5195/10^72 ∧
      (∀ z ∈ constantSky, let a := averageSuccess R (received last phase) z - 1/2; 50001/10^73 ≤
          a ∧ (9625/10000)*V < a) ∧
      (∀ b : ℂ, ‖b‖ = Grain.diameter →
        Trajectory vacuum p.E p.T (p.track b) (p.speed b) ∧
        Trajectory vacuum absent p.T (fun _ => b) (fun _ => 0) ∧
        p.track b 0 = b ∧ p.speed b 0 = 0 ∧
        (∀ t ∈ Ioc 0 p.T, p.track b t ≠ b) ∧
        3/10^41 ≤ ‖p.endpoint b-b‖ ∧ ‖p.endpoint b-b‖ ≤ 228/10^42) ∧
      ∀ r : ℝ, 0 < r →
        let Δ := Grain.fraction r (p.meets r) - Grain.fraction r (Grain.reference r)
        6208/10^74 < Δ ∧ Δ < 38431/10^73 ∧
        84*10^31*Δ < Grain.fraction r (anyContact p r) - Grain.fraction r (Grain.reference r) ∧
        ∃ z ∈ impact r, r < ‖z‖ ∧ ‖p.endpoint z‖ ≤ r ∧
          ∃ t ∈ Ioc 0 p.T, ‖p.track z t‖ = r ∧ ∀ s ∈ Ico 0 t, r < ‖p.track z s‖ := by
  obtain ⟨R,hR,h₀,_,h⟩ := same_radiation
  refine ⟨R,hR,include_lab hR,h₀,?_⟩
  intro last phase o p V
  have hb : ‖(Grain.diameter : ℂ)‖ = Grain.diameter := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos diameter_pos]
  obtain ⟨h₁,h₂,h₃,h₄,_,_,_⟩ := h last phase _ hb
  obtain ⟨_,hl,hu,hr⟩ := circle_at_date last
  refine ⟨h₁,sub_add_cancel _ _,h₃,h₂,hl,hu,?_,fun _ => track_displacement last phase,
    fun _ => endpoint_and_during last phase⟩
  exact fun z hz => ⟨h₄ z hz,hr.trans_le (h₄ z hz)⟩

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
