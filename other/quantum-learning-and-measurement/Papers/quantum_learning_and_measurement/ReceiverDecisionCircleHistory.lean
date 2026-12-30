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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionCircleMinimax
public import Papers.quantum_learning_and_measurement.DustUniformHistory

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Motion, contacts and a quantum decision for the same radiation at every epoch
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real

open QuantumLearning.Receiver.Grain

theorem same_radiation :
    ∃ R : Sensor (Tape Times) Bool, Lab R ∧
      (∀ z ∈ constantSky, R.law z true = 0) ∧
      (9625/10000)*circularOptimum < secured ∧
      ∀ (last phase : ℝ) (b : ℂ), ‖b‖ = diameter →
      let o := solar (last-finish) phase
      let p := Uniform.experiment last phase
      Radiates o.source o.incident ∧
      (∀ i, received last phase i =
        (inertia/(2*reduced)*duration i.1) • o.incident (sampleTime i)) ∧
      (∀ t ∈ Icc 0 finish, o.epoch+t-o.delay < o.epoch+t ∧ o.epoch+t ≤ last) ∧
      (∀ z ∈ constantSky, 50001/10^73 ≤ averageSuccess R (received last phase) z - 1/2) ∧
      (∃ x v, Trajectory vacuum o.incident finish x v ∧ x 0 = b ∧ v 0 = 0 ∧
        ∀ y u, Trajectory vacuum absent finish y u → y 0 = b → u 0 = 0 →
        (∀ t ∈ Ioc 0 finish, x t ≠ y t) ∧
        3/10^41 ≤ ‖x finish-y finish‖ ∧ ‖x finish-y finish‖ ≤ 228/10^42) ∧
      p.E = o.incident ∧
      (∀ r : ℝ, 0 < r → 6208/10^74 < p.newly r-p.missed r ∧
          p.newly r-p.missed r < 38431/10^73) := by
  obtain ⟨u,hu,he⟩ := diagonals
  refine ⟨_,blind_lab hu.le,fun _ hz => blind_dark hu.le hz,circle_minimax.2.2,?_⟩
  intro last phase b hb o p
  obtain ⟨h1,_,h2,x,v,hx,hxi,hvi,_,h3⟩ := solar_history last phase b hb
  refine ⟨h1,fun _ => rfl,h2,(all_dates _ _ last).mpr (blind_success hu.le he) phase,
    ⟨x,v,hx,hxi,hvi,h3⟩,rfl,fun r hr => ?_⟩
  exact Uniform.band_net o (in_band _ _) hr

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
