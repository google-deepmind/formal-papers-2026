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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionAdvantages
public import Papers.quantum_learning_and_measurement.DustContact

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One input for the free trajectory and the quantum decision
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology

/-- `knownSet` is given by `{p | ∃ R : Sensor (Tape Index) Bool, Kept R ∧ ∀ z, p ≤ excess R z}`.
-/
def knownSet : Set ℝ := {p | ∃ R : Sensor (Tape Index) Bool, Kept R ∧ ∀ z, p ≤ excess R z}
/-- `hiddenSet` is given by `{p | ∃ R : Sensor (Tape Index) Bool, Kept R ∧ ∀ z, p ≤ eitherExcess R
z}`. -/
def hiddenSet : Set ℝ := {p | ∃ R : Sensor (Tape Index) Bool, Kept R ∧ ∀ z, p ≤ eitherExcess R z}

theorem exact_advantages :
    IsGreatest knownSet (odds earth offsetSpace - 1/2) ∧
    IsGreatest hiddenSet (signOdds earth offsetSpace - 1/2) := by
  obtain ⟨u,hu,M,hM,hd,h⟩ := achieved
  refine ⟨⟨⟨_,hM,fun z => (h z).1.ge⟩,?_⟩,⟨⟨_,hd,fun z => (h z).2.1.ge⟩,?_⟩⟩
  · rintro _ ⟨_,_,hp⟩
    exact known_ceiling hp
  rintro _ ⟨_,hr,hp⟩
  exact either_ceiling hr hp

open Grain

theorem stored_displacement (r : ℂ) (hr : ‖r‖ = QuantumLearning.Receiver.Decision.diameter) :
    ∃ x v, Trajectory vacuum stored finish x v ∧ x 0 = r ∧ v 0 = 0 ∧
      (∀ y w, Trajectory vacuum stored finish y w → y 0 = r → w 0 = 0 →
        EqOn x y (Icc 0 finish) ∧ EqOn v w (Icc 0 finish)) ∧
      (∀ y w, Trajectory vacuum absent finish y w → y 0 = r → w 0 = 0 →
        x finish ≠ y finish ∧ lowerMetres < ‖x finish-y finish‖ ∧
        ‖x finish-y finish‖ < upperMetres) := by
  rw [stored,Field.Samples.same_exposure]
  exact earth_motion r hr

theorem stored_encounter {b : ℝ} (hb : QuantumLearning.Receiver.Decision.diameter < b) (hc : b ≤
    QuantumLearning.Receiver.Decision.diameter + 2 / 10 ^ 40) :
    (∃ x v, Trajectory vacuum stored finish x v ∧ x 0 = (b:ℂ) ∧ v 0 = 0 ∧
      FirstContact x QuantumLearning.Receiver.Decision.diameter finish) ∧
    (∃ y w, Trajectory vacuum absent finish y w ∧ y 0 = (b:ℂ) ∧ w 0 = 0 ∧
      ∀ t ∈ Icc 0 finish, QuantumLearning.Receiver.Decision.diameter < ‖y t‖) := by
  rw [stored,Field.Samples.same_exposure]
  exact encounter hb hc

/-- A given pair need not have a known initial orientation. The same SI
samples define the prescribed exposures for both optimal decisions. -/
theorem same_input :
    (∀ i, fieldAt (mass/2) QuantumLearning.Receiver.Decision.diameter reduced seconds i (programme
        stored) = stored (epoch i)) ∧
    (∀ r : ℂ, ‖r‖ = QuantumLearning.Receiver.Decision.diameter → ∃ x v, Trajectory vacuum stored
        finish x v ∧
      x 0 = r ∧ v 0 = 0 ∧ 2034735/10^46 < ‖x finish-r‖ ∧ ‖x finish-r‖ < 2034745/10^46) ∧
    ∃ p q, IsGreatest knownSet p ∧ IsGreatest hiddenSet q ∧ q = 2*p^2 ∧
      1447475/10^40 < p ∧ p < 1447485/10^40 ∧
      4190395/10^74 < q ∧ q < 4190405/10^74 := by
  refine ⟨recover_field stored,?_,_,_,exact_advantages.1,exact_advantages.2,
    quadratic_excess _ _,?_,?_,?_,?_⟩
  · intro r hr
    obtain ⟨x,v,ht,hx,hv,_,h⟩ := stored_displacement r hr
    obtain ⟨_,hl,hu⟩ := h _ _ (unforced _ _) rfl rfl
    refine ⟨x,v,ht,hx,hv,lt_trans ?_ hl,lt_trans hu ?_⟩ <;> norm_num [lowerMetres,upperMetres]
  · exact lt_trans (by norm_num) fitted_excess.1
  · exact lt_trans fitted_excess.2 (by norm_num)
  · exact lt_trans (by norm_num) sign_constant_background.1
  · exact lt_trans sign_constant_background.2 (by norm_num)

end QuantumLearning.Receiver.Decision.Confined


end

end Papers.quantum_learning_and_measurement
