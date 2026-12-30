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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionProgrammed
public import Papers.quantum_learning_and_measurement.ReceiverDecisionSameSettings

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two optimal tests on the stored waveform, with both physical backgrounds unknown
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology

/-- `baseline` is given by `programme (fun _ => z)`. -/
def baseline (z : ℂ) := programme (fun _ => z)

/-- `excess` is given by `averageSuccess R (programme stored) (baseline z) - 1/2`. -/
def excess (R : Sensor (Tape Index) Bool) (z : ℂ) :=
  averageSuccess R (programme stored) (baseline z) - 1/2

/-- `eitherExcess` is given by `eitherSign R (programme stored) (baseline z) - 1/2`. -/
def eitherExcess (R : Sensor (Tape Index) Bool) (z : ℂ) :=
  eitherSign R (programme stored) (baseline z) - 1/2

theorem baseline_mem (z : ℂ) : baseline z ∈ offsetSpace :=
  (offset_exact _).mpr ⟨z,rfl⟩

theorem shifted_wave (z : ℂ) :
    baseline z + programme stored = programme (fun t => z+stored t) ∧
    baseline z - programme stored = programme (fun t => z-stored t) := by
  rw [baseline,← map_add,← map_sub]
  exact ⟨rfl,rfl⟩

theorem known_ceiling {R : Sensor (Tape Index) Bool} {p : ℝ}
    (h : ∀ z, p ≤ excess R z) : p ≤ odds earth offsetSpace - 1/2 := by
  rw [le_sub_iff_add_le]
  apply success_bound R
  intro x hx
  obtain ⟨z,rfl⟩ := (offset_exact x).mp hx
  have h' := h z
  rw [excess,csv_to_receiver] at h'
  exact (le_sub_iff_add_le.mp h')

theorem either_ceiling {R : Sensor (Tape Index) Bool} (hr : Kept R) {p : ℝ}
    (h : ∀ z, p ≤ eitherExcess R z) : p ≤ signOdds earth offsetSpace - 1/2 := by
  rw [le_sub_iff_add_le]
  apply (hidden_sign earth offsetSpace _).2.mp
  refine ⟨R,hr,?_⟩
  intro x hx
  obtain ⟨z,rfl⟩ := (offset_exact x).mp hx
  have h' := h z
  rw [eitherExcess,csv_to_receiver] at h'
  exact (le_sub_iff_add_le.mp h')

theorem admissible_readout {u : Index → ℂ} (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool) :
    Kept (observe hu M) := by
  have he : observe hu M = tideReading hu M := by
    unfold observe tideReading
    simp only [experiment,schedule_phase]
  rw [he]
  exact .fixed (include_fixed (prescribed hu M))

theorem achieved :
    ∃ (u : Index → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool),
      Kept (observe hu M) ∧ Kept (observe hu dark) ∧
      ∀ z : ℂ, excess (observe hu M) z = odds earth offsetSpace - 1/2 ∧
        eitherExcess (observe hu dark) z = signOdds earth offsetSpace - 1/2 ∧
        (observe hu dark).law (baseline z) true = 0 := by
  obtain ⟨u,hu,M,h⟩ := optimal_both offsetSpace
  refine ⟨u,hu,M,admissible_readout hu M,admissible_readout hu dark,fun z => ?_⟩
  obtain ⟨h₁,h₂,_,h₃⟩ := h _ (baseline_mem z)
  rw [excess,eitherExcess,csv_to_receiver,h₁,h₂]
  exact ⟨rfl,rfl,h₃⟩

end QuantumLearning.Receiver.Decision.Confined


end

end Papers.quantum_learning_and_measurement
