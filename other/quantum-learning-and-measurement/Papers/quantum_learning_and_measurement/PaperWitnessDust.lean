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

public import Papers.quantum_learning_and_measurement.DustOrientation
public import Papers.quantum_learning_and_measurement.DustUniformHistory
public import Papers.quantum_learning_and_measurement.DustExchange
public import Papers.quantum_learning_and_measurement.DustDisplacement

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! Concrete grain diameter, a completed exposure, and the calibrated population pair. -/

noncomputable section
namespace QuantumLearning.PaperWitness.Dust

open Receiver.Grain Receiver.Grain.Population

theorem reference_epoch :
    fraction diameter (reference diameter) = 1/4 ∧
    0 < missed diameter ∧ missed diameter < newly diameter ∧
    0 < fraction diameter (meets diameter) - 1/4 := by
  obtain ⟨h,lo,lt,_,eq,low,_⟩ := impact_result diameter_pos
  rw [← eq]
  exact ⟨h,lt_trans (by norm_num) lo,lt,lt_trans (by norm_num) low⟩

theorem shifted_epoch :
    let p := Uniform.experiment 200000 1
    0 < p.missed diameter ∧ p.missed diameter < p.newly diameter ∧
    0 < fraction diameter (p.meets diameter) - 1/4 := by
  obtain ⟨_,_,_,_,_,_,_,_,lo,lt,_,eq,low,_⟩ := Uniform.epoch_contacts 200000 1 diameter_pos
  dsimp only
  rw [← eq]
  exact ⟨lt_trans (by norm_num) lo,lt,lt_trans (by norm_num) low⟩

/-- `baseline` is given by `captured diameter (reference diameter) (fun _ => 0) f`. -/
def baseline (f : ℂ → ℝ) := captured diameter (reference diameter) (fun _ => 0) f

theorem matched_population :
    let f := law diameter variation Complex.I
    let g := law diameter variation 1
    sameOnDisks f g ∧ baseline f = baseline g ∧
    change diameter (fun _ => 0) f < 0 ∧ 0 < change diameter (fun _ => 0) g := by
  obtain ⟨_,_,_,_,h⟩ := identical_inputs diameter_pos
  exact h

theorem calibrated_prediction :
    ∃ f ∈ permitted diameter (1-variation) 1, ContDiff ℝ ⊤ f ∧
      ((change diameter (fun _ => 0) f < 0 ∧ 1/2 ≤ baseline f) ∨
       (0 < change diameter (fun _ => 0) f ∧ baseline f ≤ 1/2)) :=
  no_sign_rule diameter_pos (record := baseline) (fun _ _ _ eq => eq) id


end QuantumLearning.PaperWitness.Dust
end

end Papers.quantum_learning_and_measurement
