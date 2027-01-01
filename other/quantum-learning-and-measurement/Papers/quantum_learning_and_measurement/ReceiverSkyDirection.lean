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

public import Papers.quantum_learning_and_measurement.ReceiverSkyBudget

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One bit of the launch direction separates the two exclusive crossing sets
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open MeasureTheory QuantumLearning.Tidal.Flow

/-- `direction` is given by `{z | ‖P.transport z‖ < ‖Q.transport z‖}`. -/
def direction (P Q : Uniform.Run) : Set ℂ :=
  {z | ‖P.transport z‖ < ‖Q.transport z‖}

lemma direction_meas (P Q : Uniform.Run) : MeasurableSet (direction P Q) :=
  (isOpen_lt (P.transport.continuous_of_finiteDimensional.norm)
    (Q.transport.continuous_of_finiteDimensional.norm)).measurableSet

lemma direction_line (P Q : Uniform.Run) {a : ℝ} (ha : a ≠ 0) (z : ℂ) :
    a • z ∈ direction P Q ↔ z ∈ direction P Q := by
  simp only [direction,mem_ofPred_eq,map_smul,norm_smul]
  exact mul_lt_mul_iff_right₀ (norm_pos_iff.mpr ha)

lemma direction_contains (P Q : Uniform.Run) (r : ℝ) :
    P.meets r \ Q.meets r ⊆ direction P Q := by
  intro z hz
  exact lt_of_le_of_lt (P.meets_member.mp hz.1) (not_le.mp (mt Q.meets_member.mpr hz.2))

lemma direction_avoids (P Q : Uniform.Run) (r : ℝ) :
    Q.meets r \ P.meets r ⊆ (direction P Q)ᶜ := by
  intro z hz
  have h : ‖Q.transport z‖ < ‖P.transport z‖ := direction_contains Q P r hz
  exact h.not_gt

lemma orbit_sets {b : ℝ} (hb : smallKick b) (last p r : ℝ) :
    events last p r b true = (Uniform.experiment last p).meets r ∧
    events last p r b false = (Uniform.experiment last (p+π/2)).meets r := by
  constructor <;> simp [events,crossing_record _ hb]

lemma orbit_meas {b : ℝ} (hb : smallKick b) (last p r : ℝ) (i : Bool) :
    MeasurableSet (events last p r b i) ∧ events last p r b i ⊆ impact r := by
  rw [events,crossing_record _ hb]
  exact ⟨Uniform.Run.meets_meas _ r, Uniform.Run.enclosed _ r⟩

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
