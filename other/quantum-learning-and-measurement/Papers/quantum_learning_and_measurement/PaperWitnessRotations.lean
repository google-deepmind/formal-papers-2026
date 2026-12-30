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

public import Papers.quantum_learning_and_measurement.GateTetraReaderBounds
public import Papers.quantum_learning_and_measurement.GateTetraMillion

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
S12. At length two both testing classes are inhabited. The threshold
is crossed between 4473 and 4474. At one million calls the first
channel can be replaced by gate 0 and the second by gate 1.
-/

noncomputable section
namespace QuantumLearning.PaperWitness.Rotations

open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory GateTetra
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

theorem lists :
    (∃ E : Panel 2, admissibleOn single E ∧ listScore E = 1) ∧
    (∃ E : Panel 2, admissibleOn memory E ∧ listScore E = optimum^2) ∧
    runLab (readerRecord 2) ∧ IsGreatest (recordedScores 2) (optimum^2) ∧
    0 < optimum^2 ∧ optimum^2 < 1 := by
  obtain ⟨E,hE,h1,_⟩ := perfect_list 2
  obtain ⟨F,hF,h2⟩ := (sharp_list 2).1
  have h : optimum < 1 := by linarith only [error_bounds.1]
  exact ⟨⟨E,hE,h1⟩,⟨F,hF,h2.symm⟩,read_list 2,physical_list_optimum 2,
    sq_pos_of_pos optimum_pos,pow_lt_one₀ optimum_pos.le h (by decide)⟩

theorem positive_best (n : ℕ) : ∃ x ∈ recordedScores n, 0 < x :=
  ⟨optimum^n,(physical_list_optimum n).1,pow_pos optimum_pos n⟩

theorem threshold :
    (∃ x ∈ recordedScores 4473, 1/2 ≤ x) ∧
      (∃ x ∈ recordedScores 4474, 0 < x) ∧
      ∀ x ∈ recordedScores 4474, x < 1/2 := by
  have h := (crossing 4473).not.mpr (by decide)
  exact ⟨⟨_,(physical_list_optimum 4473).1,le_of_not_gt h⟩,
    positive_best 4474,
    (recorded_threshold 4474).mpr le_rfl⟩

/-- `replacement` is given by `choiOp (gate i)`. -/
def replacement (i : Label) (_ : Label) : Mat GateTetra.Port := choiOp (gate i)
/-- Abbreviation for `0.999995`. -/
abbrev keep : ℝ := 0.999995

/-- `noisy` is given by `GateTetra.mixed j (replacement 0 j) keep ⊗ₖ GateTetra.mixed j
(replacement 1 j) keep`. -/
def noisy (j : Label) : Mat Space :=
  GateTetra.mixed j (replacement 0 j) keep ⊗ₖ GateTetra.mixed j (replacement 1 j) keep

theorem replacement_valid (i j : Label) : Channel (replacement i j) :=
  unitary_channel _ (gate_valid i)

theorem fault : 0 < 1-keep ∧ 0.99999 ≤ keep*keep ∧ keep*keep < 1 ∧
    channelFault noisy (keep*keep) := by
  refine ⟨by norm_num [keep],by norm_num [keep],by norm_num [keep],?_⟩
  exact independent_faults (a := keep) (replacement 0) (replacement 1) (replacement_valid 0)
      (replacement_valid 1)
    (by norm_num [keep]) (by norm_num [keep])

theorem competitor (n : ℕ) : ∃ E : Panel n, admissibleOn memory E := by
  obtain ⟨E,hE,_⟩ := lab_tester (read_list n)
  exact ⟨E,hE⟩

theorem million_calls :
    (∃ E : Panel (10000*100), admissibleOn memory E) ∧
    1 - 7 / (10:ℝ)^26 ≤ pass noisy (built effect : Panel (10000*100)) 100 ∧
    ∀ E : Panel (10000*100), admissibleOn memory E → pass noisy E 100 < 0.001 :=
  ⟨competitor _,million fault.2.2.2 fault.2.1⟩


end QuantumLearning.PaperWitness.Rotations
end

end Papers.quantum_learning_and_measurement
