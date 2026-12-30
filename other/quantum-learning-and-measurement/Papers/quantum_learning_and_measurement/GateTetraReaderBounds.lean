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

public import Papers.quantum_learning_and_measurement.GateTetraReaderTolerance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Thresholds for recorded circuits and effects
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker
open QuantumLearning.Reset.Ports

variable {n : ℕ}

theorem recorded_threshold (n : ℕ) :
    (∀ x ∈ recordedScores n, x < 1/2) ↔ 4474 ≤ n := by
  rw [← crossing]
  have h := physical_list_optimum n
  exact ⟨fun he => he _ h.1,fun he _ hx => (h.2 hx).trans_lt he⟩

theorem variable_rates (A B : Label → Mat Port) (hA : ∀ j, Channel (A j))
    (hB : ∀ j, Channel (B j)) (f g : Label → ℝ)
    (hf : ∀ j, f j ∈ Set.Icc (0 : ℝ) 0.000005)
    (hg : ∀ j, g j ∈ Set.Icc (0 : ℝ) 0.000005) (m : ℕ) :
    let X := fun j => atRate A f j ⊗ₖ atRate B g j
    (1 - (0.56:ℝ)^m ≤ pass X (built effect : Panel (10000*m)) m) ∧
    (∀ E : Panel (10000*m), admissibleOn memory E → pass X E m ≤ (0.93:ℝ)^m) ∧
    ∀ p : Report (10000*m), runLab p →
      boxRate p (atRate A f) (atRate B g) m ≤ (0.93:ℝ)^m := by
  have hx := smaller_faults A B hA hB f g hf hg
  have hs : (0.99999:ℝ) ≤ 0.999995*0.999995 := by norm_num
  refine ⟨joint_accuracy hx hs m,fun _ he => ordinary_accuracy hx hs m he,?_⟩
  intro p hp
  obtain ⟨ha,ea⟩ := diluted_valid A hA f hf
  obtain ⟨hb,eb⟩ := diluted_valid B hB g hg
  rw [ea,eb]
  exact recorded_faults hp _ _ ha hb le_rfl (by norm_num)

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
