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

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Probabilities of list recovery with a prescribed number of mistakes
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Rotations

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Kronecker

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open QuantumLearning.GateTetra

variable {n : ℕ} {X : Label → Mat Space} {s : ℝ} {E : Panel n}
    {C : Mat Space → Prop}

theorem pass_nonneg (h : channelFault X s) (hp : ∀ j, (E j).PosSemidef)
    (m : ℕ) : 0 ≤ pass X E m := by
  have H := expectation_bound h hp (fun _ => 0)
    (fun d => if d ≤ m then 1 else 0) 0 (fun d => by
      split <;> simp)
  rw [zero_mul] at H
  exact H

theorem pass_le (h : channelFault X s) (he : admissibleOn C E)
    (hx : ∀ j, C (X j)) (m : ℕ) : pass X E m ≤ 1 := by
  have H := expectation_bound h he.1 (fun d => if d ≤ m then 1 else 0)
    (fun _ => 1) 1 (fun d => by split <;> simp)
  rw [one_mul,expected_one he hx] at H
  exact H

end QuantumLearning.PaperAudit.Rotations

end

end Papers.quantum_learning_and_measurement
