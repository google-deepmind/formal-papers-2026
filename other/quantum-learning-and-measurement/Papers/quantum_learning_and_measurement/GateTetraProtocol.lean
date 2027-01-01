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

public import Papers.quantum_learning_and_measurement.GateTetraLab

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One tester represents every input assignment for an adaptive laboratory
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

/-- `runLab` is given by `Lab n (fun _ => .fresh) (fun _ => (1 : Mat Unit)) p`. -/
def runLab (p : Report n) : Prop :=
  Lab n (fun _ => .fresh) (fun _ => (1 : Mat Unit)) p

lemma initial_bulk (b : Slots n) :
    (1 : Mat Unit) = bulk b (fun _ => .fresh) (rootWire n) := by
  ext u v
  cases u
  cases v
  simp [bulk,Matrix.mul_apply,rootWire,slotLog,logbook_empty]

theorem lab_tester {p : Report n} (h : runLab p) :
    ∃ E : Panel n, admissibleOn memory E ∧ ∀ b, legalSlots b →
      ∀ g, (E g * Stream.tensor (productCalls b)).trace = p b g := by
  obtain ⟨E,hE,ha⟩ := lab_rule h (rootWire n) initial_bulk
  exact ⟨E,all_orders hE,ha⟩

/-- `boxInputs` is given by `fun i turn => if turn then B (k i) else A (k i)`. -/
def boxInputs (A B : Label → Mat Port) (k : Answers n) : Slots n :=
  fun i turn => if turn then B (k i) else A (k i)

/-- `boxRate` is given by `∑ g : Answers n, ∑ k : Answers n, (if errors g k ≤ m then (1:ℝ) else 0)
* ((p (boxInputs A B k) g).re / 4^n)`. -/
def boxRate (p : Report n) (A B : Label → Mat Port) (m : ℕ) :=
  ∑ g : Answers n, ∑ k : Answers n, (if errors g k ≤ m then (1:ℝ) else 0) *
    ((p (boxInputs A B k) g).re / 4^n)

lemma boxes_valid {A B : Label → Mat Port} (hA : ∀ j, Channel (A j))
    (hB : ∀ j, Channel (B j)) (k : Answers n) : legalSlots (boxInputs A B k) := by
  intro i turn
  cases turn
  · exact hA _
  · exact hB _

theorem lab_law {p : Report n} (h : runLab p) :
    ∃ E : Panel n, admissibleOn memory E ∧
      ∀ A B : Label → Mat Port, (∀ j, Channel (A j)) → (∀ j, Channel (B j)) →
        ∀ m, boxRate p A B m = pass (fun j => A j ⊗ₖ B j) E m := by
  obtain ⟨E,hE,he⟩ := lab_tester h
  refine ⟨E,hE,fun A B hA hB m => ?_⟩
  unfold boxRate pass expected prob
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← he _ (boxes_valid hA hB k) g]
  rfl

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
