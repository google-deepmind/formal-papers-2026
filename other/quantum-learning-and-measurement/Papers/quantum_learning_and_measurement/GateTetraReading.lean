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

public import Papers.quantum_learning_and_measurement.GateTetraProtocol

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The list bound with a classical controller from the input channels to the decisions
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

lemma exact_errors (g k : Answers n) : errors g k ≤ 0 ↔ g=k := by
  simp [errors,Finset.filter_eq_empty_iff,funext_iff]

lemma pass_exact (E : Panel n) : pass guess E 0 = listScore E := by
  unfold pass expected prob listScore
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [exact_errors]
  simp

theorem recorded_circuit {p : Report n} (h : runLab p) :
    boxRate p (fun j => choiOp (gate j)) (fun j => choiOp (gate j)) 0 ≤ optimum^n := by
  obtain ⟨E,hE,he⟩ := lab_law h
  have hv (j : Label) := unitary_channel _ (gate_valid j)
  rw [he _ _ hv hv]
  exact (pass_exact E).le.trans (upper_list hE)

/-- `damaged` is given by `fun j => mixed j (A j) a`. -/
def damaged (A : Label → Mat Port) (a : ℝ) := fun j => mixed j (A j) a

theorem recorded_faults {m : ℕ} {p : Report (10000 * m)} (h : runLab p)
    (A B : Label → Mat Port) (hA : ∀ j, Channel (A j)) (hB : ∀ j, Channel (B j))
    {a : ℝ} (ha : 0.999995 ≤ a) (hu : a ≤ 1) :
    boxRate p (damaged A a) (damaged B a) m ≤ (0.93:ℝ)^m := by
  obtain ⟨E,hE,he⟩ := lab_law h
  have hn : 0 ≤ a := by linarith
  have hs : 0.99999 ≤ a*a := by nlinarith
  unfold damaged
  rw [he _ _ (fun j => mixed_valid j (hA j) hn hu) (fun j => mixed_valid j (hB j) hn hu)]
  exact ordinary_accuracy (independent_faults _ _ hA hB hn hu) hs m hE

theorem recorded_million {m : ℕ} (hm : m = 100) {p : Report (10000 * m)} (h : runLab p)
    (A B : Label → Mat Port) (hA : ∀ j, Channel (A j)) (hB : ∀ j, Channel (B j))
    {a : ℝ} (ha : 0.999995 ≤ a) (hu : a ≤ 1) :
    boxRate p (damaged A a) (damaged B a) m < 0.001 :=
  (recorded_faults h A B hA hB ha hu).trans_lt (by rw [hm]; norm_num)

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
