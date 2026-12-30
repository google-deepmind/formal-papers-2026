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

public import Papers.quantum_learning_and_measurement.StopHullGrouped

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Backward induction over permitted histories

Only children 1 through m.count are used at a nonterminal node. Child j
corresponds to a duration m.grid.b j. The menu and all subsequent choices
can vary with the entire preceding history. The Bellman relation allows
an arbitrary real distribution at every visited node.
-/

open Finset
namespace QuantumLearning.StopHull
open StopTail

/-- History in backward induction over permitted histories. -/
inductive History (K : Type*) [Field K] [LinearOrder K] where
  | done
  | node (m : Menu K) (child : ℕ → History K)

namespace History

section Generic

variable {K : Type*} [Field K] [LinearOrder K]

/-- `value` in backward induction over permitted histories. -/
def value : History K → K
  | .done => 0
  | .node m c => (solve m.total (fun j => value (c j)) m.count).value

/-- `choice` is given by `solve m.total (fun j => value (c j)) m.count`. -/
def choice (m : Menu K) (c : ℕ → History K) : Solution K :=
  solve m.total (fun j => value (c j)) m.count

theorem value_node (m : Menu K) (c : ℕ → History K) :
    (node m c).value = (choice m c).value := rfl

end Generic

noncomputable section

/-- Earns in backward induction over permitted histories. -/
inductive Earns : History ℝ → ℝ → Prop
  | done : Earns .done 0
  | block {m : Menu ℝ} {c : ℕ → History ℝ} {q b : ℕ → ℝ}
      (hq : IsLaw m.count q)
      (next : ∀ i < m.count, 0 < q i → Earns (c (i+1)) (b (i+1))) :
      Earns (.node m c) (objective m.count m.total b q)

theorem objective_mono {n : ℕ} {A B C q : ℕ → ℝ} (hq : IsLaw n q)
    (hc : ∀ i < n, 0 < q i → B (i + 1) ≤ C (i + 1)) :
    objective n A B q ≤ objective n A C q := by
  apply add_le_add_right
  refine sum_le_sum fun i hi => ?_
  rcases (hq.nonneg _ (mem_range.mp hi)).eq_or_lt with he | hp
  · rw [← he,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (hc i (mem_range.mp hi) hp) hp.le

theorem node_correct (m : Menu ℝ) (c : ℕ → History ℝ) :
    Correct m.count m.total (fun j => (c j).value) (choice m c) :=
  solve_correct m.origin m.sorted _ m.positive

theorem Earns.le {t : History ℝ} {v : ℝ} (h : Earns t v) : v ≤ t.value := by
  induction h with
  | done => exact le_rfl
  | @block m c q b hq _ ih =>
    exact (objective_mono hq ih).trans ((node_correct m c).upper q hq)

theorem attained (t : History ℝ) : Earns t t.value := by
  induction t with
  | done => exact .done
  | node m c ih =>
    have hc := node_correct m c
    rw [value_node,← hc.exact_value]
    exact .block hc.feasible fun i _ _ => ih (i+1)

theorem greatest (t : History ℝ) :
    IsGreatest {v | Earns t v} t.value :=
  ⟨t.attained,fun _ h => Earns.le h⟩

/-- `real` in backward induction over permitted histories. -/
def real : History ℚ → History ℝ
  | .done => .done
  | .node m c => .node m.real (fun i => real (c i))

theorem value_real (t : History ℚ) : t.real.value = (t.value : ℝ) := by
  induction t with
  | done => simp [real,value]
  | node m c ih =>
    have h₁ := node_correct m.real (fun i => (c i).real)
    have hb : (fun i => (c i).real.value) = embed (fun i => (c i).value) := funext ih
    rw [hb] at h₁
    have h₂ := rational_correct m.origin m.sorted (fun i => (c i).value) m.positive
    exact h₁.toOptimal.greatest.unique h₂.toOptimal.greatest

theorem rational_node (m : Menu ℚ) (c : ℕ → History ℚ) :
    Correct m.count (embed m.total) (fun j => (c j).real.value) (choice m c).real := by
  have hb : (fun i => (c i).real.value) = embed (fun i => (c i).value) :=
    funext fun i => value_real (c i)
  rw [hb]
  exact rational_correct m.origin m.sorted _ m.positive

/-- Rational backward induction attains the unrestricted real Bellman optimum. -/
theorem rational_greatest (t : History ℚ) :
    IsGreatest {v | Earns t.real v} (t.value : ℝ) := by
  rw [← value_real]
  exact t.real.greatest

end


end History
end QuantumLearning.StopHull

end Papers.quantum_learning_and_measurement
