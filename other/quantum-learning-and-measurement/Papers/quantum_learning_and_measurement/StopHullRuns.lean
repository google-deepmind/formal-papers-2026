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

public import Papers.quantum_learning_and_measurement.StopHullStage

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Full-record optimality with history-dependent continuations

Competitors use arbitrary finite analytic stages satisfying the one-block
bound. Later stages may depend on the entire record. Attainment uses
only qubit filters and the list of completed durations.
-/

noncomputable section
namespace QuantumLearning.StopHull.History
open StopTail StopCap

/-- The duration sequence on a complete branch. -/
inductive Path : History ℝ → List ℕ → Prop
  | done : Path .done []
  | next {m : Menu ℝ} {c : ℕ → History ℝ} {i : ℕ} {l : List ℕ}
      (hi : 0 < i) (hn : i ≤ m.count) (h : Path (c i) l) :
      Path (.node m c) (m.grid.b i :: l)

/-- Fresh experiments can condition on the full record at the boundary. -/
inductive Runs : History ℝ → Experiment → Prop
  | done : Runs .done Experiment.empty
  | step {m : Menu ℝ} {c : ℕ → History ℝ} (e : Stage m) (F : e.test.Ω → Experiment)
      (hf : ∀ y, Runs (c (e.index y + 1)) (F y)) :
      Runs (.node m c) (e.test.bind F)

/-- The attaining class passes only the endpoint index to the next block. -/
inductive Filters : History ℝ → Experiment → Prop
  | done : Filters .done Experiment.empty
  | step {m : Menu ℝ} {c : ℕ → History ℝ} {q : ℕ → ℝ} {t : ℕ}
      (ht : StopFilter.Last m.count q t) (F : ℕ → Experiment)
      (hf : ∀ j, Filters (c j) (F j)) :
      Filters (.node m c) ((Stage.rotation m ht).bind (fun y => F (StopFilter.index y + 1)))

variable {t : History ℝ} {e : Experiment}

theorem Runs.paths (h : Runs t e) (y : e.Ω) :
    ∃ l, Path t l ∧ e.lengths y = (l : Multiset ℕ) := by
  induction h with
  | done => exact ⟨[],.done,rfl⟩
  | @step m c a F _ ih =>
    obtain ⟨y,z⟩ := y
    obtain ⟨l,hl,he⟩ := ih y z
    refine ⟨_,Path.next (Nat.succ_pos (a.index y)) (a.range y) hl, ?_⟩
    change a.test.lengths y + (F y).lengths z = _
    rw [a.lengths,he,Multiset.singleton_add]
    rfl

theorem Runs.upper (h : Runs t e) : e.info ≤ t.value := by
  induction h with
  | done => exact Experiment.empty_info.le
  | @step m c a F _ ih =>
    exact (a.continue_le F (fun j => (c j).value) (fun y _ => ih y)).trans
      ((node_correct m c).upper a.q a.feasible)

theorem Filters.runs (h : Filters t e) : Runs t e := by
  induction h with
  | done => exact .done
  | @step m c q k ht F _ ih =>
    exact .step (Stage.filter m ht) (fun y => F (StopFilter.index y + 1))
      (fun y => ih (StopFilter.index y + 1))

theorem filters_attain (t : History ℝ) :
    ∃ e : Experiment, Filters t e ∧ e.info = t.value := by
  induction t with
  | done => exact ⟨_,.done,Experiment.empty_info⟩
  | node m c ih =>
    choose F hf hv using ih
    have hc := node_correct m c
    obtain ⟨_,ht⟩ := StopFilter.exists_last hc.feasible
    refine ⟨_,Filters.step ht F hf,?_⟩
    rw [Stage.filter_exact]
    simp only [hv,value_node]
    exact hc.exact_value

theorem runs_greatest (t : History ℝ) :
    IsGreatest {v | ∃ e : Experiment, Runs t e ∧ e.info = v} t.value := by
  obtain ⟨e,h,he⟩ := t.filters_attain
  refine ⟨⟨e,h.runs,he⟩,?_⟩
  rintro _ ⟨_,h',rfl⟩
  exact h'.upper

theorem physical (t : History ℝ) :
    ∃ e : Experiment, Filters t e ∧ e.info = t.value ∧
      (∀ y, ∃ l, Path t l ∧ e.lengths y = (l : Multiset ℕ)) ∧
      ∀ f : Experiment, Runs t f → f.info ≤ e.info := by
  obtain ⟨e,h,he⟩ := t.filters_attain
  exact ⟨e,h,he,h.runs.paths,fun _ hr => hr.upper.trans_eq he.symm⟩


end QuantumLearning.StopHull.History
end

end Papers.quantum_learning_and_measurement
