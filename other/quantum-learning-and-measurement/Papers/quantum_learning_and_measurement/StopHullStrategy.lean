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

public import Papers.quantum_learning_and_measurement.StopHullControls

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A filter strategy computed by rational backward induction

All choices of duration distributions and terminal indices come from
the rational algorithm. The likelihood still uses real rotation angles
and is differentiated after assembling the complete record.
-/

noncomputable section
namespace QuantumLearning.StopHull.History
open StopCap

theorem choice_last (m : Menu ℚ) (c : ℕ → History ℚ) :
    StopFilter.Last m.count (embed (choice m c).mass) (lastIndex (choice m c).mass m.count) :=
  lastIndex_spec (rational_node m c).feasible

/-- `strategy` in A filter strategy computed by rational backward induction. -/
def strategy : History ℚ → Experiment
  | .done => Experiment.empty
  | .node m c =>
      (Stage.rotation m.real (choice_last m c)).bind
        (fun y => strategy (c (StopFilter.index y + 1)))

theorem strategy_filters (t : History ℚ) : Filters t.real t.strategy := by
  induction t with
  | done => exact .done
  | node m c ih =>
    exact .step (choice_last m c) (fun j => (c j).strategy) ih

theorem strategy_info (t : History ℚ) : t.strategy.info = (t.value : ℝ) := by
  induction t with
  | done => simp [strategy,Experiment.empty_info,value]
  | node m c ih =>
    rw [strategy,Stage.filter_exact m.real (choice_last m c) (fun j => (c j).strategy)]
    have h := (rational_node m c).exact_value
    simp only [value_real] at h
    simp only [ih]
    exact h

/-- The maximizing experiment is specified, including at null histories. -/
theorem rational_physical (t : History ℚ) :
    Filters t.real t.strategy ∧
      t.strategy.info = (t.value : ℝ) ∧
      (∀ y, ∃ l, Path t.real l ∧ t.strategy.lengths y = (l : Multiset ℕ)) ∧
      ∀ f : Experiment, Runs t.real f → f.info ≤ t.strategy.info := by
  refine ⟨t.strategy_filters,t.strategy_info,t.strategy_filters.runs.paths,?_⟩
  intro f hf
  exact hf.upper.trans_eq (t.value_real.trans t.strategy_info.symm)


end QuantumLearning.StopHull.History
end

end Papers.quantum_learning_and_measurement
