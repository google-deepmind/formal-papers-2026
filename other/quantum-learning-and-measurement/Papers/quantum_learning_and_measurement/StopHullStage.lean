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

public import Papers.quantum_learning_and_measurement.StopHullHistory
public import Papers.quantum_learning_and_measurement.StopCapPhysical

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One analytic stage and its continuation

The stage records which allowed endpoint was used. Its other outcomes
may be retained and used to choose later experiments. The explicit
rotation and filter construction realizes the sharp one-stage bound.
-/

open Finset
noncomputable section
namespace QuantumLearning.StopHull
open StopTail StopCap

/-- Fields of `Stage` for one analytic stage and its continuation: `test`, `index`, `q`,
`feasible`, `range`, `lengths`, `duration`, `bound`. -/
structure Stage (m : Menu ℝ) where
  /-- `Stage.test` has type `Experiment`. -/
  test : Experiment
  /-- `Stage.index` has type `test.Ω → ℕ`. -/
  index : test.Ω → ℕ
  /-- `Stage.q` has type `ℕ → ℝ`. -/
  q : ℕ → ℝ
  /-- `Stage.feasible` has type `IsLaw m.count q`. -/
  feasible : IsLaw m.count q
  /-- `Stage.range` has type `∀ y, index y < m.count`. -/
  range : ∀ y, index y < m.count
  /-- `Stage.lengths` has type `∀ y, test.lengths y = {m.grid.b (index y + 1)}`. -/
  lengths : ∀ y, test.lengths y = {m.grid.b (index y + 1)}
  /-- `Stage.duration` has type `∀ i < m.count, (∑ y, if index y = i then test.prob y 0 else 0)
  = q i`. -/
  duration : ∀ i < m.count, (∑ y, if index y = i then test.prob y 0 else 0) = q i
  /-- `Stage.bound` has type `test.info ≤ response m.count m.total q ^ 2`. -/
  bound : test.info ≤ response m.count m.total q ^ 2

namespace Stage

variable {m : Menu ℝ} {q : ℕ → ℝ} {t : ℕ} (e : Stage m)

theorem expected (b : ℕ → ℝ) :
    (∑ y, e.test.prob y 0 * b (e.index y + 1)) =
      ∑ i ∈ Finset.range m.count, e.q i * b (i + 1) := by
  calc
    _ = ∑ y, ∑ i ∈ Finset.range m.count,
          (if e.index y = i then e.test.prob y 0 else 0) * b (i + 1) := by
      refine sum_congr rfl fun y _ => ?_
      simp [ite_mul,e.range y]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_mul,e.duration i (mem_range.mp hi)]

/-- Later choices may depend on the entire observed record. -/
theorem continue_le (F : e.test.Ω → Experiment) (b : ℕ → ℝ)
    (hf : ∀ y, 0 < e.test.prob y 0 → (F y).info ≤ b (e.index y + 1)) :
    (e.test.bind F).info ≤ objective m.count m.total b e.q := by
  rw [Experiment.chain,objective,← e.expected]
  refine add_le_add e.bound (sum_le_sum fun y _ => ?_)
  rcases (e.test.nonneg y 0).eq_or_lt with he | hp
  · rw [← he,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (hf y hp) hp.le

theorem continue_eq (F : ℕ → Experiment) (he : e.test.info = response m.count m.total e.q ^ 2) :
    (e.test.bind (fun y => F (e.index y + 1))).info =
      objective m.count m.total (fun j => (F j).info) e.q := by
  rw [Experiment.chain, he, objective, ← e.expected (fun j => (F j).info)]

/-- The conditional qubit filter with one rotation per interval. -/
def rotation (m : Menu ℝ) (ht : StopFilter.Last m.count q t) : Experiment where
  Ω := StopFilter.Record t
  finite := inferInstance
  prob := StopFilter.law (tail m.count q) (StopFilter.gates (width m.total)) t
  lengths := fun y => {m.grid.b (StopFilter.index y + 1)}
  nonneg := StopFilter.nonneg _ _ _
  total := StopFilter.normalized _ ht
  analytic := StopFilter.gates_analytic _ _

theorem rotation_info (m : Menu ℝ) (ht : StopFilter.Last m.count q t) :
    (rotation m ht).info = response m.count m.total q ^ 2 :=
  StopFilter.scalar_information ht (width m.total)

/-- `filter` in one analytic stage and its continuation. -/
def filter (m : Menu ℝ) (ht : StopFilter.Last m.count q t) : Stage m where
  test := rotation m ht
  index := StopFilter.index
  q := q
  feasible := ht.law
  range := by
    rintro (i | b)
    · exact i.isLt.trans ht.lt
    · exact ht.lt
  lengths := fun _ => rfl
  duration := fun _ hi => StopFilter.duration_zero ht
    (StopFilter.gates_origin m.count (width m.total)) hi
  bound := (rotation_info m ht).le

theorem filter_exact (m : Menu ℝ) (ht : StopFilter.Last m.count q t) (F : ℕ → Experiment) :
    ((rotation m ht).bind (fun y => F (StopFilter.index y + 1))).info =
      objective m.count m.total (fun j => (F j).info) q :=
  (filter m ht).continue_eq F (rotation_info m ht)

theorem filter_supported (m : Menu ℝ) (ht : StopFilter.Last m.count q t)
    (y : StopFilter.Record t) (x : ℝ) (hp : 0 < (rotation m ht).prob y x) :
    StopFilter.index y < m.count ∧ 0 < q (StopFilter.index y) :=
  StopCap.record_support (StopFilter.gates (width m.total)) ht x y hp

end Stage


end QuantumLearning.StopHull
end

end Papers.quantum_learning_and_measurement
