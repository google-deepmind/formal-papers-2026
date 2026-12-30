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

public import Papers.quantum_learning_and_measurement.PaperFigureReduction

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The number of distinct placements and the meaning of their exact sum
-/

noncomputable section
namespace Phase.MemorySchedule.Timing.Figure

open Set Filter Topology
open Phase.MemorySchedule Phase.MemorySchedule.Timing
open scoped BigOperators

/-- `numberOfRuns` in the number of distinct placements and the meaning of their exact sum. -/
def numberOfRuns : ℕ → ℕ → ℕ
  | 0,_ => 1
  | s+1,g => addFirst (fun a => numberOfRuns s (g-a)) (g+1)

lemma length_runs (s g : ℕ) : (runs s g).length = numberOfRuns s g := by
  induction s generalizing g with
  | zero => rfl
  | succ s ih =>
    rw [runs,List.length_flatMap,numberOfRuns,first_sum]
    simp only [List.length_map,ih]

theorem length_plot : plotValues.length = 12870 := by
  have h : numberOfRuns 8 8 = 12870 := by decide +kernel
  unfold plotValues schedules
  rw [List.length_map,List.length_map,length_runs,h]

/-- `above` is given by `(l.filter fun x => decide (k ≤ testR x)).length`. -/
def above (l : List ℝ) (k : ℕ) := (l.filter fun x => decide (k ≤ testR x)).length

/-- `bulk` is given by `(l.map fun x => 65536 ^ indexR x).sum`. -/
def bulk (l : List ℝ) := (l.map fun x => 65536 ^ indexR x).sum

lemma above_cons (x : ℝ) (l : List ℝ) (k : ℕ) :
    above (x::l) k = (if k ≤ testR x then 1 else 0) + above l k := by
  by_cases h : k ≤ testR x <;> simp [above,h,add_comm]

lemma above_length (l : List ℝ) (k : ℕ) : above l k ≤ l.length :=
  List.length_filter_le _ _

theorem tally_structure (l : List ℝ) :
    tally l = l.length + 65536 * (above l 2815 + 65536 * (above l 2825 +
      65536 * (above l 4465 + 65536 * (above l 4475 + 65536 * bulk l)))) := by
  induction l with
  | nil => simp [tally,above,bulk]
  | cons x l ih =>
    rw [show tally (x :: l) = stampR x + tally l by simp [tally],ih]
    simp only [above_cons,List.length_cons,stampR,stamp,bulk,List.map_cons,List.sum_cons]
    ring

lemma unpair {x y l r : ℕ} (hx : x < 65536) (hl : l < 65536)
    (h : x + 65536 * y = l + 65536 * r) : x = l ∧ y = r := by
  omega

end Phase.MemorySchedule.Timing.Figure

end

end Papers.quantum_learning_and_measurement
