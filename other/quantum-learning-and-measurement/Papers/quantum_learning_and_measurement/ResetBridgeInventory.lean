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

public import Papers.quantum_learning_and_measurement.StopTailSharp
public import Papers.quantum_learning_and_measurement.StopTailBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A finite supply of distinct endpoints

The index j refers to the duration b(j+1). The first duration is
one call. The same law controls the root sum and the second moment.
-/

open Finset Filter Topology
noncomputable section
namespace QuantumLearning.ResetInventory

open StopTail


/-- `length` is given by `⌊Real.sqrt m / (Real.log m)^6⌋₊`. -/
def length (m : ℕ) : ℕ := ⌊Real.sqrt m / (Real.log m)^6⌋₊

/-- `attempts` is given by `m / 4`. -/
def attempts (m : ℕ) : ℕ := m / 4

/-- Schedule in A finite supply of distinct endpoints. -/
structure Schedule where
  /-- `Schedule.R` has type `ℕ`. -/
  R : ℕ
  /-- `Schedule.grid` has type `Grid R`. -/
  grid : Grid R
  /-- `Schedule.q` has type `ℕ → ℝ`. -/
  q : ℕ → ℝ
  /-- `Schedule.law` has type `IsLaw R q`. -/
  law : IsLaw R q
  /-- `Schedule.first` has type `grid.b 1 = 1`. -/
  first : grid.b 1 = 1
  /-- `Schedule.H` has type `ℝ`. -/
  H : ℝ
  /-- `Schedule.signal` has type `∑ j ∈ range R, grid.width j * Real.sqrt (tail R q j) = H`. -/
  signal : ∑ j ∈ range R, grid.width j * Real.sqrt (tail R q j) = H
  /-- `Schedule.moment` has type `grid.second q = H`. -/
  moment : grid.second q = H
  /-- `Schedule.average` has type `grid.mean q ≤ 2`. -/
  average : grid.mean q ≤ 2
  /-- `Schedule.positive` has type `0 < H`. -/
  positive : 0 < H
  /-- `Schedule.tail_formula` has type `∀ j < R, tail R q j = (1 / grid.height j)^2`. -/
  tail_formula : ∀ j < R, tail R q j = (1 / grid.height j)^2

/-- Fields of `Estimates` for A finite supply of distinct endpoints: `count`, `last`, `lower`. -/
structure Estimates (m : ℕ) (s : Schedule) : Prop where
  /-- `Estimates.count` has type `(s.R : ℝ) ≤ 4 * (Real.log m)^2`. -/
  count : (s.R : ℝ) ≤ 4 * (Real.log m)^2
  /-- `Estimates.last` has type `s.grid.b s.R = length m`. -/
  last : s.grid.b s.R = length m
  /-- `Estimates.lower` has type `∀ j < s.R, 1 / (16 * Real.log m * (length m : ℝ)^2) ≤ s.q j`.
  -/
  lower : ∀ j < s.R, 1 / (16 * Real.log m * (length m : ℝ)^2) ≤ s.q j

/-- Fields of `Sequence` for A finite supply of distinct endpoints: `schedule`, `estimates`,
`asymptotic`. -/
structure Sequence where
  /-- `Sequence.schedule` has type `ℕ → Schedule`. -/
  schedule : ℕ → Schedule
  /-- `Sequence.estimates` has type `∀ᶠ m in atTop, Estimates m (schedule m)`. -/
  estimates : ∀ᶠ m in atTop, Estimates m (schedule m)
  /-- `Sequence.asymptotic` has type `Tendsto (fun m => (schedule m).H / Real.log m) atTop (𝓝
  (1/4))`. -/
  asymptotic : Tendsto (fun m => (schedule m).H / Real.log m) atTop (𝓝 (1/4))

variable {n : ℕ}

lemma reach_formula (g : Grid n) (h : g.b 1 = 1) {j : ℕ} (hj : j < n) :
    tail n (g.atom 0) j = (1/g.height j)^2 := by
  rw [g.atom_tail,Grid.ideal,ite_eq_left hj,
    show g.height 0 = 1 by simp [Grid.height,g.origin,h],add_zero,add_zero]

lemma expected (g : Grid n) (h : g.b 1 = 1) :
    g.mean (g.atom 0) ≤ 2 := by
  let f := fun j => if j = 0 then (2:ℝ) else 1/(g.b j : ℝ)
  have hf (j : ℕ) : 0 ≤ f j := by unfold f;split <;> positivity
  have hstep (j) (hj : j < n) :
      g.width j * tail n (g.atom 0) j ≤ f j - f (j+1) := by
    rw [reach_formula g h hj]
    by_cases hz : j = 0
    · norm_num [f,Grid.width,Grid.height,hz,h,g.origin]
    have hp : 0 < (g.b j : ℝ) := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
      exact Nat.cast_pos.mpr (Nat.zero_lt_of_lt (g.step k (by omega)))
    have hu : (g.b j : ℝ) < g.b (j+1) := Nat.cast_lt.mpr (g.step j hj)
    have hu' := hp.trans hu
    simp only [f,ite_eq_right hz,Nat.succ_ne_zero,ite_false]
    have he : 1/(g.b j : ℝ) - 1/g.b (j+1) = g.width j *
        (1/((g.b j : ℝ)*g.b (j+1))) := by
      unfold Grid.width
      field_simp
    rw [he,div_pow,one_pow]
    apply mul_le_mul_of_nonneg_left _ (g.width_pos hj).le
    exact one_div_le_one_div_of_le (by positivity) (by
      unfold Grid.height
      nlinarith [sq_nonneg (g.b j : ℝ),sq_nonneg (g.b (j+1) : ℝ)])
  rw [g.mean_eq]
  refine (sum_le_sum fun j hj => hstep j (mem_range.mp hj)).trans ?_
  rw [sum_range_sub']
  exact (sub_le_self _ (hf n)).trans_eq (by simp [f])

/-- `ofGrid` in A finite supply of distinct endpoints. -/
def ofGrid (g : Grid n) (h : g.b 1 = 1) (hn : 0 < n) : Schedule where
  R := n
  grid := g
  q := g.atom 0
  law := g.atom_law le_rfl hn
  first := h
  H := g.factor 0
  signal := by
    refine sum_congr rfl fun j hj => ?_
    have hp := g.height_pos (mem_range.mp hj)
    rw [reach_formula g h (mem_range.mp hj),Real.sqrt_sq (by positivity),
      Grid.weight,add_zero,mul_one_div]
  moment := by
    rw [g.second_eq]
    refine sum_congr rfl fun j hj => ?_
    have hp := g.height_pos (mem_range.mp hj)
    rw [reach_formula g h (mem_range.mp hj),Grid.weight,add_zero]
    field_simp
  average := expected g h
  positive := g.factor_pos le_rfl hn
  tail_formula := fun _ => reach_formula g h

end QuantumLearning.ResetInventory

end

end Papers.quantum_learning_and_measurement
