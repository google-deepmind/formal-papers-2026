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

public import Papers.quantum_learning_and_measurement.StopHullRational

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Allowed endpoints and physical call widths

A menu keeps the actual durations in a strictly increasing integer grid.
Only the finite prefix matters. Its cumulative generator widths may
coincide and may vanish. A menu can be constructed from the individual
widths, including when successive permitted durations have gaps.
-/

open Finset
namespace QuantumLearning.StopHull
open StopTail

variable {K : Type*} [Field K] {n i j : ℕ}

/-- `cumulative` is given by `∑ k ∈ range (g.b (min j n)), w k`. -/
def cumulative (g : Grid n) (w : ℕ → K) (j : ℕ) :=
  ∑ k ∈ range (g.b (min j n)), w k

theorem duration_mono (g : Grid n) (hij : i ≤ j) (hjn : j ≤ n) : g.b i ≤ g.b j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih ((Nat.le_succ j).trans hjn)).trans (g.step j hjn).le

theorem cumulative_eq (g : Grid n) (w : ℕ → K) (hj : j ≤ n) :
    cumulative g w j = ∑ k ∈ range (g.b j), w k := by rw [cumulative,min_eq_left hj]

theorem cumulative_zero (g : Grid n) (w : ℕ → K) : cumulative g w 0 = 0 := by
  simp [cumulative,g.origin]

theorem grouped_width (g : Grid n) (w : ℕ → K) (hi : i < n) :
    width (cumulative g w) i = ∑ k ∈ Ico (g.b i) (g.b (i + 1)), w k := by
  rw [width,cumulative_eq _ _ hi,cumulative_eq _ _ hi.le,sum_Ico_eq_sub _ (g.step i hi).le]

variable [LinearOrder K]

/-- Fields of `Menu` for allowed endpoints and physical call widths: `count`, `positive`, `grid`,
`total`, `origin`, `sorted`. -/
structure Menu (K : Type*) [Field K] [LinearOrder K] where
  /-- `Menu.count` has type `ℕ`. -/
  count : ℕ
  /-- `Menu.positive` has type `0 < count`. -/
  positive : 0 < count
  /-- `Menu.grid` has type `Grid count`. -/
  grid : Grid count
  /-- `Menu.total` has type `ℕ → K`. -/
  total : ℕ → K
  /-- `Menu.origin` has type `total 0 = 0`. -/
  origin : total 0 = 0
  /-- `Menu.sorted` has type `Monotone total`. -/
  sorted : Monotone total

/-- Extend a finite sorted table constantly after its last used entry. -/
def table (g : Grid n) (hn : 0 < n) (A : ℕ → K) (h₀ : A 0 = 0)
    (ha : ∀ i < n, A i ≤ A (i + 1)) : Menu K where
  count := n
  positive := hn
  grid := g
  total := fun i => A (min i n)
  origin := by simp [h₀]
  sorted := by
    apply monotone_nat_of_le_succ
    intro i
    by_cases hi : i < n
    · rw [min_eq_left hi.le, min_eq_left hi]
      exact ha i hi
    · have hh := not_lt.mp hi
      rw [min_eq_right hh, min_eq_right (hh.trans (Nat.le_succ _))]

/-- `Menu.real` in allowed endpoints and physical call widths. -/
noncomputable def Menu.real (m : Menu ℚ) : Menu ℝ where
  count := m.count
  positive := m.positive
  grid := m.grid
  total := embed m.total
  origin := by simp [embed,m.origin]
  sorted := fun _ _ h => Rat.cast_le.mpr (m.sorted h)

variable [IsStrictOrderedRing K]

theorem cumulative_mono (g : Grid n) (w : ℕ → K) (hw : ∀ k < g.b n, 0 ≤ w k) :
    Monotone (cumulative g w) := by
  intro i j hij
  have hm := duration_mono g (min_le_min_right n hij) (min_le_right j n)
  have hn := duration_mono g (min_le_right j n) le_rfl
  exact sum_le_sum_of_subset_of_nonneg (range_mono hm)
    fun k hk _ => hw k ((mem_range.mp hk).trans_le hn)

/-- `ofCalls` is given by `⟨n,hn,g,cumulative g w,cumulative_zero g w,cumulative_mono g w hw⟩`. -/
def ofCalls (g : Grid n) (hn : 0 < n) (w : ℕ → K) (hw : ∀ k < g.b n, 0 ≤ w k) : Menu K :=
  ⟨n,hn,g,cumulative g w,cumulative_zero g w,cumulative_mono g w hw⟩

omit [IsStrictOrderedRing K] in
theorem table_eq (g : Grid n) (hn : 0 < n) (A : ℕ → K) (h₀ : A 0 = 0)
    (ha : ∀ i < n, A i ≤ A (i + 1)) (hi : i ≤ n) :
    (table g hn A h₀ ha).total i = A i := congrArg A (min_eq_left hi)


end QuantumLearning.StopHull

end Papers.quantum_learning_and_measurement
