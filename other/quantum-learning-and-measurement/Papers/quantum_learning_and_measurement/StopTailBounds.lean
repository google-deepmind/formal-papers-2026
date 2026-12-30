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
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Refining the stopping grid and composing block bounds

Inserting a missing integer endpoint strictly increases the sharp
factor.  The finest grid has a shifted odd harmonic sum as its factor.
The final theorem permits different grids and laws at different
histories, and arbitrary nonnegative weights for reaching them.
-/

open Finset
noncomputable section
namespace QuantumLearning.StopTail

/-- `unitGrid` has type `Grid n` in refining the stopping grid and composing block bounds. -/
def unitGrid (n : ℕ) : Grid n where
  b := id
  origin := rfl
  step := fun j _ => Nat.lt_succ_self j

/-- `shifted` is given by `∑ j ∈ range n, 1 / (2 * (j : ℝ) + 1 + a)`. -/
def shifted (n : ℕ) (a : ℝ) : ℝ := ∑ j ∈ range n, 1 / (2 * (j : ℝ) + 1 + a)

theorem shifted_succ (n : ℕ) (a : ℝ) :
    shifted (n + 1) a = shifted n a + 1 / (2 * (n : ℝ) + 1 + a) :=
  sum_range_succ _ _

theorem shifted_mono {a : ℝ} (ha : 0 ≤ a) {m n : ℕ} (hmn : m ≤ n) :
    shifted m a ≤ shifted n a :=
  sum_le_sum_of_subset_of_nonneg (range_mono hmn) fun _ _ _ => by positivity

theorem unit_factor (n : ℕ) (a : ℝ) : (unitGrid n).factor a = shifted n a := by
  refine sum_congr rfl fun j _ => ?_
  simp only [Grid.weight, Grid.width, Grid.height, unitGrid, id_eq, Nat.cast_add_one]
  ring

theorem unit_J (n : ℕ) (q : ℕ → ℝ) :
    (unitGrid n).J q = (∑ j ∈ range n, √(tail n q j)) ^ 2 := by
  simp [Grid.J, Grid.width, unitGrid]

theorem odd_harmonic (n : ℕ) :
    shifted n 0 = (harmonic (2 * n) : ℝ) - (harmonic n : ℝ) / 2 := by
  induction n with
  | zero => simp [shifted]
  | succ n ih =>
    rw [shifted_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    simp only [harmonic_succ]
    push_cast
    have hd : (2 * (n : ℝ) + 1 + 1) = 2 * (n + 1 : ℝ) := by ring
    rw [hd, mul_inv_rev]
    ring

private theorem log_step {x : ℝ} (hx : 0 < x) :
    1 / (x + 2) ≤ (Real.log (x + 2) - Real.log x) / 2 ∧
    (Real.log (x + 2) - Real.log x) / 2 ≤ 1 / x := by
  have hy : 0 < x + 2 := by positivity
  have hp := div_pos hy hx
  rw [← Real.log_div hy.ne' hx.ne']
  constructor
  · calc
      _ = (1 - ((x + 2) / x)⁻¹) / 2 := by field_simp; ring
      _ ≤ _ := by linarith only [Real.one_sub_inv_le_log_of_pos hp]
  · calc
      _ ≤ ((x + 2) / x - 1) / 2 := by linarith only [Real.log_le_sub_one_of_pos hp]
      _ = _ := by field_simp; ring

/-- Shifted logarithmic lower bound, including the empty sum. -/
theorem log_lower (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    Real.log ((2 * (n : ℝ) + 1 + a) / (1 + a)) / 2 ≤ shifted n a := by
  rw [Real.log_div (by positivity) (by positivity)]
  induction n with
  | zero => simp [shifted]
  | succ n ih =>
    have he := (log_step (x := 2 * (n : ℝ) + 1 + a) (by positivity)).2
    rw [shifted_succ, Nat.cast_add_one, show 2 * ((n : ℝ) + 1) + 1 + a =
      2 * (n : ℝ) + 1 + a + 2 by ring]
    linarith only [ih, he]

/-- The upper bound separates out the first reciprocal. -/
theorem log_upper (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    shifted (n + 1) a ≤ 1 / (1 + a) + Real.log ((2 * (n : ℝ) + 1 + a) / (1 + a)) / 2 := by
  rw [Real.log_div (by positivity) (by positivity)]
  induction n with
  | zero => simp [shifted]
  | succ n ih =>
    have he := (log_step (x := 2 * (n : ℝ) + 1 + a) (by positivity)).1
    rw [shifted_succ, Nat.cast_add_one, show 2 * ((n : ℝ) + 1) + 1 + a =
      2 * (n : ℝ) + 1 + a + 2 by ring]
    linarith only [ih, he]

private def part (x y : ℕ) (a : ℝ) : ℝ :=
  ((y : ℝ) - x) / ((y : ℝ) + x + a)

private theorem split_strict {x y : ℕ} (h : x < y) {a : ℝ} (ha : 0 ≤ a) :
    part x (y + 1) a < part x y a + 1 / (2 * (y : ℝ) + 1 + a) := by
  have hy : 0 < (y : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt h)
  have hxy : 0 < (y : ℝ) - x := sub_pos.mpr (Nat.cast_lt.mpr h)
  apply sub_pos.mp
  calc
    _ < ((y : ℝ) - x) * ((y : ℝ) - x + 1) /
        (((y : ℝ) + x + a) * (2 * (y : ℝ) + 1 + a) * ((y : ℝ) + 1 + x + a)) :=
      by positivity
    _ = _ := by
      rw [part, part, Nat.cast_add_one]
      field_simp
      ring

private theorem part_unit (x : ℕ) (a : ℝ) :
    part x (x + 1) a = shifted (x + 1) a - shifted x a := by
  rw [part, Nat.cast_add_one, shifted_succ]
  ring

private theorem part_le {x y : ℕ} (h : x < y) {a : ℝ} (ha : 0 ≤ a) :
    part x y a ≤ shifted y a - shifted x a := by
  change x + 1 ≤ y at h
  induction y, h using Nat.le_induction with
  | base => exact (part_unit x a).le
  | succ y hy ih =>
    apply (split_strict hy ha).le.trans
    rw [shifted_succ]
    linarith only [ih]

namespace Grid

variable {n : ℕ} (g : Grid n) {a : ℝ}

theorem factor_le (ha : 0 ≤ a) : g.factor a ≤ shifted (g.b n) a := by
  calc
    _ ≤ ∑ j ∈ range n, (shifted (g.b (j + 1)) a - shifted (g.b j) a) :=
      sum_le_sum fun j hj => part_le (g.step j (mem_range.mp hj)) ha
    _ = _ := by
      rw [sum_range_sub (fun j => shifted (g.b j) a), g.origin]
      simp [shifted]

/-- Equality under refinement requires every integer endpoint. -/
theorem factor_eq_iff (ha : 0 ≤ a) :
    g.factor a = shifted (g.b n) a ↔ ∀ j < n, g.b (j + 1) = g.b j + 1 := by
  have he : shifted (g.b n) a =
      ∑ j ∈ range n, (shifted (g.b (j + 1)) a - shifted (g.b j) a) := by
    rw [sum_range_sub (fun j => shifted (g.b j) a), g.origin]
    simp [shifted]
  have hl (j : ℕ) (hj : j ∈ range n) : g.weight a j ≤
      shifted (g.b (j + 1)) a - shifted (g.b j) a := part_le (g.step _ (mem_range.mp hj)) ha
  rw [he, factor, sum_eq_sum_iff_of_le hl]
  constructor
  · intro hw j hj
    have he' : part (g.b j) (g.b (j + 1)) a =
        shifted (g.b (j + 1)) a - shifted (g.b j) a := hw j (mem_range.mpr hj)
    have hs := g.step j hj
    cases hy : g.b (j + 1) with
    | zero => omega
    | succ y =>
      by_contra hn
      have hh : g.b j < y := by omega
      rw [hy, shifted_succ] at he'
      linarith only [he', split_strict hh ha, part_le hh ha]
  · intro hw j hj
    change part (g.b j) (g.b (j + 1)) a = _
    rw [hw j (mem_range.mp hj), part_unit]

theorem cap_bound {q : ℕ → ℝ} (hq : IsLaw n q) (ha : 0 ≤ a) {L : ℕ} (hL : g.b n ≤ L) :
    g.J q ≤ shifted L a * (g.second q + a * g.mean q) := by
  apply (g.bound ha hq).trans
  refine mul_le_mul_of_nonneg_right ((g.factor_le ha).trans (shifted_mono ha hL)) ?_
  rw [g.moment_eq ha hq]
  exact sum_nonneg fun _ hj =>
    mul_nonneg (g.weight_pos ha (mem_range.mp hj)).le (sq_nonneg _)

end Grid

/-- Sum of conditional contributions over a finite set of histories.
No normalization or independence of the reach weights is needed. -/
theorem compose {ι : Type*} (s : Finset ι) (n : ι → ℕ) (g : ∀ i, Grid (n i))
    (q : ι → ℕ → ℝ) (reach info : ι → ℝ)
    (hr : ∀ i ∈ s, 0 ≤ reach i) (hq : ∀ i ∈ s, IsLaw (n i) (q i))
    (hi : ∀ i ∈ s, info i ≤ (g i).J (q i))
    {a : ℝ} (ha : 0 ≤ a) {L : ℕ} (hL : ∀ i ∈ s, (g i).b (n i) ≤ L) :
    ∑ i ∈ s, reach i * info i ≤ shifted L a *
      ((∑ i ∈ s, reach i * (g i).second (q i)) +
        a * ∑ i ∈ s, reach i * (g i).mean (q i)) := by
  rw [Finset.mul_sum, ← sum_add_distrib, Finset.mul_sum]
  refine sum_le_sum fun i his => ?_
  calc
    _ ≤ reach i * (shifted L a * ((g i).second (q i) + a * (g i).mean (q i))) :=
      mul_le_mul_of_nonneg_left
        ((hi i his).trans ((g i).cap_bound (hq i his) ha (hL i his))) (hr i his)
    _ = _ := by ring


end QuantumLearning.StopTail
end

end Papers.quantum_learning_and_measurement
