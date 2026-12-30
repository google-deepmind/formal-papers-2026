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

public import Papers.quantum_learning_and_measurement.StopTail

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The attaining law and uniqueness

A final jump to zero at the cap keeps the last atom.  The pairwise
identity forces every scaled root to match its value at the first
endpoint, where the survival probability is one.
-/

open Finset
noncomputable section
namespace QuantumLearning.StopTail

variable {n : ℕ} {q : ℕ → ℝ}

theorem tail_diff (q : ℕ → ℝ) {j : ℕ} (hj : j < n) :
    tail n q j - tail n q (j + 1) = q j := by
  rw [tail, sum_eq_sum_Ico_succ_bot hj, tail, add_sub_cancel_right]

namespace Grid

variable (g : Grid n) {a : ℝ}

/-- The candidate survival function with its terminal value included. -/
def ideal (a : ℝ) (j : ℕ) : ℝ :=
  if j < n then ((g.height 0 + a) / (g.height j + a)) ^ 2 else 0

/-- `atom` is given by `g.ideal a j - g.ideal a (j + 1)`. -/
def atom (a : ℝ) (j : ℕ) : ℝ := g.ideal a j - g.ideal a (j + 1)

theorem denom_pos (ha : 0 ≤ a) {j : ℕ} (hj : j < n) : 0 < g.height j + a :=
  add_pos_of_pos_of_nonneg (g.height_pos hj) ha

theorem ideal_zero (ha : 0 ≤ a) (hn : 0 < n) : g.ideal a 0 = 1 := by
  rw [ideal, ite_eq_left hn, div_self (g.denom_pos ha hn).ne', one_pow]

theorem ideal_end (a : ℝ) : g.ideal a n = 0 := by simp [ideal]

theorem atom_pos (ha : 0 ≤ a) {j : ℕ} (hj : j < n) : 0 < g.atom a j := by
  have h₀ := g.denom_pos ha (Nat.zero_lt_of_lt hj)
  have hd := g.denom_pos ha hj
  rw [atom, sub_pos, ideal, ideal, ite_eq_left hj]
  split
  next h =>
    have hd' := g.denom_pos ha h
    have hh : g.height j < g.height (j + 1) :=
      add_lt_add (Nat.cast_lt.mpr (g.step _ h)) (Nat.cast_lt.mpr (g.step _ hj))
    exact (sq_lt_sq₀ (div_pos h₀ hd').le (div_pos h₀ hd).le).mpr
      (div_lt_div_of_pos_left h₀ hd (by linarith only [hh]))
  next => exact sq_pos_of_pos (div_pos h₀ hd)

theorem atom_law (ha : 0 ≤ a) (hn : 0 < n) : IsLaw n (g.atom a) := by
  refine ⟨fun _ hj => (g.atom_pos ha hj).le, ?_⟩
  unfold atom
  rw [sum_range_sub', g.ideal_zero ha hn, g.ideal_end, sub_zero]

theorem atom_tail (a : ℝ) (j : ℕ) : tail n (g.atom a) j = g.ideal a j := by
  by_cases hj : j ≤ n
  · rw [tail, sum_Ico_eq_sub _ hj]
    unfold atom
    rw [sum_range_sub', sum_range_sub', g.ideal_end]
    ring
  · simp [tail, Ico_eq_empty_of_le (le_of_not_ge hj), ideal, not_lt.mpr (le_of_not_ge hj)]

/-- Equality is equivalent to constant scaled roots. -/
theorem eq_iff_scaled (ha : 0 ≤ a) (hq : IsLaw n q) :
    g.J q = g.factor a * (g.second q + a * g.mean q) ↔
      ∀ j < n, g.scaled a q j = g.height 0 + a := by
  let d (i j : ℕ) := g.weight a i * g.weight a j * (g.scaled a q i - g.scaled a q j) ^ 2
  have hd (i : ℕ) (hi : i ∈ range n) (j : ℕ) (hj : j ∈ range n) : 0 ≤ d i j :=
    mul_nonneg (mul_nonneg (g.weight_pos ha (mem_range.mp hi)).le
      (g.weight_pos ha (mem_range.mp hj)).le) (sq_nonneg _)
  constructor
  · intro he j hj
    have h₀ := mem_range.mpr hq.pos
    have hz : ∑ i ∈ range n, ∑ k ∈ range n, d i k = 0 := by
      unfold d
      rw [← g.gap_eq ha hq, he, sub_self, mul_zero]
    have hz' := (sum_eq_zero_iff_of_nonneg (fun i hi => sum_nonneg (hd i hi))).mp hz j
      (mem_range.mpr hj)
    have hj₀ := (sum_eq_zero_iff_of_nonneg (hd j (mem_range.mpr hj))).mp hz' 0 h₀
    have hw := mul_pos (g.weight_pos ha hj) (g.weight_pos ha hq.pos)
    have hs : g.scaled a q j = g.scaled a q 0 :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hj₀).resolve_left hw.ne'))
    rw [hs, scaled, hq.tail_zero, Real.sqrt_one, mul_one]
  · intro hs
    have hz := g.gap_eq ha hq
    have hd' : ∑ i ∈ range n, ∑ k ∈ range n, d i k = 0 := by
      refine sum_eq_zero fun i hi => sum_eq_zero fun k hk => ?_
      simp [d, hs i (mem_range.mp hi), hs k (mem_range.mp hk)]
    unfold d at hd'
    rw [hd'] at hz
    linarith only [hz]

/-- The ratio of shifted endpoint sums determines every tail at equality. -/
theorem eq_iff_tail (ha : 0 ≤ a) (hq : IsLaw n q) :
    g.J q = g.factor a * (g.second q + a * g.mean q) ↔
      ∀ j < n, tail n q j = ((g.height 0 + a) / (g.height j + a)) ^ 2 := by
  rw [g.eq_iff_scaled ha hq]
  constructor
  · intro hs j hj
    have hd := g.denom_pos ha hj
    have hr : √(tail n q j) = (g.height 0 + a) / (g.height j + a) := by
      rw [eq_div_iff hd.ne', mul_comm]
      exact hs j hj
    rw [← hr, Real.sq_sqrt (hq.tail_nonneg j)]
  · intro ht j hj
    have hd := g.denom_pos ha hj
    rw [scaled, ht j hj, Real.sqrt_sq (div_pos (g.denom_pos ha hq.pos) hd).le,
      mul_div_cancel₀ _ hd.ne']

/-- Exact sharpness, with a positive mass at every permitted endpoint. -/
theorem sharp (ha : 0 ≤ a) (hn : 0 < n) :
    IsLaw n (g.atom a) ∧ (∀ j < n, 0 < g.atom a j) ∧
    g.J (g.atom a) = g.factor a * (g.second (g.atom a) + a * g.mean (g.atom a)) := by
  have hl := g.atom_law ha hn
  refine ⟨hl, fun _ hj => g.atom_pos ha hj, (g.eq_iff_tail ha hl).mpr ?_⟩
  intro j hj
  rw [g.atom_tail, ideal, ite_eq_left hj]

theorem unique (ha : 0 ≤ a) (hq : IsLaw n q)
    (he : g.J q = g.factor a * (g.second q + a * g.mean q)) :
    ∀ j < n, q j = g.atom a j := by
  have ht (j : ℕ) (hj : j ≤ n) : tail n q j = g.ideal a j := by
    rcases hj.eq_or_lt with rfl | hj'
    · simp [tail, ideal]
    rw [ideal, ite_eq_left hj']
    exact (g.eq_iff_tail ha hq).mp he j hj'
  intro j hj
  rw [← tail_diff q hj, ht j hj.le, ht _ hj, atom]

theorem optimal_value (ha : 0 ≤ a) (hn : 0 < n) :
    g.J (g.atom a) = (g.factor a * (g.height 0 + a)) ^ 2 := by
  obtain ⟨hl, _, he⟩ := g.sharp ha hn
  rw [g.J_eq ha, factor, Finset.sum_mul]
  congr 1
  exact sum_congr rfl fun j hj => by
    rw [(g.eq_iff_scaled ha hl).mp he j (mem_range.mp hj)]

end Grid


end QuantumLearning.StopTail
end

end Papers.quantum_learning_and_measurement
