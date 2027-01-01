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

public import Papers.quantum_learning_and_measurement.StopHullCore

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Piecewise slopes of the translated hull

Joining an edge of slope t at endpoint i preserves all earlier prices.
For nondecreasing slopes the line through any endpoint supports the
whole graph of cumulative prices, including zero-width intervals.
-/

open Finset
namespace QuantumLearning.StopHull

variable {K : Type*} [Field K] {A B s : ℕ → K} {t : K} {i j k m n : ℕ}

/-- `join` is given by `if k < i then s k else t`. -/
def join (s : ℕ → K) (i : ℕ) (t : K) (k : ℕ) := if k < i then s k else t

theorem price_before (A s : ℕ → K) (t : K) (h : j ≤ i) :
    price A (join s i t) j = price A s j := by
  refine sum_congr rfl fun k hk => ?_
  rw [join, ite_eq_left ((mem_range.mp hk).trans_le h)]

theorem price_join (A s : ℕ → K) (t : K) (h : i ≤ j) :
    price A (join s i t) j = price A s i + t * (A j - A i) := by
  rw [price, ← sum_range_add_sum_Ico _ h, ← width_Ico A h, Finset.mul_sum,
    ← price_before A s t (le_refl i)]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [join, ite_eq_right (not_lt.mpr (mem_Ico.mp hk).1), mul_comm]

theorem charge_join (A s : ℕ → K) (t : K) (h : i ≤ j) :
    charge A (join s i t) j = charge A s i + (A j - A i) / t := by
  rw [charge, ← sum_range_add_sum_Ico _ h, ← width_Ico A h, div_eq_mul_inv, Finset.sum_mul]
  congr 1
  · refine sum_congr rfl fun k hk => ?_
    rw [join, ite_eq_left (mem_range.mp hk)]
  · refine sum_congr rfl fun k hk => ?_
    rw [join, ite_eq_right (not_lt.mpr (mem_Ico.mp hk).1), div_eq_mul_inv]

variable [LinearOrder K]

omit [Field K] in
theorem join_ordered (hs : Monotone s) (hb : ∀ k, s k ≤ t) (i : ℕ) :
    Monotone (join s i t) := by
  intro j k hjk
  by_cases hk : k < i
  · rw [join, join, ite_eq_left hk, ite_eq_left (hjk.trans_lt hk)]
    exact hs hjk
  rw [join, join, ite_eq_right hk]
  split
  · exact hb j
  · exact le_rfl

theorem price_flat (ha : Monotone A) (h₀ : A 0 = 0) (he : A j = 0) (s : ℕ → K) :
    price A s j = 0 := by
  refine sum_eq_zero fun i hi => ?_
  rw [width_zero ha (h₀.trans he.symm) (Nat.zero_le i) (mem_range.mp hi), zero_mul]

theorem charge_full (ha : Monotone A) (hm : m ≤ n) (he : A m = A n) (s : ℕ → K) :
    charge A s n = charge A s m := by
  rw [charge, ← sum_range_add_sum_Ico _ hm]
  refine add_eq_left.mpr (sum_eq_zero fun i hi => ?_)
  rw [width_zero ha he (mem_Ico.mp hi).1 (mem_Ico.mp hi).2, zero_div]

variable [IsStrictOrderedRing K]

theorem price_tangent (ha : Monotone A) (hs : Monotone s) (i j : ℕ) :
    price A s i + s i * A j ≤ price A s j + s i * A i := by
  rcases le_total i j with hij | hji
  · have ht : (A j - A i) * s i ≤ price A s j - price A s i := by
      rw [← width_Ico A hij, Finset.sum_mul, price, price, ← sum_Ico_eq_sub _ hij]
      exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hs (mem_Ico.mp hk).1)
        (width_nonneg ha k)
    linarith only [ht]
  · have ht : price A s i - price A s j ≤ (A i - A j) * s i := by
      rw [← width_Ico A hji, Finset.sum_mul, price, price, ← sum_Ico_eq_sub _ hji]
      exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hs (mem_Ico.mp hk).2.le)
        (width_nonneg ha k)
    linarith only [ht]


end QuantumLearning.StopHull

end Papers.quantum_learning_and_measurement
