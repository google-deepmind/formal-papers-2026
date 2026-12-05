/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Conditional conversion of the finite paving moment inequality to arbitrary
polynomial failure at the logarithmic moment used in Tropp's estimate. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace RandomPavingTail
open Finset

/-- Weighted finite Markov bound, allowing a zero moment parameter. -/
theorem finite_moment_tail {S : Type*} [Fintype S] (w X : S → ℝ)
    (weights : ∀ s, 0 ≤ w s) (positive : ∀ s, 0 ≤ X s) {u M : ℝ} (hu : 0 < u) (p : ℕ)
    (moment : ∑ s, w s * (X s) ^ p ≤ M ^ p) :
    ∑ s∈univ.filter (fun s => u≤X s),w s ≤ (M/u)^p := by
  classical
  rw [div_pow]
  apply (le_div_iff₀ (pow_pos hu p)).mpr
  rw [sum_mul]
  calc
    _ ≤ ∑ s∈univ.filter (fun s => u≤X s),w s*(X s)^p := sum_le_sum (fun s h =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le (mem_filter.mp h).2 _) (weights s))
    _ ≤ ∑ s,w s*(X s)^p := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun s _ _ => mul_nonneg (weights s) (pow_nonneg (positive s) _))
    _ ≤ _ := moment

/-- Once the conditional moment ratio is at most exp(−B/2), a moment order
of at least 2 log n gives n^(−B) failure, without independence beyond the
given moment estimate. -/
theorem logarithmic_power {M u n B : ℝ} {p : ℕ} (hn : 0 < n) (Bpos : 0 ≤ B)
    (pmin : 2 * Real.log n ≤ p) (rpos : 0 ≤ M / u)
    (small : M / u ≤ Real.exp (-B / 2)) : (M/u)^p≤n^(-B) := by
  calc
    _ ≤ (Real.exp (-B/2))^p := pow_le_pow_left₀ rpos small _
    _ = Real.exp ((p:ℝ)*(-B/2)) := (Real.exp_nat_mul (-B/2) p).symm
    _ ≤ Real.exp (Real.log n*(-B)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr pmin) Bpos]
    _ = _ := (Real.rpow_def_of_pos hn (-B)).symm

theorem paving_tail {S : Type*} [Fintype S] (w X : S → ℝ)
    (weights : ∀ s, 0 ≤ w s) (positive : ∀ s, 0 ≤ X s) {u M n B : ℝ}
    (hu : 0 < u) (hM : 0 ≤ M) (hn : 0 < n) (Bpos : 0 ≤ B) (p : ℕ)
    (pmin : 2 * Real.log n ≤ p) (small : M / u ≤ Real.exp (-B / 2))
    (moment : ∑ s, w s * (X s) ^ p ≤ M ^ p) :
    ∑ s∈univ.filter (fun s => u≤X s),w s ≤ n^(-B) :=
  (finite_moment_tail w X weights positive hu p moment).trans
    (logarithmic_power hn Bpos pmin (div_nonneg hM hu.le) small)

/-- The literal order in Tropp's same-selector paving estimate. -/
theorem paving_tail_ceil {S : Type*} [Fintype S] (w X : S → ℝ)
    (weights : ∀ s, 0 ≤ w s) (positive : ∀ s, 0 ≤ X s) {u M n B : ℝ}
    (hu : 0 < u) (hM : 0 ≤ M) (hn : 0 < n) (Bpos : 0 ≤ B)
    (small : M / u ≤ Real.exp (-B / 2))
    (moment : ∑ s, w s * (X s) ^ (2 * ⌈Real.log n⌉₊) ≤ M ^ (2 * ⌈Real.log n⌉₊)) :
    ∑ s∈univ.filter (fun s => u≤X s),w s ≤ n^(-B) := by
  apply paving_tail w X weights positive hu hM hn Bpos (2*⌈Real.log n⌉₊) _ small moment
  push_cast
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)

end RandomPavingTail

end

end Papers.fourier_ten_percent
