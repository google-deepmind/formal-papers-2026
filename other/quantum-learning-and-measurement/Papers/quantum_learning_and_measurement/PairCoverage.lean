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

public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Finset Finset.Nat

/-!
# Coverage of Pauli strings by random pair measurements

The full count at weight k is C(n,k) 3^k. A matching with m Bell pairs and
one single has the coefficients of (1+3x²)^m (1+x). A second single
convolves those coefficients once more with (1,1). Equations below are
inequalities of exact natural numbers, with all denominators cleared.
-/
namespace QuantumLearning.PairCoverage

/-- Number of Pauli strings of weight j on m sites. -/
def strings (m j : ℕ) : ℕ := m.choose j * 3^j

theorem total (m : ℕ) : ∑ j ∈ range (m+1), strings m j = 4^m := by
  have h := add_pow (3:ℕ) 1 m
  simpa [strings, mul_comm] using h.symm

theorem partial_total (m k : ℕ) : ∑ j ∈ range k, strings m j ≤ 4^m := by
  rw [← total]
  rcases le_total k (m+1) with h | h
  · exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => Nat.zero_le _)
  · apply le_of_eq
    symm
    apply sum_subset (range_mono h)
    intro x _ hx
    have hx' : m < x := by simp only [mem_range] at hx; omega
    simp [strings, Nat.choose_eq_zero_of_lt hx']

theorem recurrence (n t : ℕ) :
    strings n (t+1) * (t+1) = strings n t * (3*(n-t)) := by
  unfold strings
  rw [pow_succ]
  have e := Nat.choose_succ_right_eq n t
  calc
    _ = (n.choose (t+1)*(t+1)) * (3^t * 3) := by ring
    _ = _ := by rw [e]; ring

theorem below_mode (n i j : ℕ) (h : i ≤ j) (u : 4 * j ≤ 3 * n + 3) :
    strings n i ≤ strings n j := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    refine le_trans (ih (by omega)) ?_
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
    rw [recurrence]
    exact Nat.mul_le_mul_left _ (by omega)

theorem above_mode (n j i : ℕ) (h : j ≤ i) (u : 3 * n + 3 ≤ 4 * j) :
    strings n i ≤ strings n j := by
  induction i, h using Nat.le_induction with
  | base => rfl
  | succ i h ih =>
    refine le_trans ?_ ih
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos i)
    rw [recurrence]
    exact Nat.mul_le_mul_left _ (by omega)

theorem convolution (m k : ℕ) :
    strings (m+m) k = ∑ i ∈ range (k+1), strings m i * strings m (k-i) := by
  unfold strings
  rw [Nat.add_choose_eq, sum_antidiagonal_eq_sum_range_succ_mk, sum_mul]
  apply sum_congr rfl
  intro i hi
  have hik : i ≤ k := by simp only [mem_range] at hi; omega
  have h : 3^k = 3^i * 3^(k-i) := by rw [←pow_add, Nat.add_sub_of_le hik]
  dsimp
  rw [h]
  ring

theorem centre_bound (m k j : ℕ) (hl : j + j ≤ k + 1) (hu : k ≤ j + j + 1) :
    strings (m+m) k ≤ 2 * 4^m * strings m j := by
  rw [convolution]
  calc
    _ ≤ ∑ i ∈ range (k+1), (strings m i + strings m (k-i)) * strings m j := by
      apply sum_le_sum
      intro i _
      have e : strings m i ≤ strings m j ∨ strings m (k-i) ≤ strings m j := by
        by_cases h : 4*j ≤ 3*m+3
        · by_cases h' : i ≤ j
          · exact Or.inl (below_mode m i j h' h)
          · exact Or.inr (below_mode m (k-i) j (by omega) h)
        · by_cases h' : j ≤ i
          · exact Or.inl (above_mode m j i h' (by omega))
          · exact Or.inr (above_mode m j (k-i) (by omega) (by omega))
      rcases e with ha | hb
      · rw [mul_comm (strings m i)]
        exact Nat.mul_le_mul (Nat.le_add_left _ _) ha
      · exact Nat.mul_le_mul (Nat.le_add_right _ _) hb
    _ ≤ _ := by
      rw [←sum_mul, sum_add_distrib]
      have e := sum_range_reflect (strings m) (k+1)
      simp only [Nat.add_sub_cancel] at e
      rw [e, two_mul]
      exact Nat.mul_le_mul_right _ (Nat.add_le_add (partial_total m _) (partial_total m _))

theorem successor (n t : ℕ) :
    strings (n+1) (t+1) = strings n (t+1) + 3*strings n t := by
  unfold strings
  rw [Nat.choose_succ_succ',pow_succ]
  ring

/-- Count for one unpaired site and the given target weight. -/
def oneSingle (m k : ℕ) := strings m (k/2)

/-- Count for two unpaired sites, including the zero-weight case. -/
def twoSingles (m : ℕ) : ℕ → ℕ
  | 0 => oneSingle m 0
  | k+1 => oneSingle m (k+1) + oneSingle m k

theorem one_bound (m k : ℕ) :
    strings (m+m+1) k ≤ 4 * 2^(m+m+1) * oneSingle m k := by
  cases k with
  | zero =>
    simp only [strings, Nat.choose_zero_right, pow_zero, mul_one, oneSingle, Nat.zero_div]
    exact Nat.succ_le_iff.mpr (by positivity)
  | succ k =>
    let j := (k+1)/2
    have e : 2^(m+m+1) = 2 * 4^m := by
      rw [pow_succ,← two_mul m,pow_mul];ring
    change strings (m+m+1) (k+1) ≤ 4 * 2^(m+m+1) * strings m j
    rw [successor,e]
    have x := centre_bound m k j (by dsimp [j];omega) (by dsimp [j];omega)
    have y := centre_bound m (k+1) j (by dsimp [j];omega) (by dsimp [j];omega)
    linarith only [x,y]

theorem two_bound (m k : ℕ) :
    strings (m+m+2) k ≤ 6 * 2^(m+m+2) * twoSingles m k := by
  cases k with
  | zero =>
    simp only [strings, Nat.choose_zero_right, pow_zero, mul_one, twoSingles, oneSingle,
      Nat.zero_div]
    exact Nat.succ_le_iff.mpr (by positivity)
  | succ k =>
    change strings (m+m+1+1) (k+1) ≤ 6 * 2^(m+m+1+1) * (oneSingle m (k+1)+oneSingle m k)
    rw [successor,pow_succ 2 (m+m+1)]
    have x := one_bound m k
    have y := one_bound m (k+1)
    nlinarith only [x,y,Nat.zero_le (2^(m+m+1) * oneSingle m (k+1))]

end QuantumLearning.PairCoverage

end Papers.quantum_learning_and_measurement
