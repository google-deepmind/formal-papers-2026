/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution:
   Formalization of: Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
   "A Counting and Sampling Lovász Local Lemma", arXiv:2608.08616v3,
   https://arxiv.org/abs/2608.08616 (author-contributed under the Google CLA and Apache-2.0).
-/

public import Papers.arxiv_2608_08616.DeterministicCounting
public import Papers.arxiv_2608_08616.ExactSampling
public import Papers.arxiv_2608_08616.RandomizedCounting

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A (Hardness Lower Bound Verification) and Non-Degenerate Joint-Hypothesis Witnesses

This module completes the formalization of
Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
"A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

1. **Appendix A (`app:known-lower-bound`)**:
   - `appendixA_threshold_inequality`: verifies for every integer $s \ge 1$ with $A = 2^s$,
     $d = \lfloor e A \rfloor$, $\Delta = d + 1$, $p = A^{-2}$, and $D \le 2(\Delta - 1) = 2d$ that
     $\frac{(\Delta - 2)^\Delta}{(\Delta - 1)^{\Delta - 1}} = (d - 1)(1 - d^{-1})^d
     \ge e^{-1}(d - \frac{3}{2} + \frac{1}{6d}) > A - 1$ and $p D^2 \le 4(d/A)^2 < 4 e^2$.
   - `boolean_harris_fkg_real` and `boolean_harris_fkg_monotone`: Harris / FKG positive correlation
     inequality on the uniform Boolean cube `Fin n → Bool`.
   - `appendixA_self_reduction_marginal_ge`: monotonicity of dependency degrees under clause
     deletion, marginal lower bound
     $q_i = \mu_{F_{i-1}}(C_i) \ge \mathbb{P}[C_i] \ge 1 - p \ge 1/2$,
     and telescoping product $Z(F_m) = 2^n \prod_{i=1}^m q_i$.
2. **Non-degenerate joint-hypothesis witnesses**:
   - `witnessCSP`: 3-clause width-7 Boolean CSP on `Fin 19` with $q = 2$, $k = 7$, $D = 2$,
     $p = 1/128$, satisfying **Condition 1.1** (`cond:sym-counting-LLL`), path dependency graph
     $0 - 1 - 2$, size-2 $2$-tree $\{0, 2\}$, and $0 < Z(\text{univ}) < 2^{19}$.
   - `witness_satisfies_main_theorems`: instantiates `deterministic_approximate_counting`
     (**Theorem 1.2**, `thm:fptas-counting-LLL`), `randomized_approximate_counting`
     (**Theorem 1.3**, `thm:fpras-counting-LLL`), `updatePMF_correctness_and_efficiency`
     (**Lemma 6.2**, `lem:samp-insert-erase-completed`), and `exact_sampling_near_linear_time`
     (**Theorem 1.4**, `thm:fpaus-sampling-LLL`) on `witnessCSP`.
-/

public section

open Finset
open scoped BigOperators Nat

namespace Papers.arxiv_2608_08616

/-! ### 1. Appendix A: Verification of the Hardness Threshold Inequality -/

section AppendixAThreshold

/-- Fourier's irrationality step: for any integer `A ≥ 1`, `e * A` is never a natural number. -/
private lemma exp_one_mul_nat_ne_nat {A d : ℕ} (hA : 1 ≤ A) :
    (d : ℝ) ≠ Real.exp 1 * (A : ℝ) := by
  intro heq
  let N : ℕ := max A 2
  have hN2 : 2 ≤ N := le_max_right A 2
  have hAdvd : A ∣ N ! := Nat.dvd_factorial (by omega) (le_max_left A 2)
  let S : ℝ := ∑ k ∈ Finset.range (N + 1), (1 : ℝ) ^ k / (k ! : ℝ)
  have hNfac_pos : (0 : ℝ) < (N ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hS_lt : S < Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one (N + 2)
    rw [Finset.sum_range_succ] at hsum
    have hterm : (0 : ℝ) < (1 : ℝ) ^ (N + 1) / ((N + 1)! : ℝ) := by positivity
    dsimp only [S]; linarith
  have hN_mul_S : (N ! : ℝ) * S = ((∑ k ∈ Finset.range (N + 1), N ! / k ! : ℕ) : ℝ) := by
    dsimp only [S]; rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hdvd : k ! ∣ N ! :=
      Nat.factorial_dvd_factorial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hmul : ((N ! / k ! : ℕ) : ℝ) * (k ! : ℝ) = (N ! : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    rw [one_pow, one_div, mul_inv_eq_iff_eq_mul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
    exact hmul.symm
  have hN_mul_e : (N ! : ℝ) * Real.exp 1 = ((N ! / A * d : ℕ) : ℝ) := by
    have hmul : ((N ! / A : ℕ) : ℝ) * (A : ℝ) = (N ! : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hAdvd
    calc (N ! : ℝ) * Real.exp 1
        = ((N ! / A : ℕ) : ℝ) * (Real.exp 1 * (A : ℝ)) := by rw [← hmul]; ring
      _ = ((N ! / A * d : ℕ) : ℝ) := by rw [← heq]; push_cast; ring
  have hbound : Real.exp 1 ≤ S + (1 : ℝ) ^ (N + 1) * (((N + 1 : ℕ) : ℝ) + 1) /
      (((N + 1)! : ℝ) * ((N + 1 : ℕ) : ℝ)) :=
    Real.exp_bound' (x := (1 : ℝ)) zero_le_one le_rfl (Nat.succ_pos N)
  have hdiff_lt : (N ! : ℝ) * (Real.exp 1 - S) < 1 := by
    have h1 := mul_le_mul_of_nonneg_left (show Real.exp 1 - S ≤ _ by linarith) hNfac_pos.le
    have hfac : ((N + 1)! : ℝ) = ((N : ℝ) + 1) * (N ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hN_ge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
    have hsimp : (N ! : ℝ) * ((1 : ℝ) ^ (N + 1) * (((N + 1 : ℕ) : ℝ) + 1) /
        (((N + 1)! : ℝ) * ((N + 1 : ℕ) : ℝ))) =
        ((N : ℝ) + 2) / (((N : ℝ) + 1) * ((N : ℝ) + 1)) := by
      rw [hfac, one_pow]; push_cast
      field_simp [ne_of_gt hNfac_pos, ne_of_gt hN1_pos]; ring
    have hfrac_lt : ((N : ℝ) + 2) / (((N : ℝ) + 1) * ((N : ℝ) + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    linarith
  set a : ℕ := ∑ k ∈ Finset.range (N + 1), N ! / (k !)
  set b : ℕ := N ! / A * d
  have hab_lt : (a : ℝ) < (b : ℝ) := by
    have hpos : 0 < (N ! : ℝ) * Real.exp 1 - (N ! : ℝ) * S := by nlinarith
    rw [hN_mul_e, hN_mul_S] at hpos; linarith
  have hab_sub : (b : ℝ) - (a : ℝ) < 1 := by
    have hrew : (N ! : ℝ) * (Real.exp 1 - S) = (b : ℝ) - (a : ℝ) := by
      rw [mul_sub, hN_mul_e, hN_mul_S]
    linarith
  have hab_real : (a : ℝ) + 1 ≤ (b : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.mp hab_lt)
  linarith

/-- Fourth-order exponential lower bound: for `0 ≤ x ≤ 1/5`,
`exp (-(x + x^2/2 + x^3/3 + x^4/3)) ≤ 1 - x`. -/
private lemma exp_neg_poly_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 5) :
    Real.exp (-(x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 3)) ≤ 1 - x := by
  set t : ℝ := x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 3
  have ht0 : 0 ≤ t := by dsimp only [t]; positivity
  have hsum := Real.sum_le_exp_of_nonneg ht0 5
  have hsum5 : ∑ i ∈ Finset.range 5, t ^ i / (i ! : ℝ) =
      1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    rw [show 0 ! = 1 from rfl, show 1 ! = 1 from rfl, show 2 ! = 2 from rfl,
      show 3 ! = 6 from rfl, show 4 ! = 24 from rfl]
    push_cast; ring
  rw [hsum5] at hsum
  have ht2 : x ^ 2 / 2 + x ^ 3 / 2 + (11 / 24) * x ^ 4 + (1 / 2) * x ^ 5 ≤ t ^ 2 / 2 := by
    have hrem : t ^ 2 / 2 - (x ^ 2 / 2 + x ^ 3 / 2 + (11 / 24) * x ^ 4 + (1 / 2) * x ^ 5) =
        (2 / 9) * x ^ 6 + (1 / 9) * x ^ 7 + (1 / 18) * x ^ 8 := by dsimp only [t]; ring
    have hnn : 0 ≤ (2 / 9) * x ^ 6 + (1 / 9) * x ^ 7 + (1 / 18) * x ^ 8 := by positivity
    linarith
  have ht3 : x ^ 3 / 6 + (1 / 4) * x ^ 4 + (7 / 24) * x ^ 5 ≤ t ^ 3 / 6 := by
    have hu_pow : (x + x ^ 2 / 2 + x ^ 3 / 3) ^ 3 ≤ t ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by have : 0 ≤ x ^ 4 / 3 := by positivity
                                           dsimp only [t]; linarith) 3
    have hrem : (x + x ^ 2 / 2 + x ^ 3 / 3) ^ 3 / 6 -
        (x ^ 3 / 6 + (1 / 4) * x ^ 4 + (7 / 24) * x ^ 5) =
        (3 / 16) * x ^ 6 + (7 / 72) * x ^ 7 + (1 / 36) * x ^ 8 + (1 / 162) * x ^ 9 := by ring
    have hnn : 0 ≤ (3 / 16) * x ^ 6 + (7 / 72) * x ^ 7 + (1 / 36) * x ^ 8 +
        (1 / 162) * x ^ 9 := by positivity
    linarith
  have ht4 : (1 / 24) * x ^ 4 + (1 / 12) * x ^ 5 ≤ t ^ 4 / 24 := by
    have hu_pow : (x + x ^ 2 / 2) ^ 4 ≤ t ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by have : 0 ≤ x ^ 3 / 3 + x ^ 4 / 3 := by positivity
                                           dsimp only [t]; linarith) 4
    have hrem : (x + x ^ 2 / 2) ^ 4 / 24 - ((1 / 24) * x ^ 4 + (1 / 12) * x ^ 5) =
        (1 / 16) * x ^ 6 + (1 / 48) * x ^ 7 + (1 / 384) * x ^ 8 := by ring
    have hnn : 0 ≤ (1 / 16) * x ^ 6 + (1 / 48) * x ^ 7 + (1 / 384) * x ^ 8 := by positivity
    linarith
  have hexp_ge : 1 + x + x ^ 2 + x ^ 3 + (13 / 12) * x ^ 4 + (7 / 8) * x ^ 5 ≤ Real.exp t := by
    have ht_eq : t = x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 3 := rfl
    linarith
  have hprod_ge : 1 ≤ (1 - x) * Real.exp t := by
    have hpoly : 1 ≤ (1 - x) * (1 + x + x ^ 2 + x ^ 3 + (13 / 12) * x ^ 4 + (7 / 8) * x ^ 5) := by
      have hfac : (1 - x) * (1 + x + x ^ 2 + x ^ 3 + (13 / 12) * x ^ 4 + (7 / 8) * x ^ 5) - 1 =
          x ^ 4 * (1 / 12 - (5 / 24) * x - (7 / 8) * x ^ 2) := by ring
      have hx2 : x ^ 2 ≤ 1 / 25 := by nlinarith
      have hmul : 0 ≤ x ^ 4 * (1 / 12 - (5 / 24) * x - (7 / 8) * x ^ 2) :=
        mul_nonneg (by positivity) (by nlinarith)
      linarith
    exact hpoly.trans (mul_le_mul_of_nonneg_left hexp_ge (by linarith))
  have hcancel : Real.exp (-t) * ((1 - x) * Real.exp t) = 1 - x := by
    calc Real.exp (-t) * ((1 - x) * Real.exp t)
        = (1 - x) * (Real.exp (-t) * Real.exp t) := by ring
      _ = (1 - x) * Real.exp (-t + t) := by rw [← Real.exp_add]
      _ = 1 - x := by rw [neg_add_cancel, Real.exp_zero, mul_one]
  have hstep := mul_le_mul_of_nonneg_left hprod_ge (Real.exp_pos (-t)).le
  rw [mul_one, hcancel] at hstep
  exact hstep

/-- Quadratic-to-exponential lower bound: for `0 ≤ x ≤ 1/5`,
`1 - (3/2) x + (1/6) x^2 ≤ exp (-((3/2) x + (5/6) x^2 + (2/3) x^3 + (1/3) x^4))`. -/
private lemma one_sub_quad_le_exp_neg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 5) :
    1 - (3 / 2) * x + (1 / 6) * x ^ 2 ≤
      Real.exp (-((3 / 2) * x + (5 / 6) * x ^ 2 + (2 / 3) * x ^ 3 + (1 / 3) * x ^ 4)) := by
  set s : ℝ := (3 / 2) * x + (5 / 6) * x ^ 2 + (2 / 3) * x ^ 3 + (1 / 3) * x ^ 4
  have hs0 : 0 ≤ s := by dsimp only [s]; positivity
  have hx2 : x ^ 2 ≤ x / 5 := by nlinarith
  have hx3 : x ^ 3 ≤ x / 25 := by nlinarith
  have hx4 : x ^ 4 ≤ x / 125 := by nlinarith
  have hs_le_lin : s ≤ (17 / 10) * x := by dsimp only [s]; linarith
  have hs1 : s ≤ 1 := by linarith
  have habs_s : |-s| = s := by rw [abs_neg, abs_of_nonneg hs0]
  have hbd := Real.exp_bound (x := -s) (by rw [habs_s]; exact hs1) (n := 4) (by decide)
  have hsum4 : ∑ m ∈ Finset.range 4, (-s) ^ m / (m ! : ℝ) = 1 - s + s ^ 2 / 2 - s ^ 3 / 6 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [show 0 ! = 1 from rfl, show 1 ! = 1 from rfl, show 2 ! = 2 from rfl, show 3 ! = 6 from rfl]
    push_cast; ring
  have hrem : |-s| ^ 4 * (((4 : ℕ).succ : ℝ) / (((4 : ℕ)! : ℝ) * (4 : ℕ))) = (5 / 96) * s ^ 4 := by
    rw [habs_s, show (4 : ℕ).succ = 5 from rfl, show (4 : ℕ)! = 24 from rfl]
    push_cast; ring
  rw [hsum4, hrem] at hbd
  have hexp_lb : 1 - s + s ^ 2 / 2 - s ^ 3 / 6 - (5 / 96) * s ^ 4 ≤ Real.exp (-s) := by
    have h2 := (abs_sub_le_iff.mp hbd).2; linarith
  have hs2_ge : (9 / 8) * x ^ 2 + (5 / 4) * x ^ 3 ≤ s ^ 2 / 2 := by
    have hu_pow : ((3 / 2) * x + (5 / 6) * x ^ 2) ^ 2 ≤ s ^ 2 :=
      pow_le_pow_left₀ (by positivity)
        (by have : 0 ≤ (2 / 3) * x ^ 3 + (1 / 3) * x ^ 4 := by positivity
            dsimp only [s]; linarith) 2
    have hrem2 : ((3 / 2) * x + (5 / 6) * x ^ 2) ^ 2 / 2 -
        ((9 / 8) * x ^ 2 + (5 / 4) * x ^ 3) = (25 / 72) * x ^ 4 := by ring
    have hnn : 0 ≤ (25 / 72) * x ^ 4 := by positivity
    linarith
  have hs3_le : s ^ 3 ≤ (4913 / 1000) * x ^ 3 :=
    (pow_le_pow_left₀ hs0 hs_le_lin 3).trans (le_of_eq (by ring))
  have hs4_le : s ^ 4 ≤ (83521 / 10000) * x ^ 4 :=
    (pow_le_pow_left₀ hs0 hs_le_lin 4).trans (le_of_eq (by ring))
  have hpoly_diff : 0 ≤ (1 / 8) * x ^ 2 - (471 / 2000) * x ^ 3 - (147521 / 192000) * x ^ 4 := by
    have hfac : (1 / 8) * x ^ 2 - (471 / 2000) * x ^ 3 - (147521 / 192000) * x ^ 4 =
        x ^ 2 * (1 / 8 - (471 / 2000) * x - (147521 / 192000) * x ^ 2) := by ring
    have hx2_ub : x ^ 2 ≤ 1 / 25 := by nlinarith
    rw [hfac]
    exact mul_nonneg (sq_nonneg x) (by nlinarith)
  have hs_def : s = (3 / 2) * x + (5 / 6) * x ^ 2 + (2 / 3) * x ^ 3 + (1 / 3) * x ^ 4 := rfl
  linarith

/-- Exponential lower bound `(d - 1) * (1 - d⁻¹)^d ≥ e⁻¹ * (d - 3/2 + 1/(6d))` for `d ≥ 5`. -/
private lemma exp_neg_one_mul_le_sub_one_mul_pow {d : ℕ} (hd5 : 5 ≤ d) :
    Real.exp (-1) * ((d : ℝ) - 3 / 2 + 1 / (6 * (d : ℝ))) ≤
      ((d : ℝ) - 1) * (1 - (d : ℝ)⁻¹) ^ d := by
  have hd_ge : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd5
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  set x : ℝ := (d : ℝ)⁻¹
  have hx0 : 0 ≤ x := by dsimp only [x]; positivity
  have hx1 : x ≤ 1 / 5 := by dsimp only [x]; rw [one_div]; exact inv_anti₀ (by norm_num) hd_ge
  have hdx : (d : ℝ) * x = 1 := mul_inv_cancel₀ hd_ne
  set t : ℝ := x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 3
  set s_val : ℝ := (3 / 2) * x + (5 / 6) * x ^ 2 + (2 / 3) * x ^ 3 + (1 / 3) * x ^ 4
  have hpow : Real.exp (-1) * Real.exp (-s_val) ≤ (1 - x) ^ (d + 1) := by
    have h2 := pow_le_pow_left₀ (Real.exp_pos (-t)).le (exp_neg_poly_le_one_sub hx0 hx1) (d + 1)
    have hexp_eq : ((d + 1 : ℕ) : ℝ) * (-t) = -1 + (-s_val) := by
      have hmul : ((d : ℝ) + 1) * t = 1 + s_val := by
        dsimp only [t, s_val]
        calc ((d : ℝ) + 1) * (x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 3)
            = (d : ℝ) * x + ((d : ℝ) * x) * x / 2 + ((d : ℝ) * x) * x ^ 2 / 3 +
                ((d : ℝ) * x) * x ^ 3 / 3 + x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 3 := by ring
          _ = 1 + ((3 / 2) * x + (5 / 6) * x ^ 2 + (2 / 3) * x ^ 3 + (1 / 3) * x ^ 4) := by
              rw [hdx]; ring
      push_cast; linarith
    rw [← Real.exp_nat_mul, hexp_eq, Real.exp_add] at h2
    exact h2
  have hquad := (mul_le_mul_of_nonneg_left (one_sub_quad_le_exp_neg hx0 hx1)
    (Real.exp_pos (-1)).le).trans hpow
  have hscaled := mul_le_mul_of_nonneg_left hquad hd_pos.le
  have hlhs : (d : ℝ) * (Real.exp (-1) * (1 - (3 / 2) * x + (1 / 6) * x ^ 2)) =
      Real.exp (-1) * ((d : ℝ) - 3 / 2 + 1 / (6 * (d : ℝ))) := by
    have h16 : (1 : ℝ) / (6 * (d : ℝ)) = (1 / 6) * x := by
      dsimp only [x]; rw [one_div, mul_inv, ← one_div]
    rw [h16]
    calc (d : ℝ) * (Real.exp (-1) * (1 - (3 / 2) * x + (1 / 6) * x ^ 2))
        = Real.exp (-1) * ((d : ℝ) - (3 / 2) * ((d : ℝ) * x) +
            (1 / 6) * ((d : ℝ) * x) * x) := by ring
      _ = Real.exp (-1) * ((d : ℝ) - 3 / 2 + (1 / 6) * x) := by rw [hdx]; ring
  have hrhs : (d : ℝ) * (1 - x) ^ (d + 1) = ((d : ℝ) - 1) * (1 - (d : ℝ)⁻¹) ^ d := by
    rw [pow_succ', ← mul_assoc, mul_sub, mul_one, hdx]
  rw [hlhs, hrhs] at hscaled
  exact hscaled

/-- **Appendix A (`app:known-lower-bound`)**:
for every integer `s ≥ 1`, letting `A = 2^s`, `d = ⌊e A⌋`, `Δ = d + 1`, and `p = A⁻²`:
1. `(Δ - 2)^Δ / (Δ - 1)^(Δ - 1) = (d - 1) * (1 - d⁻¹)^d`;
2. `e⁻¹ * (d - 3/2 + 1/(6d)) ≤ (d - 1) * (1 - d⁻¹)^d`;
3. `A - 1 < e⁻¹ * (d - 3/2 + 1/(6d))`;
4. for every `D ≤ 2 * (Δ - 1)`, `p * D^2 ≤ 4 * (d / A)^2 < 4 * e^2`. -/
theorem appendixA_threshold_inequality {s : ℕ} (hs : 1 ≤ s) :
    let A : ℕ := 2 ^ s
    let d : ℕ := Nat.floor (Real.exp 1 * (A : ℝ))
    let Δ : ℕ := d + 1
    let p : ℝ := ((A : ℝ) ^ 2)⁻¹
    (((Δ : ℝ) - 2) ^ Δ / ((Δ : ℝ) - 1) ^ (Δ - 1) =
      ((d : ℝ) - 1) * (1 - (d : ℝ)⁻¹) ^ d) ∧
    (Real.exp (-1) * ((d : ℝ) - 3 / 2 + 1 / (6 * (d : ℝ))) ≤
      ((d : ℝ) - 1) * (1 - (d : ℝ)⁻¹) ^ d) ∧
    ((A : ℝ) - 1 < Real.exp (-1) * ((d : ℝ) - 3 / 2 + 1 / (6 * (d : ℝ)))) ∧
    (∀ D : ℕ, D ≤ 2 * (Δ - 1) →
      p * (D : ℝ) ^ 2 ≤ 4 * ((d : ℝ) / (A : ℝ)) ^ 2 ∧
      4 * ((d : ℝ) / (A : ℝ)) ^ 2 < 4 * Real.exp 1 ^ 2) := by
  intro A d Δ p
  have hA2 : 2 ≤ A := (show 2 = 2 ^ 1 by norm_num).trans_le (Nat.pow_le_pow_right (by norm_num) hs)
  have hA_real : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
  have hA_pos : (0 : ℝ) < (A : ℝ) := by linarith
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hd5 : 5 ≤ d := (Nat.le_floor_iff' (by decide)).mpr (by push_cast; nlinarith)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hpart1 : ((Δ : ℝ) - 2) ^ Δ / ((Δ : ℝ) - 1) ^ (Δ - 1) =
      ((d : ℝ) - 1) * (1 - (d : ℝ)⁻¹) ^ d := by
    dsimp only [Δ]
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
      show (d : ℝ) + 1 - 2 = (d : ℝ) - 1 by ring, pow_succ', mul_div_assoc, ← div_pow,
      sub_div, div_self hd_ne, one_div]
  have hpart3 : (A : ℝ) - 1 < Real.exp (-1) * ((d : ℝ) - 3 / 2 + 1 / (6 * (d : ℝ))) := by
    have hfloor_gt : Real.exp 1 * (A : ℝ) - 1 < (d : ℝ) := Nat.sub_one_lt_floor _
    have h6d_pos : 0 < 1 / (6 * (d : ℝ)) := by positivity
    have hmul := mul_lt_mul_of_pos_left
      (show Real.exp 1 * ((A : ℝ) - 1) < (d : ℝ) - 3 / 2 + 1 / (6 * (d : ℝ)) by linarith)
      (Real.exp_pos (-1))
    have hcancel : Real.exp (-1) * (Real.exp 1 * ((A : ℝ) - 1)) = (A : ℝ) - 1 := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [hcancel] at hmul
    exact hmul
  have hpart4 : ∀ D : ℕ, D ≤ 2 * (Δ - 1) →
      p * (D : ℝ) ^ 2 ≤ 4 * ((d : ℝ) / (A : ℝ)) ^ 2 ∧
      4 * ((d : ℝ) / (A : ℝ)) ^ 2 < 4 * Real.exp 1 ^ 2 := by
    intro D hD
    rw [Nat.add_sub_cancel] at hD
    have hD_real : (D : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hD
    have hD_sq : (D : ℝ) ^ 2 ≤ 4 * (d : ℝ) ^ 2 := by nlinarith
    have hfirst : p * (D : ℝ) ^ 2 ≤ 4 * ((d : ℝ) / (A : ℝ)) ^ 2 := by
      have heq : p * (4 * (d : ℝ) ^ 2) = 4 * ((d : ℝ) / (A : ℝ)) ^ 2 := by
        dsimp only [p]; rw [div_pow, div_eq_mul_inv]; ring
      exact (mul_le_mul_of_nonneg_left hD_sq (by dsimp only [p]; positivity)).trans (le_of_eq heq)
    have hd_lt_eA : (d : ℝ) < Real.exp 1 * (A : ℝ) :=
      lt_of_le_of_ne (Nat.floor_le (by positivity)) (exp_one_mul_nat_ne_nat (by omega))
    have hratio_lt : (d : ℝ) / (A : ℝ) < Real.exp 1 := (div_lt_iff₀ hA_pos).mpr hd_lt_eA
    have hratio_nn : 0 ≤ (d : ℝ) / (A : ℝ) := by positivity
    exact ⟨hfirst, by nlinarith⟩
  exact ⟨hpart1, exp_neg_one_mul_le_sub_one_mul_pow hd5, hpart3, hpart4⟩

end AppendixAThreshold

/-! ### 2. Appendix A: Harris / FKG Positive Correlation and Self-Reduction -/

section AppendixASelfReduction

private lemma card_bool_assignment (n : ℕ) :
    Fintype.card (Assignment (Fin n) (fun _ => Bool)) = 2 ^ n := by
  rw [Fintype.card_pi, Finset.prod_const, Fintype.card_bool, Finset.card_univ, Fintype.card_fin]

private lemma boolean_cons_mono {n : ℕ} {b₁ b₂ : Bool} {τ₁ τ₂ : Fin n → Bool}
    (hb : b₁ ≤ b₂) (hτ : τ₁ ≤ τ₂) :
    (Fin.cons b₁ τ₁ : Fin (n + 1) → Bool) ≤ Fin.cons b₂ τ₂ := by
  intro i
  refine Fin.cases ?_ ?_ i
  · simp only [Fin.cons_zero]; exact hb
  · intro j; simp only [Fin.cons_succ]; exact hτ j

/-- **Harris / FKG positive correlation inequality** on the uniform Boolean cube `Fin n → Bool`
in real-valued sum form: for any two coordinatewise-monotone functions `f, g : (Fin n → Bool) → ℝ`,
`2^n * ∑ σ, f σ * g σ ≥ (∑ σ, f σ) * (∑ σ, g σ)`. -/
theorem boolean_harris_fkg_real : ∀ (n : ℕ) (f g : (Fin n → Bool) → ℝ),
    Monotone f → Monotone g →
    (∑ σ : Fin n → Bool, f σ) * (∑ σ : Fin n → Bool, g σ) ≤
      ((2 ^ n : ℕ) : ℝ) * ∑ σ : Fin n → Bool, f σ * g σ := by
  intro n
  induction n with
  | zero =>
    intro f g _ _
    have hsum : ∀ h : (Fin 0 → Bool) → ℝ, ∑ σ : Fin 0 → Bool, h σ = h Fin.elim0 := fun h =>
      Fintype.sum_eq_single Fin.elim0 fun σ hσ => (hσ (funext fun i => i.elim0)).elim
    rw [hsum f, hsum g, hsum (fun σ => f σ * g σ)]
    norm_num
  | succ n ih =>
    intro f g hf hg
    let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun σ => (σ 0, Fin.tail σ)
        left_inv := fun ⟨b, τ⟩ => Prod.ext (by simp only [Fin.cons_zero])
          (by simp only [Fin.tail_cons])
        right_inv := fun σ => by simp only [Fin.cons_self_tail] }
    have hsplit : ∀ h : (Fin (n + 1) → Bool) → ℝ,
        ∑ σ : Fin (n + 1) → Bool, h σ =
          ∑ τ : Fin n → Bool, (h (Fin.cons false τ) + h (Fin.cons true τ)) := by
      intro h
      rw [← Fintype.sum_equiv e (fun p => h (e p)) h (fun _ => rfl),
        Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun τ _ => by dsimp only [e, Equiv.coe_fn_mk]; ring
    let F : (Fin n → Bool) → ℝ := fun τ => f (Fin.cons false τ) + f (Fin.cons true τ)
    let G : (Fin n → Bool) → ℝ := fun τ => g (Fin.cons false τ) + g (Fin.cons true τ)
    have hF_mono : Monotone F := fun _ _ hτ =>
      add_le_add (hf (boolean_cons_mono le_rfl hτ)) (hf (boolean_cons_mono le_rfl hτ))
    have hG_mono : Monotone G := fun _ _ hτ =>
      add_le_add (hg (boolean_cons_mono le_rfl hτ)) (hg (boolean_cons_mono le_rfl hτ))
    have hsum_cheb : ∑ τ : Fin n → Bool, F τ * G τ ≤
        2 * ∑ τ : Fin n → Bool, (f (Fin.cons false τ) * g (Fin.cons false τ) +
          f (Fin.cons true τ) * g (Fin.cons true τ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun τ _ => ?_
      have hf_le := hf (boolean_cons_mono (show false ≤ true by decide) (le_refl τ))
      have hg_le := hg (boolean_cons_mono (show false ≤ true by decide) (le_refl τ))
      have hcov : 0 ≤ (f (Fin.cons true τ) - f (Fin.cons false τ)) *
          (g (Fin.cons true τ) - g (Fin.cons false τ)) :=
        mul_nonneg (sub_nonneg.mpr hf_le) (sub_nonneg.mpr hg_le)
      dsimp only [F, G]; nlinarith
    calc (∑ σ : Fin (n + 1) → Bool, f σ) * (∑ σ : Fin (n + 1) → Bool, g σ)
        = (∑ τ : Fin n → Bool, F τ) * (∑ τ : Fin n → Bool, G τ) := by rw [hsplit f, hsplit g]
      _ ≤ ((2 ^ n : ℕ) : ℝ) * ∑ τ : Fin n → Bool, F τ * G τ := ih F G hF_mono hG_mono
      _ ≤ ((2 ^ n : ℕ) : ℝ) * (2 * ∑ τ : Fin n → Bool,
            (f (Fin.cons false τ) * g (Fin.cons false τ) +
              f (Fin.cons true τ) * g (Fin.cons true τ))) :=
          mul_le_mul_of_nonneg_left hsum_cheb (by positivity)
      _ = ((2 ^ (n + 1) : ℕ) : ℝ) * ∑ σ : Fin (n + 1) → Bool, f σ * g σ := by
          rw [hsplit (fun σ => f σ * g σ), pow_succ]; push_cast; ring

/-- **Harris / FKG positive correlation inequality** for coordinatewise-monotone Boolean predicates
on the uniform Boolean cube `Fin n → Bool`: `ℙ[P ∧ Q] ≥ ℙ[P] * ℙ[Q]`. -/
theorem boolean_harris_fkg_monotone {n : ℕ} (P Q : (Fin n → Bool) → Bool)
    (hP : Monotone P) (hQ : Monotone Q) :
    uniformProb (V := Fin n) (Q := fun _ => Bool)
        (Finset.univ.filter (fun σ => P σ = true ∧ Q σ = true)) ≥
      uniformProb (V := Fin n) (Q := fun _ => Bool)
        (Finset.univ.filter (fun σ => P σ = true)) *
      uniformProb (V := Fin n) (Q := fun _ => Bool)
        (Finset.univ.filter (fun σ => Q σ = true)) := by
  let f : (Fin n → Bool) → ℝ := fun σ => if P σ = true then 1 else 0
  let g : (Fin n → Bool) → ℝ := fun σ => if Q σ = true then 1 else 0
  have hmono_ind : ∀ {R : (Fin n → Bool) → Bool}, Monotone R →
      Monotone (fun σ : Fin n → Bool => if R σ = true then (1 : ℝ) else 0) := by
    intro R hR σ τ hle
    dsimp only
    by_cases hσ : R σ = true
    · have hτ : R τ = true := by
        have hle' := hR hle; rw [hσ] at hle'
        cases hRτ : R τ with
        | true => rfl
        | false => rw [hRτ] at hle'; exact absurd hle' (by decide)
      rw [ite_eq_left hσ, ite_eq_left hτ]
    · rw [ite_eq_right hσ]; split_ifs <;> norm_num
  have hsum_ind : ∀ (R : (Fin n → Bool) → Prop) [DecidablePred R],
      (∑ σ : Fin n → Bool, if R σ then (1 : ℝ) else 0) = ((Finset.univ.filter R).card : ℝ) := by
    intro R _; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfg_eq : (fun σ : Fin n → Bool => f σ * g σ) =
      fun σ => if P σ = true ∧ Q σ = true then (1 : ℝ) else 0 := by
    funext σ; dsimp only [f, g]
    cases P σ <;> cases Q σ <;> norm_num
  have hmain := boolean_harris_fkg_real n f g (hmono_ind hP) (hmono_ind hQ)
  rw [hfg_eq, hsum_ind, hsum_ind, hsum_ind] at hmain
  have hN_ne : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
  unfold uniformProb
  rw [card_bool_assignment n]
  have hdiv := div_le_div_of_nonneg_right hmain (sq_nonneg ((2 ^ n : ℕ) : ℝ))
  rw [sq, ← div_mul_div_comm, mul_div_mul_left _ _ hN_ne] at hdiv
  exact hdiv

/-- Prefix clause subfamily `F_k = {c_0, ..., c_{k-1}}` used in the **Appendix A**
(`app:known-lower-bound`) self-reduction. -/
@[expose] def prefixClauses (m k : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun j : Fin m => j.1 < k)

private lemma prefixClauses_zero (m : ℕ) : prefixClauses m 0 = ∅ := by
  ext j
  simp only [prefixClauses, Finset.mem_filter, Finset.mem_univ, true_and, Nat.not_lt_zero,
    Finset.notMem_empty]

private lemma prefixClauses_full (m : ℕ) : prefixClauses m m = Finset.univ := by
  ext j
  simp only [prefixClauses, Finset.mem_filter, Finset.mem_univ, true_and, j.2]

private lemma prefixClauses_succ {m k : ℕ} (hk : k < m) :
    prefixClauses m (k + 1) = insert ⟨k, hk⟩ (prefixClauses m k) := by
  ext j
  simp only [prefixClauses, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Fin.ext_iff]
  omega

private lemma prefixClauses_notMem {m k : ℕ} (hk : k < m) :
    ⟨k, hk⟩ ∉ prefixClauses m k := by
  simp only [prefixClauses, Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false,
    not_false_eq_true]

private lemma solSet_prefixClauses_succ {n m k : ℕ}
    (Φ : CSPFormula (Fin n) (fun _ => Bool) (Fin m)) (hk : k < m) :
    Φ.solSet (prefixClauses m (k + 1)) =
      Φ.solSet {⟨k, hk⟩} ∩ Φ.solSet (prefixClauses m k) := by
  rw [prefixClauses_succ hk, ← Finset.singleton_union, Φ.solSet_union]

private lemma uniformProb_solSet_singleton {n m : ℕ}
    (Φ : CSPFormula (Fin n) (fun _ => Bool) (Fin m)) (i : Fin m) :
    uniformProb (Φ.solSet {i}) = 1 - Φ.violProb i := by
  have hdisj : Disjoint (Φ.solSet {i}) (Φ.violSet i) := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    have hs := (CSPFormula.mem_solSet_iff Φ {i} σ).mp h1 i (Finset.mem_singleton_self i)
    have hv := (CSPFormula.mem_violSet_iff Φ i σ).mp h2
    rw [hs] at hv; exact Bool.noConfusion hv
  have hunion : Φ.solSet {i} ∪ Φ.violSet i = Finset.univ := by
    ext σ
    simp only [Finset.mem_union, CSPFormula.mem_solSet_iff, Finset.mem_singleton,
      CSPFormula.mem_violSet_iff, Finset.mem_univ, iff_true]
    cases h : Φ.satisfies i σ
    · exact Or.inr rfl
    · exact Or.inl fun c hc => by rw [hc]; exact h
  have hsum_real : ((Φ.solSet {i}).card : ℝ) + ((Φ.violSet i).card : ℝ) =
      (Fintype.card (Assignment (Fin n) (fun _ => Bool)) : ℝ) := by
    exact_mod_cast (by rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ])
  have hN_ne : (Fintype.card (Assignment (Fin n) (fun _ => Bool)) : ℝ) ≠ 0 := by
    rw [card_bool_assignment n]; positivity
  unfold CSPFormula.violProb uniformProb
  rw [eq_sub_iff_add_eq, ← add_div, hsum_real, div_self hN_ne]

private lemma uniformProb_inter_prefixClauses_ge {n m : ℕ}
    (Φ : CSPFormula (Fin n) (fun _ => Bool) (Fin m))
    (hmono : ∀ c : Fin m, Monotone (Φ.satisfies c)) (i : Fin m) (k : ℕ) :
    uniformProb (Φ.solSet {i} ∩ Φ.solSet (prefixClauses m k)) ≥
      uniformProb (Φ.solSet {i}) * uniformProb (Φ.solSet (prefixClauses m k)) := by
  let Q : (Fin n → Bool) → Bool := fun σ =>
    decide (∀ j ∈ prefixClauses m k, Φ.satisfies j σ = true)
  have hQ_mono : Monotone Q := by
    intro σ τ hle; dsimp only [Q]
    by_cases hσ : ∀ j ∈ prefixClauses m k, Φ.satisfies j σ = true
    · have hτ : ∀ j ∈ prefixClauses m k, Φ.satisfies j τ = true := by
        intro j hj
        have hle' := hmono j hle; rw [hσ j hj] at hle'
        cases hjτ : Φ.satisfies j τ with
        | true => rfl
        | false => rw [hjτ] at hle'; exact absurd hle' (by decide)
      rw [decide_eq_true hσ, decide_eq_true hτ]
    · rw [decide_eq_false hσ]
      by_cases hτ : ∀ j ∈ prefixClauses m k, Φ.satisfies j τ = true
      · rw [decide_eq_true hτ]; decide
      · rw [decide_eq_false hτ]
  have hE1 : Finset.univ.filter (fun σ : Fin n → Bool => Φ.satisfies i σ = true) =
      Φ.solSet {i} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, CSPFormula.mem_solSet_iff,
      Finset.mem_singleton, forall_eq]
  have hE2 : Finset.univ.filter (fun σ : Fin n → Bool => Q σ = true) =
      Φ.solSet (prefixClauses m k) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, CSPFormula.mem_solSet_iff, Q]
    exact ⟨of_decide_eq_true, decide_eq_true⟩
  have hE12 : Finset.univ.filter
      (fun σ : Fin n → Bool => Φ.satisfies i σ = true ∧ Q σ = true) =
      Φ.solSet {i} ∩ Φ.solSet (prefixClauses m k) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
      CSPFormula.mem_solSet_iff, Finset.mem_singleton, Q]
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun c hc => by rw [hc]; exact h1, of_decide_eq_true h2⟩,
      fun ⟨h1, h2⟩ => ⟨h1 i rfl, decide_eq_true h2⟩⟩
  have hcorr := boolean_harris_fkg_monotone (Φ.satisfies i) Q (hmono i) hQ_mono
  rw [hE1, hE2, hE12] at hcorr
  exact hcorr

private lemma partitionFun_prefixClauses_pos {n m : ℕ}
    (Φ : CSPFormula (Fin n) (fun _ => Bool) (Fin m)) {p : ℝ}
    (hmono : ∀ c : Fin m, Monotone (Φ.satisfies c))
    (hviol : ∀ c : Fin m, Φ.violProb c ≤ p) (hp : p ≤ 1 / 2) :
    ∀ k : ℕ, k ≤ m → 0 < Φ.partitionFun (prefixClauses m k) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [prefixClauses_zero, CSPFormula.partitionFun_empty, card_bool_assignment n]
    positivity
  | succ k ih =>
    intro hk_le
    have hk_lt : k < m := Nat.lt_of_succ_le hk_le
    have hFk_pos : 0 < uniformProb (Φ.solSet (prefixClauses m k)) := by
      unfold uniformProb; rw [card_bool_assignment n]
      exact div_pos (Nat.cast_pos.mpr (ih (Nat.le_of_lt hk_lt))) (by positivity)
    have hCi_pos : 0 < uniformProb (Φ.solSet {⟨k, hk_lt⟩}) := by
      linarith [uniformProb_solSet_singleton Φ ⟨k, hk_lt⟩, hviol ⟨k, hk_lt⟩]
    have hnext_pos : 0 < uniformProb (Φ.solSet (prefixClauses m (k + 1))) := by
      rw [solSet_prefixClauses_succ Φ hk_lt]
      exact (mul_pos hCi_pos hFk_pos).trans_le
        (uniformProb_inter_prefixClauses_ge Φ hmono ⟨k, hk_lt⟩ k)
    unfold uniformProb at hnext_pos
    rw [div_eq_mul_inv] at hnext_pos
    exact Nat.cast_pos.mp (pos_of_mul_pos_left hnext_pos (by positivity))

private lemma partitionFun_prefixClauses_telescoping {n m : ℕ}
    (Φ : CSPFormula (Fin n) (fun _ => Bool) (Fin m))
    (hpos : ∀ k : ℕ, k ≤ m → 0 < Φ.partitionFun (prefixClauses m k)) :
    ∀ k : ℕ, k ≤ m →
      ((2 ^ n : ℕ) : ℝ) * ∏ j ∈ prefixClauses m k,
          condProb (Φ.solSet {j}) (Φ.solSet (prefixClauses m j.1)) =
        (Φ.partitionFun (prefixClauses m k) : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [prefixClauses_zero, Finset.prod_empty, mul_one, CSPFormula.partitionFun_empty,
      card_bool_assignment n]
  | succ k ih =>
    intro hk_le
    have hk_lt : k < m := Nat.lt_of_succ_le hk_le
    have hZk_ne : (Φ.partitionFun (prefixClauses m k) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hpos k (Nat.le_of_lt hk_lt)))
    have hprod_succ : ∏ j ∈ prefixClauses m (k + 1),
          condProb (Φ.solSet {j}) (Φ.solSet (prefixClauses m j.1)) =
        condProb (Φ.solSet {⟨k, hk_lt⟩}) (Φ.solSet (prefixClauses m k)) *
          ∏ j ∈ prefixClauses m k,
            condProb (Φ.solSet {j}) (Φ.solSet (prefixClauses m j.1)) := by
      rw [prefixClauses_succ hk_lt, Finset.prod_insert (prefixClauses_notMem hk_lt)]
    rw [hprod_succ]
    have hq_eq : condProb (Φ.solSet {⟨k, hk_lt⟩}) (Φ.solSet (prefixClauses m k)) =
        (Φ.partitionFun (prefixClauses m (k + 1)) : ℝ) /
          (Φ.partitionFun (prefixClauses m k) : ℝ) := by
      unfold condProb CSPFormula.partitionFun
      rw [← solSet_prefixClauses_succ Φ hk_lt]
    calc ((2 ^ n : ℕ) : ℝ) *
            (condProb (Φ.solSet {⟨k, hk_lt⟩}) (Φ.solSet (prefixClauses m k)) *
              ∏ j ∈ prefixClauses m k,
                condProb (Φ.solSet {j}) (Φ.solSet (prefixClauses m j.1)))
        = condProb (Φ.solSet {⟨k, hk_lt⟩}) (Φ.solSet (prefixClauses m k)) *
            (((2 ^ n : ℕ) : ℝ) * ∏ j ∈ prefixClauses m k,
              condProb (Φ.solSet {j}) (Φ.solSet (prefixClauses m j.1))) := by ring
      _ = condProb (Φ.solSet {⟨k, hk_lt⟩}) (Φ.solSet (prefixClauses m k)) *
            (Φ.partitionFun (prefixClauses m k) : ℝ) := by rw [ih (Nat.le_of_lt hk_lt)]
      _ = (Φ.partitionFun (prefixClauses m (k + 1)) : ℝ) := by
          rw [hq_eq, div_mul_cancel₀ _ hZk_ne]

/-- **Appendix A (`app:known-lower-bound`, self-reduction marginal lower bound)**:
for any sequence of `m` coordinatewise-monotone Boolean clauses `Φ` on `Fin n` with violation
probabilities `≤ p ≤ 1/2`, letting `F_k = prefixClauses m k` and
`q_i = condProb (Φ.solSet {i}) (Φ.solSet (F_i)) = μ_{F_i}(C_i)`:
1. deleting clauses to any prefix `F_k` does not increase dependency degree;
2. every prefix solution set `F_k` is nonempty (`0 < Z(F_k)`);
3. every marginal satisfies `q_i ≥ ℙ[C_i] = 1 - ℙ[¬C_i] ≥ 1 - p ≥ 1 / 2`;
4. the partition function telescopes as `Z(F_m) = 2^n * ∏ i, q_i`. -/
theorem appendixA_self_reduction_marginal_ge {n m : ℕ}
    (Φ : CSPFormula (Fin n) (fun _ => Bool) (Fin m)) {p : ℝ}
    (hmono : ∀ c : Fin m, Monotone (Φ.satisfies c))
    (hviol : ∀ c : Fin m, Φ.violProb c ≤ p)
    (hp : p ≤ 1 / 2) :
    let q : Fin m → ℝ := fun i =>
      condProb (Φ.solSet {i}) (Φ.solSet (prefixClauses m i.1))
    (∀ k : ℕ, ∀ c ∈ prefixClauses m k,
      Φ.depDeg (prefixClauses m k) c ≤ Φ.depDeg Finset.univ c) ∧
    (∀ k : ℕ, k ≤ m → 0 < Φ.partitionFun (prefixClauses m k)) ∧
    (∀ i : Fin m,
      q i ≥ uniformProb (Φ.solSet {i}) ∧
      uniformProb (Φ.solSet {i}) = 1 - Φ.violProb i ∧
      1 - Φ.violProb i ≥ 1 - p ∧
      1 - p ≥ 1 / 2) ∧
    ((Φ.partitionFun Finset.univ : ℝ) = ((2 ^ n : ℕ) : ℝ) * ∏ i : Fin m, q i) := by
  intro q
  have hpos_pref := partitionFun_prefixClauses_pos Φ hmono hviol hp
  have hmarg : ∀ i : Fin m,
      q i ≥ uniformProb (Φ.solSet {i}) ∧
      uniformProb (Φ.solSet {i}) = 1 - Φ.violProb i ∧
      1 - Φ.violProb i ≥ 1 - p ∧
      1 - p ≥ 1 / 2 := by
    intro i
    have hFk_pos : 0 < uniformProb (Φ.solSet (prefixClauses m i.1)) := by
      unfold uniformProb; rw [card_bool_assignment n]
      exact div_pos (Nat.cast_pos.mpr (hpos_pref i.1 (Nat.le_of_lt i.2))) (by positivity)
    have hqi : q i ≥ uniformProb (Φ.solSet {i}) := by
      dsimp only [q]
      rw [condProb_eq_div, ge_iff_le, le_div_iff₀ hFk_pos]
      exact uniformProb_inter_prefixClauses_ge Φ hmono i i.1
    exact ⟨hqi, uniformProb_solSet_singleton Φ i, by linarith [hviol i], by linarith⟩
  have hfull : (Φ.partitionFun Finset.univ : ℝ) = ((2 ^ n : ℕ) : ℝ) * ∏ i : Fin m, q i := by
    have h := partitionFun_prefixClauses_telescoping Φ hpos_pref m le_rfl
    rw [prefixClauses_full] at h
    exact h.symm
  exact ⟨fun k c _ => Φ.depDeg_mono (Finset.subset_univ _) c, hpos_pref, hmarg, hfull⟩

end AppendixASelfReduction

/-! ### 3. Non-Degenerate Joint-Hypothesis Witnesses for the Main Theorems -/

section NonVacuityWitness

/-- Variable scopes of the 3-clause width-7 Boolean witness CSP (`V = Fin 19`, `C = Fin 3`):
clause `0` uses `{0..6}`, clause `1` uses `{6..12}`, and clause `2` uses `{12..18}`. -/
@[expose] def witnessVbl : Fin 3 → Finset (Fin 19)
  | 0 => Finset.univ.filter (fun v : Fin 19 => v.1 ≤ 6)
  | 1 => Finset.univ.filter (fun v : Fin 19 => 6 ≤ v.1 ∧ v.1 ≤ 12)
  | 2 => Finset.univ.filter (fun v : Fin 19 => 12 ≤ v.1)

/-- Concrete non-degenerate Boolean CSP formula (`V = Fin 19`, `Q _ = Bool`, `C = Fin 3`):
each width-7 clause forbids the all-`false` assignment on its 7 variables. -/
@[expose] def witnessCSP : CSPFormula (Fin 19) (fun _ => Bool) (Fin 3) where
  vbl := witnessVbl
  vbl_nonempty c := by fin_cases c <;> decide
  eval c τ :=
    decide (∃ v : Fin 19, (if hv : v ∈ witnessVbl c then τ ⟨v, hv⟩ else false) = true)

/-- Every clause of `witnessCSP` has width exactly `7`. -/
lemma witnessCSP_vbl_card (c : Fin 3) : (witnessCSP.vbl c).card = 7 := by
  fin_cases c <;> decide

/-- Explicit satisfaction characterization of `witnessCSP`. -/
lemma witnessCSP_satisfies_iff (c : Fin 3) (σ : Assignment (Fin 19) (fun _ => Bool)) :
    witnessCSP.satisfies c σ = true ↔ ∃ v ∈ witnessVbl c, σ v = true := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := of_decide_eq_true h
    by_cases hmem : v ∈ witnessVbl c
    · rw [dite_eq_left hmem] at hv; exact ⟨v, hmem, hv⟩
    · rw [dite_eq_right hmem] at hv; exact Bool.noConfusion hv
  · rintro ⟨v, hmem, htrue⟩
    exact decide_eq_true ⟨v, by rw [dite_eq_left hmem]; exact htrue⟩

/-- Explicit violation characterization of `witnessCSP`. -/
lemma witnessCSP_mem_violSet_iff (c : Fin 3) (σ : Assignment (Fin 19) (fun _ => Bool)) :
    σ ∈ witnessCSP.violSet c ↔ ∀ v ∈ witnessVbl c, σ v = false := by
  rw [CSPFormula.mem_violSet_iff]
  constructor
  · intro h v hv
    cases hσ : σ v with
    | false => rfl
    | true =>
      have hsat := (witnessCSP_satisfies_iff c σ).mpr ⟨v, hv, hσ⟩
      rw [hsat] at h; exact Bool.noConfusion h
  · intro h
    cases hsat : witnessCSP.satisfies c σ with
    | false => rfl
    | true =>
      obtain ⟨v, hv, hvtrue⟩ := (witnessCSP_satisfies_iff c σ).mp hsat
      rw [h v hv] at hvtrue; exact Bool.noConfusion hvtrue

/-- Every clause of `witnessCSP` has exactly `2^12` violating assignments. -/
lemma witnessCSP_violSet_card (c : Fin 3) : (witnessCSP.violSet c).card = 2 ^ 12 := by
  set Sc : Finset (Fin 19) := Finset.univ \ witnessVbl c
  have hSc_card : Sc.card = 12 := by dsimp only [Sc]; fin_cases c <;> decide
  let e : ↥(witnessCSP.violSet c) ≃ (↥Sc → Bool) :=
    { toFun := fun ⟨σ, _⟩ v => σ v.1
      invFun := fun f =>
        ⟨fun v => if hv : v ∈ Sc then f ⟨v, hv⟩ else false, by
          rw [witnessCSP_mem_violSet_iff]
          intro v hv
          exact dite_eq_right (fun hmem => (Finset.mem_sdiff.mp hmem).2 hv)⟩
      left_inv := fun ⟨σ, hσ⟩ => by
        apply Subtype.ext; funext v; dsimp only
        by_cases hv : v ∈ Sc
        · exact dite_eq_left hv
        · rw [dite_eq_right hv]
          have hmem : v ∈ witnessVbl c := by
            by_contra hnot; exact hv (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩)
          exact ((witnessCSP_mem_violSet_iff c σ).mp hσ v hmem).symm
      right_inv := fun f => by funext v; exact dite_eq_left v.2 }
  have hcard_eq : Fintype.card ↥(witnessCSP.violSet c) = Fintype.card (↥Sc → Bool) :=
    Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    hSc_card] at hcard_eq
  exact hcard_eq

/-- Every clause of `witnessCSP` has violation probability exactly `1 / 128`. -/
lemma witnessCSP_violProb (c : Fin 3) : witnessCSP.violProb c = 1 / 128 := by
  unfold CSPFormula.violProb uniformProb
  rw [witnessCSP_violSet_card c, card_bool_assignment 19]
  norm_num

/-- The dependency graph of `witnessCSP` is the nontrivial path `0 - 1 - 2`. -/
lemma witnessCSP_depGraph_adj :
    (witnessCSP.depGraph Finset.univ).Adj 0 1 ∧
    (witnessCSP.depGraph Finset.univ).Adj 1 2 ∧
    ¬(witnessCSP.depGraph Finset.univ).Adj 0 2 := by
  refine ⟨⟨Finset.mem_univ _, Finset.mem_univ _, by decide, ⟨6, by decide⟩⟩,
    ⟨Finset.mem_univ _, Finset.mem_univ _, by decide, ⟨12, by decide⟩⟩, ?_⟩
  rintro ⟨_, _, _, ⟨v, hv⟩⟩
  have hemp : witnessVbl 0 ∩ witnessVbl 2 = ∅ := by decide
  dsimp only [witnessCSP] at hv
  rw [hemp] at hv
  exact Finset.notMem_empty v hv

/-- Maximum dependency degree of `witnessCSP` is bounded by `D = 2`. -/
lemma witnessCSP_depDeg_le (c : Fin 3) : witnessCSP.depDeg Finset.univ c ≤ 2 := by
  unfold CSPFormula.depDeg
  have hsub : Finset.univ.filter (fun c' : Fin 3 => (witnessCSP.depGraph Finset.univ).Adj c c') ⊆
      Finset.univ.erase c := by
    intro c' hc'
    rcases (Finset.mem_filter.mp hc').2 with ⟨_, _, hne, _⟩
    exact Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ c'⟩
  calc (Finset.univ.filter
        (fun c' : Fin 3 => (witnessCSP.depGraph Finset.univ).Adj c c')).card
      ≤ (Finset.univ.erase c).card := Finset.card_le_card hsub
    _ = 2 := by fin_cases c <;> decide

/-- Clause `1` has dependency degree exactly `2` in `witnessCSP`. -/
lemma witnessCSP_depDeg_one : witnessCSP.depDeg Finset.univ 1 = 2 := by
  obtain ⟨h01, h12, _⟩ := witnessCSP_depGraph_adj
  have hfilter : Finset.univ.filter
      (fun c' : Fin 3 => (witnessCSP.depGraph Finset.univ).Adj 1 c') =
      ({0, 2} : Finset (Fin 3)) := by
    ext c'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases c'
    · exact ⟨fun _ => Or.inl rfl, fun _ => h01.symm⟩
    · exact ⟨fun ⟨_, _, hne, _⟩ => (hne rfl).elim,
        by rintro (h | h) <;> exact absurd h (by decide)⟩
    · exact ⟨fun _ => Or.inr rfl, fun _ => h12⟩
  unfold CSPFormula.depDeg
  rw [hfilter]
  decide

/-- `witnessCSP` satisfies **Condition 1.1** (`cond:sym-counting-LLL`, `4 e p (D + 1)^2 ≤ 1`)
with `p = 1 / 128` and `D = 2`. -/
theorem witnessCSP_satisfiesCountingLLL :
    witnessCSP.SatisfiesCountingLLL Finset.univ (1 / 128) 2 where
  p_nonneg := by norm_num
  one_le_D := by decide
  depDeg_le c _ := witnessCSP_depDeg_le c
  violProb_le c _ := (witnessCSP_violProb c).le
  lll := by
    unfold CountingLLLCondition
    linarith [Real.exp_one_lt_d9]

/-- `{0, 2}` is a nontrivial `2`-tree of size `2` in `witnessCSP` rooted at clause `0`. -/
theorem witnessCSP_nontrivial_twoTree :
    ({0, 2} : Finset (Fin 3)) ∈ witnessCSP.twoTrees Finset.univ 0 ∧
      ({0, 2} : Finset (Fin 3)).card = 2 := by
  obtain ⟨h01, h12, h02⟩ := witnessCSP_depGraph_adj
  refine ⟨?_, by decide⟩
  simp only [CSPFormula.twoTrees, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨Finset.subset_univ _, by decide, ⟨0, by decide⟩, ?_, ?_⟩
  · intro u hu v hv
    rcases Finset.mem_insert.mp hu with rfl | hu2
    · rcases Finset.mem_insert.mp hv with rfl | hv2
      · exact fun ⟨_, _, hne, _⟩ => hne rfl
      · rw [Finset.mem_singleton] at hv2; subst hv2; exact h02
    · rw [Finset.mem_singleton] at hu2; subst hu2
      rcases Finset.mem_insert.mp hv with rfl | hv2
      · exact fun h => h02 h.symm
      · rw [Finset.mem_singleton] at hv2; subst hv2; exact fun ⟨_, _, hne, _⟩ => hne rfl
  · have : Nonempty (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := ⟨⟨0, by decide⟩⟩
    have hreach : ∀ w : (({0, 2} : Finset (Fin 3)) : Set (Fin 3)),
        ((sqGraph (witnessCSP.depGraph Finset.univ)).induce
          (({0, 2} : Finset (Fin 3)) : Set (Fin 3))).Reachable ⟨0, by decide⟩ w := by
      intro w
      have hw : w.1 = 0 ∨ w.1 = 2 := by
        simpa only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] using w.2
      rcases hw with hw0 | hw2
      · rw [show (⟨0, by decide⟩ : (({0, 2} : Finset (Fin 3)) : Set (Fin 3))) = w from
          Subtype.ext hw0.symm]
      · have hadj : ((sqGraph (witnessCSP.depGraph Finset.univ)).induce
            (({0, 2} : Finset (Fin 3)) : Set (Fin 3))).Adj ⟨0, by decide⟩ w := by
          simp only [SimpleGraph.induce, SimpleGraph.comap_adj, Function.Embedding.subtype_apply,
            hw2]
          exact ⟨by decide, Or.inr ⟨1, h01, h12⟩⟩
        exact hadj.reachable
    exact ⟨fun u v => (hreach u).symm.trans (hreach v)⟩

/-- `witnessCSP` has strictly nontrivial solution count `0 < Z(univ) < 2^19`. -/
theorem witnessCSP_partitionFun_bounds :
    0 < witnessCSP.partitionFun Finset.univ ∧
      witnessCSP.partitionFun Finset.univ < 2 ^ 19 := by
  constructor
  · have hallTrue : (fun _ : Fin 19 => true) ∈ witnessCSP.solSet Finset.univ := by
      rw [CSPFormula.mem_solSet_iff]
      intro c _
      rw [witnessCSP_satisfies_iff]
      obtain ⟨v, hv⟩ := witnessCSP.vbl_nonempty c
      exact ⟨v, hv, rfl⟩
    exact Finset.card_pos.mpr ⟨fun _ => true, hallTrue⟩
  · have hnotMem : (fun _ : Fin 19 => false) ∉ witnessCSP.solSet Finset.univ := by
      intro hmem
      rw [CSPFormula.mem_solSet_iff] at hmem
      obtain ⟨_, _, hfalse⟩ :=
        (witnessCSP_satisfies_iff 0 (fun _ => false)).mp (hmem 0 (Finset.mem_univ 0))
      exact Bool.noConfusion hfalse
    have hssub : witnessCSP.solSet Finset.univ ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq =>
        hnotMem (by rw [heq]; exact Finset.mem_univ _)⟩
    have hlt := Finset.card_lt_card hssub
    rw [Finset.card_univ, card_bool_assignment 19] at hlt
    exact hlt

/-- **Non-vacuity witness for the main counting and sampling theorems**:
directly instantiates **Theorem 1.2** (`thm:fptas-counting-LLL`,
`deterministic_approximate_counting`), **Theorem 1.3** (`thm:fpras-counting-LLL`,
`randomized_approximate_counting`), **Lemma 6.2** (`lem:samp-insert-erase-completed`,
`updatePMF_correctness_and_efficiency`), and **Theorem 1.4** (`thm:fpaus-sampling-LLL`,
`exact_sampling_near_linear_time`) under **Condition 1.1** (`cond:sym-counting-LLL`) on the
non-degenerate witness `witnessCSP`. -/
theorem witness_satisfies_main_theorems :
    let 𝒞 : Finset (Fin 3) := Finset.univ
    let Z : ℝ := (witnessCSP.partitionFun 𝒞 : ℝ)
    let ε : ℝ := 1 / 2
    ((1 - ε) * Z ≤ (detCountAlg witnessCSP 𝒞 ε).run witnessCSP.evalOracle ∧
      (detCountAlg witnessCSP 𝒞 ε).run witnessCSP.evalOracle ≤ (1 + ε) * Z) ∧
    (pmfProb (randCountTruncPMF witnessCSP 𝒞 2 7 ε)
      (fun s => (1 - ε) * Z ≤ s.val ∧ s.val ≤ (1 + ε) * Z) ≥ 13 / 16) ∧
    (∀ Y : Assignment (Fin 19) (fun _ => Bool),
      ∑ X : Assignment (Fin 19) (fun _ => Bool),
        witnessCSP.solMeasure (𝒞.erase 0) X *
          pmfProb (updatePMF witnessCSP 𝒞 0 true X) (fun s => s.val = Y) =
        witnessCSP.solMeasure 𝒞 Y) ∧
    (∀ Y : Assignment (Fin 19) (fun _ => Bool),
      pmfProb (exactSamplerPMF witnessCSP 𝒞) (fun s => s.val = Y) =
        witnessCSP.solMeasure 𝒞 Y) ∧
    HasFiniteCost (exactSamplerPMF witnessCSP 𝒞) := by
  intro 𝒞 Z ε
  obtain ⟨h1_lo, h1_hi, _⟩ := deterministic_approximate_counting witnessCSP (𝒞 := 𝒞)
    (p := (1 / 128 : ℝ)) (q := 2) (k := 7) (D := 2)
    witnessCSP_satisfiesCountingLLL (by decide) (by decide)
    (fun _ => by rw [Fintype.card_bool])
    (fun c _ => (witnessCSP_vbl_card c).le)
    (ε := ε) (by norm_num [ε]) (by norm_num [ε])
  obtain ⟨h2_prob, _, _⟩ := randomized_approximate_counting witnessCSP (𝒞 := 𝒞)
    (p := (1 / 128 : ℝ)) (ε := ε) (D := 2) (k := 7)
    witnessCSP_satisfiesCountingLLL (by decide)
    (fun c _ => (witnessCSP_vbl_card c).le)
    (by norm_num [ε]) (by norm_num [ε])
  have h3 := updatePMF_correctness_and_efficiency witnessCSP (𝒞 := 𝒞)
    (p := (1 / 128 : ℝ)) (D := 2) (k := 7)
    witnessCSP_satisfiesCountingLLL (by decide)
    (fun c _ => (witnessCSP_vbl_card c).le)
    𝒞 Finset.Subset.rfl 0 (Finset.mem_univ 0)
  obtain ⟨h4_law, h4_fin, _, _⟩ := exact_sampling_near_linear_time witnessCSP (𝒞 := 𝒞)
    (p := (1 / 128 : ℝ)) (D := 2) (k := 7)
    witnessCSP_satisfiesCountingLLL (by decide)
    (fun c _ => (witnessCSP_vbl_card c).le)
  exact ⟨⟨h1_lo, h1_hi⟩, h2_prob, h3.insert_transport, h4_law, h4_fin⟩

end NonVacuityWitness

end Papers.arxiv_2608_08616
