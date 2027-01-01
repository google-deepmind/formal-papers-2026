/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.Bridge.AsymptoticsCore
public import Papers.arxiv_2608_30945.RAM.Bridge.AsymptoticsFlow

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Asymptotic running-time bounds for Propositions 3.2, 3.6 and 5.9

This module is the entry point for the asymptotic running-time lemmas used by the word-RAM
proofs of Propositions 3.2, 3.6 and 5.9. It re-exports:
* `Papers.arxiv_2608_30945.RAM.Bridge.AsymptoticsCore`: change of variable, logarithm
  absorption, and closure lemmas;
* `Papers.arxiv_2608_30945.RAM.Bridge.AsymptoticsFlow`: flow-instance size predicates, per-call
  `MinCostFlow.timeBound` lemmas, and the asymptotic lemmas for Propositions 3.2 and 3.6;

and proves the asymptotic running-time lemma for **Proposition 5.9** (`exists_prop59_time_bound`)
together with its call-structure hypothesis `Prop59Calls` and elementary algebraic helpers
(`prop59_sq_add_le`, `prop59_round_linear_le`).

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM

open Filter Topology MinCostFlow

/-! ## Proposition 5.9: call structure and algebraic helpers -/

/-- The flow calls made during a run of Algorithm 4 (Proposition 5.9) on a graph with `n`
vertices, `m` edges, `k` terminals and maximum non-terminal weight `wMax`, with call-count
multipliers `cRound` and `cEss`. -/
structure Prop59Calls (cRound cEss n m k wMax : ℕ)
    (topMatchCalls roundMatchCalls essCalls splitCalls : List MinCostFlow.Instance) : Prop where
  /-- At most `n + m + 1` top-level matching tests (one per recursive call). -/
  topMatch_length : topMatchCalls.length ≤ n + m + 1
  /-- Each top-level matching test satisfies `MatchingFlowSize`. -/
  topMatch_size : ∀ I ∈ topMatchCalls, MatchingFlowSize I n m k
  /-- At most `cRound * k * (min k m) ^ 2` matching tests inside `RoundAndRemove`. -/
  roundMatch_length : roundMatchCalls.length ≤ cRound * k * (min k m) ^ 2
  /-- Each `RoundAndRemove` matching test satisfies `MatchingFlowSize`. -/
  roundMatch_size : ∀ I ∈ roundMatchCalls, MatchingFlowSize I n m k
  /-- At most `cEss * m * (n + 1) * (k + 1)` essential-terminal calls in Operation (iii). -/
  ess_length : essCalls.length ≤ cEss * m * (n + 1) * (k + 1)
  /-- Each essential-terminal call in Operation (iii) satisfies `CompactEssentialFlowSize`. -/
  ess_size : ∀ I ∈ essCalls, CompactEssentialFlowSize I m
  /-- At most `m + 1` min-cost split-assignment calls in Operation (iii). -/
  split_length : splitCalls.length ≤ m + 1
  /-- Each min-cost split-assignment call satisfies `SplitCostFlowSize`. -/
  split_size : ∀ I ∈ splitCalls, SplitCostFlowSize I n k wMax

/-- Elementary bound `(n + m + 1) ^ 2 ≤ 2 * (n + 1) * (k + 1) * (m + 2) ^ 2` under `n ≤ k + m`,
used to absorb condition-check and Operations (i)–(ii) work in Proposition 5.9. -/
theorem prop59_sq_add_le {n m k : ℕ} (hn : n ≤ k + m) :
    ((n : ℝ) + m + 1) ^ 2 ≤ 2 * ((n : ℝ) + 1) * ((k : ℝ) + 1) * ((m : ℝ) + 2) ^ 2 := by
  have h1 : n + m + 1 ≤ (n + 1) * (m + 2) := by
    have : (n + 1) * (m + 2) = n * m + 2 * n + m + 2 := by ring
    omega
  have h2 : n + m + 1 ≤ 2 * (k + 1) * (m + 2) := by
    have : 2 * (k + 1) * (m + 2) = 2 * k * m + 4 * k + 2 * m + 4 := by ring
    omega
  have hmul : (n + m + 1) ^ 2 ≤ 2 * (n + 1) * (k + 1) * (m + 2) ^ 2 := by
    calc (n + m + 1) ^ 2 = (n + m + 1) * (n + m + 1) := sq _
      _ ≤ ((n + 1) * (m + 2)) * (2 * (k + 1) * (m + 2)) := Nat.mul_le_mul h1 h2
      _ = 2 * (n + 1) * (k + 1) * (m + 2) ^ 2 := by ring
  exact_mod_cast hmul

/-- Elementary bound `k * (min k m) ^ 2 * (n + m) ≤ 2 * (n + 1) * (k + 1) * (m + 2) ^ 2` under
`k ≤ n`, used to absorb linear work in `RoundAndRemove`. -/
theorem prop59_round_linear_le {n m k : ℕ} (hk : k ≤ n) :
    (k : ℝ) * ((min k m : ℕ) : ℝ) ^ 2 * ((n : ℝ) + m) ≤
      2 * ((n : ℝ) + 1) * ((k : ℝ) + 1) * ((m : ℝ) + 2) ^ 2 := by
  have hmin_m : min k m ≤ m := min_le_right k m
  have hmin_n : min k m ≤ n := le_trans (min_le_left k m) hk
  have h1 : k * (min k m) ^ 2 * n ≤ (n + 1) * (k + 1) * (m + 2) ^ 2 := by
    have hsq : (min k m) ^ 2 ≤ (m + 2) ^ 2 :=
      Nat.pow_le_pow_left (le_trans hmin_m (Nat.le_add_right m 2)) 2
    calc k * (min k m) ^ 2 * n = n * k * (min k m) ^ 2 := by ring
      _ ≤ (n + 1) * (k + 1) * (m + 2) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ n) (Nat.le_succ k)) hsq
  have h2 : k * (min k m) ^ 2 * m ≤ (n + 1) * (k + 1) * (m + 2) ^ 2 := by
    have hsq : (min k m) ^ 2 ≤ n * m := by
      calc (min k m) ^ 2 = min k m * min k m := sq _
        _ ≤ n * m := Nat.mul_le_mul hmin_n hmin_m
    have h3 : k * (min k m) ^ 2 * m ≤ n * k * m ^ 2 := by
      calc k * (min k m) ^ 2 * m ≤ k * (n * m) * m :=
            Nat.mul_le_mul_right m (Nat.mul_le_mul_left k hsq)
        _ = n * k * m ^ 2 := by ring
    exact le_trans h3 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ n) (Nat.le_succ k))
      (Nat.pow_le_pow_left (Nat.le_add_right m 2) 2))
  have htot : k * (min k m) ^ 2 * (n + m) ≤ 2 * (n + 1) * (k + 1) * (m + 2) ^ 2 := by
    calc k * (min k m) ^ 2 * (n + m)
        = k * (min k m) ^ 2 * n + k * (min k m) ^ 2 * m := by ring
      _ ≤ (n + 1) * (k + 1) * (m + 2) ^ 2 + (n + 1) * (k + 1) * (m + 2) ^ 2 :=
          Nat.add_le_add h1 h2
      _ = 2 * (n + 1) * (k + 1) * (m + 2) ^ 2 := by ring
  exact_mod_cast htot

/-- Bound `√k * log (k + 2) ≤ 2 * (k + 1)` for all `k : ℕ`. -/
private theorem sqrt_mul_log_add_two_le (k : ℕ) :
    Real.sqrt (k : ℝ) * Real.log ((k : ℝ) + 2) ≤ 2 * ((k : ℝ) + 1) := by
  have hk2_pos : 0 < (k : ℝ) + 2 := by positivity
  have hsq_pos : 0 < Real.sqrt ((k : ℝ) + 2) := Real.sqrt_pos.mpr hk2_pos
  have hlog_le : Real.log ((k : ℝ) + 2) ≤ 2 * Real.sqrt ((k : ℝ) + 2) := by
    have h1 : Real.log ((k : ℝ) + 2) = 2 * Real.log (Real.sqrt ((k : ℝ) + 2)) := by
      have := Real.log_pow (Real.sqrt ((k : ℝ) + 2)) 2
      rw [Real.sq_sqrt (le_of_lt hk2_pos)] at this
      simpa only [Nat.cast_ofNat] using this
    have h2 : Real.log (Real.sqrt ((k : ℝ) + 2)) ≤ Real.sqrt ((k : ℝ) + 2) - 1 :=
      Real.log_le_sub_one_of_pos hsq_pos
    linarith
  have hmul : Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) + 2) ≤ (k : ℝ) + 1 := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg k)]
    have hle : (k : ℝ) * ((k : ℝ) + 2) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
    calc Real.sqrt ((k : ℝ) * ((k : ℝ) + 2)) ≤ Real.sqrt (((k : ℝ) + 1) ^ 2) :=
          Real.sqrt_le_sqrt hle
      _ = (k : ℝ) + 1 := Real.sqrt_sq (by positivity)
  calc Real.sqrt (k : ℝ) * Real.log ((k : ℝ) + 2)
      ≤ Real.sqrt (k : ℝ) * (2 * Real.sqrt ((k : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left hlog_le (Real.sqrt_nonneg _)
    _ = 2 * (Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) + 2)) := by ring
    _ ≤ 2 * ((k : ℝ) + 1) := mul_le_mul_of_nonneg_left hmul (by norm_num)

/-- Small-`k` case of `min_sq_mul_log_le` (`k ≤ (m + 2) ^ 2`). -/
private theorem min_sq_mul_log_le_small {n m k : ℕ} (hk : k ≤ n) (hkm : k ≤ (m + 2) ^ 2) :
    ((min k m : ℕ) : ℝ) ^ 2 * Real.log ((k : ℝ) + 2) ≤
      6 * ((n : ℝ) + 1) * ((m : ℝ) + 2) ^ (1 + logExp m) := by
  have hk2 : k + 2 ≤ (m + 2) ^ 3 := by
    have h1 : 2 ≤ (m + 2) ^ 2 := by
      calc 2 ≤ m + 2 := by omega
        _ ≤ (m + 2) * (m + 2) := Nat.le_mul_self _
        _ = (m + 2) ^ 2 := (sq _).symm
    have h2 : 2 * (m + 2) ^ 2 ≤ (m + 2) * (m + 2) ^ 2 := Nat.mul_le_mul_right _ (by omega)
    have h3 : (m + 2) * (m + 2) ^ 2 = (m + 2) ^ 3 := by ring
    omega
  have hlogk : Real.log ((k : ℝ) + 2) ≤ 6 * ((m : ℝ) + 2) ^ logExp m := by
    have hk2R : (k : ℝ) + 2 ≤ ((m : ℝ) + 2) ^ 3 := by exact_mod_cast hk2
    have h1 : Real.log ((k : ℝ) + 2) ≤ 3 * Real.log ((m : ℝ) + 2) := by
      calc Real.log ((k : ℝ) + 2) ≤ Real.log (((m : ℝ) + 2) ^ 3) :=
            Real.log_le_log (by positivity) hk2R
        _ = ((3 : ℕ) : ℝ) * Real.log ((m : ℝ) + 2) := Real.log_pow _ 3
        _ = 3 * Real.log ((m : ℝ) + 2) := by norm_num
    linarith [log_add_two_le_rpow m]
  have hmin_sq : ((min k m : ℕ) : ℝ) ^ 2 ≤ ((n : ℝ) + 1) * ((m : ℝ) + 2) := by
    have h1 : (min k m) ^ 2 ≤ (n + 1) * (m + 2) := by
      calc (min k m) ^ 2 = min k m * min k m := sq _
        _ ≤ n * m := Nat.mul_le_mul (le_trans (min_le_left k m) hk) (min_le_right k m)
        _ ≤ (n + 1) * (m + 2) := Nat.mul_le_mul (Nat.le_succ n) (Nat.le_add_right m 2)
    exact_mod_cast h1
  have hmul := mul_le_mul hmin_sq hlogk (le_of_lt (log_add_two_pos k)) (by positivity)
  have hrpow : ((m : ℝ) + 2) * ((m : ℝ) + 2) ^ logExp m = ((m : ℝ) + 2) ^ (1 + logExp m) := by
    calc ((m : ℝ) + 2) * ((m : ℝ) + 2) ^ logExp m
        = ((m : ℝ) + 2) ^ (1 : ℝ) * ((m : ℝ) + 2) ^ logExp m := by rw [Real.rpow_one]
      _ = ((m : ℝ) + 2) ^ (1 + logExp m) := rpow_mul_rpow_add_two m 1 (logExp m)
  calc ((min k m : ℕ) : ℝ) ^ 2 * Real.log ((k : ℝ) + 2)
      ≤ (((n : ℝ) + 1) * ((m : ℝ) + 2)) * (6 * ((m : ℝ) + 2) ^ logExp m) := hmul
    _ = 6 * ((n : ℝ) + 1) * (((m : ℝ) + 2) * ((m : ℝ) + 2) ^ logExp m) := by ring
    _ = 6 * ((n : ℝ) + 1) * ((m : ℝ) + 2) ^ (1 + logExp m) := by rw [hrpow]

/-- Large-`k` case of `min_sq_mul_log_le` (`(m + 2) ^ 2 < k`). -/
private theorem min_sq_mul_log_le_large {n m k : ℕ} (hk : k ≤ n) (hlt : (m + 2) ^ 2 < k) :
    ((min k m : ℕ) : ℝ) ^ 2 * Real.log ((k : ℝ) + 2) ≤
      6 * ((n : ℝ) + 1) * ((m : ℝ) + 2) ^ (1 + logExp m) := by
  have hm2_le_sq : (m : ℝ) + 2 ≤ Real.sqrt (k : ℝ) := by
    have hR : ((m : ℝ) + 2) ^ 2 ≤ (k : ℝ) := by exact_mod_cast le_of_lt hlt
    calc (m : ℝ) + 2 = Real.sqrt (((m : ℝ) + 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt hR
  have hmin_le : ((min k m : ℕ) : ℝ) ^ 2 ≤ ((m : ℝ) + 2) * Real.sqrt (k : ℝ) := by
    have h1 : ((min k m : ℕ) : ℝ) ≤ (m : ℝ) + 2 := by
      have : min k m ≤ m + 2 := le_trans (min_le_right k m) (Nat.le_add_right m 2)
      exact_mod_cast this
    calc ((min k m : ℕ) : ℝ) ^ 2 = ((min k m : ℕ) : ℝ) * ((min k m : ℕ) : ℝ) := sq _
      _ ≤ ((m : ℝ) + 2) * ((m : ℝ) + 2) := mul_le_mul h1 h1 (Nat.cast_nonneg _) (by positivity)
      _ ≤ ((m : ℝ) + 2) * Real.sqrt (k : ℝ) := mul_le_mul_of_nonneg_left hm2_le_sq (by positivity)
  have hsq_log : Real.sqrt (k : ℝ) * Real.log ((k : ℝ) + 2) ≤ 2 * ((n : ℝ) + 1) := by
    have hkR : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk
    linarith [sqrt_mul_log_add_two_le k]
  have hr := add_two_le_rpow_one_add m (logExp_nonneg m)
  have h1 := mul_le_mul_of_nonneg_right hmin_le (le_of_lt (log_add_two_pos k))
  have h2 := mul_le_mul_of_nonneg_left hsq_log (by positivity : (0 : ℝ) ≤ (m : ℝ) + 2)
  have h4 := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ 2 * ((n : ℝ) + 1))
  have h5 : 0 ≤ ((n : ℝ) + 1) * ((m : ℝ) + 2) ^ (1 + logExp m) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
  linarith

/-- Key inequality absorbing the `log (k + 2)` factor from `RoundAndRemove` matching tests:
`(min k m) ^ 2 * log (k + 2) ≤ 6 * (n + 1) * (m + 2) ^ (1 + logExp m)` whenever `k ≤ n`. -/
private theorem min_sq_mul_log_le {n m k : ℕ} (hk : k ≤ n) :
    ((min k m : ℕ) : ℝ) ^ 2 * Real.log ((k : ℝ) + 2) ≤
      6 * ((n : ℝ) + 1) * ((m : ℝ) + 2) ^ (1 + logExp m) := by
  by_cases hkm : k ≤ (m + 2) ^ 2
  · exact min_sq_mul_log_le_small hk hkm
  · exact min_sq_mul_log_le_large hk (Nat.lt_of_not_ge hkm)

/-! ## Proposition 5.9: per-category call bounds -/

/-- Per-category bound for the top-level matching calls in Proposition 5.9. -/
private theorem prop59_top_match_le {K K_m : ℝ} {ε ε_m : ℕ → ℝ}
    (hKm : 0 ≤ K_m) (hεm : ∀ x, 0 ≤ ε_m x)
    (hmatch : ∀ I n m k, MatchingFlowSize I n m k →
      timeBound K ε I ≤ K_m * (((n : ℝ) + 2) +
        ((m : ℝ) + 2) ^ (1 + ε_m m) * Real.log ((k : ℝ) + 2)))
    {topMatchCalls : List MinCostFlow.Instance} {n m k : ℕ}
    (hn : n ≤ k + m) (hlen : topMatchCalls.length ≤ n + m + 1)
    (hsz : ∀ I ∈ topMatchCalls, MatchingFlowSize I n m k) :
    (topMatchCalls.map (timeBound K ε)).sum ≤
      (3 * K_m) * (((n : ℝ) + 1) * ((k : ℝ) + 1) * ((m : ℝ) + 2) ^ (2 + ε_m m)) := by
  have hsum := list_sum_le_length_mul topMatchCalls (timeBound K ε)
    (fun I hI => hmatch I n m k (hsz I hI))
  have hlenR : (topMatchCalls.length : ℝ) ≤ ((n : ℝ) + 1) * ((m : ℝ) + 2) := by
    have h1 : topMatchCalls.length ≤ (n + 1) * (m + 2) := by
      have : (n + 1) * (m + 2) = n * m + 2 * n + m + 2 := by ring
      omega
    exact_mod_cast h1
  have hn2 : (n : ℝ) + 2 ≤ ((k : ℝ) + 1) * ((m : ℝ) + 2) := by
    have h1 : n + 2 ≤ (k + 1) * (m + 2) := by
      have : (k + 1) * (m + 2) = k * m + 2 * k + m + 2 := by ring
      omega
    exact_mod_cast h1
  have hlogk : Real.log ((k : ℝ) + 2) ≤ (k : ℝ) + 1 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2)
    linarith
  have hterm1 : (((n : ℝ) + 1) * ((m : ℝ) + 2)) * ((n : ℝ) + 2) ≤
      ((n : ℝ) + 1) * ((k : ℝ) + 1) * ((m : ℝ) + 2) ^ (2 + ε_m m) := by
    have hsq := sq_add_two_le_rpow_two_add m (hεm m)
    have h1 := mul_le_mul_of_nonneg_left hn2
      (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) * ((m : ℝ) + 2))
    have h2 := mul_le_mul_of_nonneg_left hsq
      (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) * ((k : ℝ) + 1))
    linarith
  have hterm2 : (((n : ℝ) + 1) * ((m : ℝ) + 2)) *
      (((m : ℝ) + 2) ^ (1 + ε_m m) * Real.log ((k : ℝ) + 2)) ≤
      ((n : ℝ) + 1) * ((k : ℝ) + 1) * ((m : ℝ) + 2) ^ (2 + ε_m m) := by
    have h1 := mul_le_mul_of_nonneg_left hlogk
      (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 2) (1 + ε_m m))
    calc (((n : ℝ) + 1) * ((m : ℝ) + 2)) *
          (((m : ℝ) + 2) ^ (1 + ε_m m) * Real.log ((k : ℝ) + 2))
        ≤ (((n : ℝ) + 1) * ((m : ℝ) + 2)) * (((m : ℝ) + 2) ^ (1 + ε_m m) * ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((n : ℝ) + 1) * ((k : ℝ) + 1) * (((m : ℝ) + 2) * ((m : ℝ) + 2) ^ (1 + ε_m m)) := by ring
      _ = ((n : ℝ) + 1) * ((k : ℝ) + 1) * ((m : ℝ) + 2) ^ (2 + ε_m m) := by
          rw [mul_rpow_one_add_eq_two_add]
  have hcall_nn : 0 ≤ K_m * (((n : ℝ) + 2) +
      ((m : ℝ) + 2) ^ (1 + ε_m m) * Real.log ((k : ℝ) + 2)) :=
    mul_nonneg hKm (add_nonneg (by positivity)
      (mul_nonneg (Real.rpow_nonneg (by positivity) _) (le_of_lt (log_add_two_pos k))))
  have h1 := le_trans hsum (mul_le_mul_of_nonneg_right hlenR hcall_nn)
  have htarget_nn : 0 ≤ K_m * (((n : ℝ) + 1) * ((k : ℝ) + 1) * ((m : ℝ) + 2) ^ (2 + ε_m m)) :=
    mul_nonneg hKm (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
  have h2 := mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hKm
  linarith

/-- Per-category bound for the `RoundAndRemove` matching calls in Proposition 5.9. -/
private theorem prop59_round_match_le {K K_m : ℝ} {ε ε_m : ℕ → ℝ} {cRound : ℕ}
    (hKm : 0 ≤ K_m) (hεm : ∀ x, 0 ≤ ε_m x)
    (hmatch : ∀ I n m k, MatchingFlowSize I n m k →
      timeBound K ε I ≤ K_m * (((n : ℝ) + 2) +
        ((m : ℝ) + 2) ^ (1 + ε_m m) * Real.log ((k : ℝ) + 2)))
    {roundMatchCalls : List MinCostFlow.Instance} {n m k : ℕ}
    (hk : k ≤ n) (hlen : roundMatchCalls.length ≤ cRound * k * (min k m) ^ 2)
    (hsz : ∀ I ∈ roundMatchCalls, MatchingFlowSize I n m k) :
    (roundMatchCalls.map (timeBound K ε)).sum ≤
      (8 * (cRound : ℝ) * K_m) *
        (((n : ℝ) + 1) * ((k : ℝ) + 1) * ((m : ℝ) + 2) ^ (2 + (ε_m m + logExp m))) := by
  have hsum := list_sum_le_length_mul roundMatchCalls (timeBound K ε)
    (fun I hI => hmatch I n m k (hsz I hI))
  have hlenR : (roundMatchCalls.length : ℝ) ≤
      (cRound : ℝ) * ((k : ℝ) + 1) * ((min k m : ℕ) : ℝ) ^ 2 := by
    have h1 : roundMatchCalls.length ≤ cRound * (k + 1) * (min k m) ^ 2 :=
      le_trans hlen (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left cRound (Nat.le_succ k)))
    exact_mod_cast h1
  have hcall_nn : 0 ≤ K_m * (((n : ℝ) + 2) +
      ((m : ℝ) + 2) ^ (1 + ε_m m) * Real.log ((k : ℝ) + 2)) :=
    mul_nonneg hKm (add_nonneg (by positivity)
      (mul_nonneg (Real.rpow_nonneg (by positivity) _) (le_of_lt (log_add_two_pos k))))
  have h1 := le_trans hsum (mul_le_mul_of_nonneg_right hlenR hcall_nn)
  have hterm1 : ((min k m : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 2) ≤
      2 * ((n : ℝ) + 1) * ((m : ℝ) + 2) ^ (2 + (ε_m m + logExp m)) := by
    have hm2 : ((min k m : ℕ) : ℝ) ^ 2 ≤ ((m : ℝ) + 2) ^ 2 := by
      have : (min k m) ^ 2 ≤ (m + 2) ^ 2 :=
        Nat.pow_le_pow_left (le_trans (min_le_right k m) (Nat.le_add_right m 2)) 2
      exact_mod_cast this
    have hn2 : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) := by linarith
    have hsq := sq_add_two_le_rpow_two_add m (add_nonneg (hεm m) (logExp_nonneg m))
    have ha := mul_le_mul hm2 hn2 (by positivity) (by positivity)
    have hb := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 * ((n : ℝ) + 1))
    linarith
  have hterm2 : ((min k m : ℕ) : ℝ) ^ 2 *
      (((m : ℝ) + 2) ^ (1 + ε_m m) * Real.log ((k : ℝ) + 2)) ≤
      6 * ((n : ℝ) + 1) * ((m : ℝ) + 2) ^ (2 + (ε_m m + logExp m)) := by
    have hml := min_sq_mul_log_le (m := m) hk
    have hrpow : ((m : ℝ) + 2) ^ (1 + logExp m) * ((m : ℝ) + 2) ^ (1 + ε_m m) =
        ((m : ℝ) + 2) ^ (2 + (ε_m m + logExp m)) := by
      rw [rpow_mul_rpow_add_two]
      congr 1
      ring
    calc ((min k m : ℕ) : ℝ) ^ 2 * (((m : ℝ) + 2) ^ (1 + ε_m m) * Real.log ((k : ℝ) + 2))
        = (((min k m : ℕ) : ℝ) ^ 2 * Real.log ((k : ℝ) + 2)) * ((m : ℝ) + 2) ^ (1 + ε_m m) := by
          ring
      _ ≤ (6 * ((n : ℝ) + 1) * ((m : ℝ) + 2) ^ (1 + logExp m)) *
            ((m : ℝ) + 2) ^ (1 + ε_m m) :=
          mul_le_mul_of_nonneg_right hml (Real.rpow_nonneg (by positivity) (1 + ε_m m))
      _ = 6 * ((n : ℝ) + 1) * (((m : ℝ) + 2) ^ (1 + logExp m) * ((m : ℝ) + 2) ^ (1 + ε_m m)) := by
          ring
      _ = 6 * ((n : ℝ) + 1) * ((m : ℝ) + 2) ^ (2 + (ε_m m + logExp m)) := by rw [hrpow]
  have hadd := mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg cRound) (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)) hKm)
  linarith

/-- Per-category bound for the Operation (iii) essential-terminal calls in Proposition 5.9. -/
private theorem prop59_ess_le {K K_e : ℝ} {ε ε_e : ℕ → ℝ} {cEss : ℕ}
    (hKe : 0 ≤ K_e)
    (hess : ∀ I m, CompactEssentialFlowSize I m →
      timeBound K ε I ≤ K_e * ((m : ℝ) + 2) ^ (1 + ε_e m))
    {essCalls : List MinCostFlow.Instance} {n m k : ℕ}
    (hlen : essCalls.length ≤ cEss * m * (n + 1) * (k + 1))
    (hsz : ∀ I ∈ essCalls, CompactEssentialFlowSize I m) :
    (essCalls.map (timeBound K ε)).sum ≤
      ((cEss : ℝ) * K_e) * (((n : ℝ) + 1) * ((k : ℝ) + 1) * ((m : ℝ) + 2) ^ (2 + ε_e m)) := by
  have hsum := list_sum_le_length_mul essCalls (timeBound K ε)
    (fun I hI => hess I m (hsz I hI))
  have hlenR : (essCalls.length : ℝ) ≤
      (cEss : ℝ) * ((n : ℝ) + 1) * ((k : ℝ) + 1) * ((m : ℝ) + 2) := by
    have h1 : essCalls.length ≤ cEss * (n + 1) * (k + 1) * (m + 2) := by
      calc essCalls.length ≤ cEss * m * (n + 1) * (k + 1) := hlen
        _ = cEss * (n + 1) * (k + 1) * m := by ring
        _ ≤ cEss * (n + 1) * (k + 1) * (m + 2) :=
            Nat.mul_le_mul_left _ (Nat.le_add_right m 2)
    exact_mod_cast h1
  have hcall_nn : 0 ≤ K_e * ((m : ℝ) + 2) ^ (1 + ε_e m) :=
    mul_nonneg hKe (Real.rpow_nonneg (by positivity) _)
  have h1 := le_trans hsum (mul_le_mul_of_nonneg_right hlenR hcall_nn)
  have h2 : ((cEss : ℝ) * ((n : ℝ) + 1) * ((k : ℝ) + 1) * ((m : ℝ) + 2)) *
      (K_e * ((m : ℝ) + 2) ^ (1 + ε_e m)) =
      ((cEss : ℝ) * K_e) * (((n : ℝ) + 1) * ((k : ℝ) + 1) *
        (((m : ℝ) + 2) * ((m : ℝ) + 2) ^ (1 + ε_e m))) := by ring
  rw [h2, mul_rpow_one_add_eq_two_add] at h1
  exact h1

/-- Per-category bound for the Operation (iii) min-cost split-assignment calls in
Proposition 5.9. -/
private theorem prop59_split_le {K K_s : ℝ} {ε ε_s : ℕ → ℝ}
    (hKs : 0 ≤ K_s)
    (hsplit : ∀ I n k wMax, k ≤ n → n ≤ n * k → SplitCostFlowSize I n k wMax →
      timeBound K ε I ≤ K_s * (((n : ℝ) * k + 2) ^ (1 + ε_s (n * k)) *
        Real.log ((n : ℝ) * wMax + 2) * Real.log ((n : ℝ) + 2)))
    {splitCalls : List MinCostFlow.Instance} {n m k wMax : ℕ}
    (hk : k ≤ n) (hnk : n ≤ n * k) (hlen : splitCalls.length ≤ m + 1)
    (hsz : ∀ I ∈ splitCalls, SplitCostFlowSize I n k wMax) :
    (splitCalls.map (timeBound K ε)).sum ≤
      K_s * (((m : ℝ) + 1) * ((n : ℝ) * k + 2) ^ (1 + ε_s (n * k)) *
        Real.log ((n : ℝ) * wMax + 2) * Real.log ((n : ℝ) + 2)) := by
  have hsum := list_sum_le_length_mul splitCalls (timeBound K ε)
    (fun I hI => hsplit I n k wMax hk hnk (hsz I hI))
  have hlenR : (splitCalls.length : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hlen
  have hcall_nn : 0 ≤ K_s * (((n : ℝ) * k + 2) ^ (1 + ε_s (n * k)) *
      Real.log ((n : ℝ) * wMax + 2) * Real.log ((n : ℝ) + 2)) :=
    mul_nonneg hKs (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (le_of_lt (by simpa only [Nat.cast_mul] using log_add_two_pos (n * wMax))))
      (le_of_lt (log_add_two_pos n)))
  have h1 := le_trans hsum (mul_le_mul_of_nonneg_right hlenR hcall_nn)
  linarith

/-- Lift a bound with exponent `2 + e₁` to `2 + e₂` whenever `e₁ ≤ e₂`. -/
private theorem lift_prop59_first_term {c e₁ e₂ : ℝ} {n m k : ℕ}
    (hc : 0 ≤ c) (he : e₁ ≤ e₂) :
    c * (((n : ℝ) + 1) * ((k : ℝ) + 1) * ((m : ℝ) + 2) ^ (2 + e₁)) ≤
      c * (((n : ℝ) + 1) * ((k : ℝ) + 1) * ((m : ℝ) + 2) ^ (2 + e₂)) :=
  mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (rpow_mono_exp m (add_le_add (le_refl (2 : ℝ)) he)) (by positivity))
    hc

/-- Lift a bound on the second Proposition 5.9 term from exponent `1 + e₁` to `1 + e₂`. -/
private theorem lift_prop59_second_term {c e₁ e₂ : ℝ} {n m k wMax : ℕ}
    (hc : 0 ≤ c) (he : e₁ ≤ e₂) :
    c * (((m : ℝ) + 1) * ((n : ℝ) * k + 2) ^ (1 + e₁) *
        Real.log ((n : ℝ) * wMax + 2) * Real.log ((n : ℝ) + 2)) ≤
      c * (((m : ℝ) + 1) * ((n : ℝ) * k + 2) ^ (1 + e₂) *
        Real.log ((n : ℝ) * wMax + 2) * Real.log ((n : ℝ) + 2)) := by
  have hexp : ((n : ℝ) * k + 2) ^ (1 + e₁) ≤ ((n : ℝ) * k + 2) ^ (1 + e₂) := by
    have hbase : (((n * k : ℕ) : ℝ) + 2) = (n : ℝ) * k + 2 := by push_cast; ring
    rw [← hbase]
    exact rpow_mono_exp (n * k) (add_le_add (le_refl (1 : ℝ)) he)
  have hlogs_nn : 0 ≤ Real.log ((n : ℝ) * wMax + 2) * Real.log ((n : ℝ) + 2) :=
    mul_nonneg (le_of_lt (by simpa only [Nat.cast_mul] using log_add_two_pos (n * wMax)))
      (le_of_lt (log_add_two_pos n))
  have hm := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)) hlogs_nn) hc
  linarith

/-- Bound the linear/quadratic overhead of Proposition 5.9 against the first target term. -/
private theorem prop59_linA_le {n m k : ℕ} {e : ℝ} (hn : n ≤ k + m) (he : 0 ≤ e) :
    ((n : ℝ) + m + 1) ^ 2 + ((n : ℝ) + 1) * ((k : ℝ) + 1) * ((m : ℝ) + 2) ^ 2 ≤
      3 * (((n : ℝ) + 1) * ((k : ℝ) + 1) * ((m : ℝ) + 2) ^ (2 + e)) := by
  have h1 := prop59_sq_add_le hn
  have h2 := mul_le_mul_of_nonneg_left (sq_add_two_le_rpow_two_add m he)
    (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) * ((k : ℝ) + 1))
  linarith

/-- Bound the polylogarithmic overhead of Proposition 5.9 against the second target term. -/
private theorem prop59_linB_le {n m k wMax : ℕ} {e : ℝ} (he : 0 ≤ e) :
    ((m : ℝ) + 1) * ((n : ℝ) * k + 2) *
      (Real.log ((n : ℝ) * wMax + 2) + Real.log ((n : ℝ) + 2)) ≤
      (2 * (Real.log 2)⁻¹) * (((m : ℝ) + 1) * ((n : ℝ) * k + 2) ^ (1 + e) *
        Real.log ((n : ℝ) * wMax + 2) * Real.log ((n : ℝ) + 2)) := by
  have h' : ((n : ℝ) * k + 2) * (Real.log ((n : ℝ) * wMax + 2) + Real.log ((n : ℝ) + 2)) ≤
      (2 * (Real.log 2)⁻¹) * (((n : ℝ) * k + 2) ^ (1 + e) *
        Real.log ((n : ℝ) * wMax + 2) * Real.log ((n : ℝ) + 2)) := by
    simpa only [Nat.cast_mul] using
      mul_log_add_log_le (a := n * k) (u := n * wMax) (v := n) he
  have hm1 := mul_le_mul_of_nonneg_left h' (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
  linarith

/-! ## Main theorem for Proposition 5.9 -/

/-- Combine the four per-category flow call bounds and overhead terms into the Proposition 5.9
target bound for fixed sub-polynomial witnesses. -/
private theorem prop59_combine_terms {K C₁ C₂ C₃ K_m K_e K_s : ℝ}
    {ε ε_m ε_e ε_s : ℕ → ℝ} {cRound cEss n m k wMax : ℕ}
    {topMatchCalls roundMatchCalls essCalls splitCalls : List MinCostFlow.Instance}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hm : SubpolyWitness (fun K' ε' => ∀ I n m k, MatchingFlowSize I n m k →
      timeBound K ε I ≤ K' * ((n : ℝ) + 2 + ((m : ℝ) + 2) ^ (1 + ε' m) * Real.log ((k : ℝ) + 2)))
      K_m ε_m)
    (he : SubpolyWitness (fun K' ε' => ∀ I m, CompactEssentialFlowSize I m →
      timeBound K ε I ≤ K' * ((m : ℝ) + 2) ^ (1 + ε' m)) K_e ε_e)
    (hs : SubpolyWitness (fun K' ε' => ∀ I n k wMax, k ≤ n → n ≤ n * k →
      SplitCostFlowSize I n k wMax →
      timeBound K ε I ≤ K' * (((n : ℝ) * k + 2) ^ (1 + ε' (n * k)) *
        Real.log ((n : ℝ) * wMax + 2) * Real.log ((n : ℝ) + 2))) K_s ε_s)
    (hk : k ≤ n) (hn : n ≤ k + m) (hnk : n ≤ n * k)
    (hcalls : Prop59Calls cRound cEss n m k wMax
      topMatchCalls roundMatchCalls essCalls splitCalls) :
    let ε' : ℕ → ℝ := fun x => max (max (ε_m x + logExp x) (ε_e x)) (ε_s x)
    let K' : ℝ := max 1 (max (C₁ * (3 * K_m + 8 * (cRound : ℝ) * K_m + (cEss : ℝ) * K_e) + 3 * C₂)
      (C₁ * K_s + C₃ * (2 * (Real.log 2)⁻¹)))
    C₁ * ((topMatchCalls.map (timeBound K ε)).sum + (roundMatchCalls.map (timeBound K ε)).sum +
          (essCalls.map (timeBound K ε)).sum + (splitCalls.map (timeBound K ε)).sum) +
      C₂ * (((n : ℝ) + m + 1) ^ 2 + ((n : ℝ) + 1) * ((k : ℝ) + 1) * ((m : ℝ) + 2) ^ 2) +
      C₃ * (((m : ℝ) + 1) * ((n : ℝ) * k + 2) *
        (Real.log ((n : ℝ) * wMax + 2) + Real.log ((n : ℝ) + 2))) ≤
      K' * (((n : ℝ) + 1) * ((k : ℝ) + 1) * ((m : ℝ) + 2) ^ (2 + ε' m) +
        ((m : ℝ) + 1) * ((n : ℝ) * k + 2) ^ (1 + ε' (n * k)) *
          Real.log ((n : ℝ) * wMax + 2) * Real.log ((n : ℝ) + 2)) := by
  intro ε' K'
  have hε'_nn : ∀ x, 0 ≤ ε' x := fun x =>
    le_trans (add_nonneg (hm.nonneg x) (logExp_nonneg x))
      (le_trans (le_max_left _ _) (le_max_left _ _))
  let Ka : ℝ := C₁ * (3 * K_m + 8 * (cRound : ℝ) * K_m + (cEss : ℝ) * K_e) + 3 * C₂
  let Kb : ℝ := C₁ * K_s + C₃ * (2 * (Real.log 2)⁻¹)
  let A : ℝ := ((n : ℝ) + 1) * ((k : ℝ) + 1) * ((m : ℝ) + 2) ^ (2 + ε' m)
  let B : ℝ := ((m : ℝ) + 1) * ((n : ℝ) * k + 2) ^ (1 + ε' (n * k)) *
    Real.log ((n : ℝ) * wMax + 2) * Real.log ((n : ℝ) + 2)
  have hA_nn : 0 ≤ A := mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
  have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (Real.rpow_nonneg (by positivity) _))
    (le_of_lt (by simpa only [Nat.cast_mul] using log_add_two_pos (n * wMax))))
    (le_of_lt (log_add_two_pos n))
  have htop : (topMatchCalls.map (timeBound K ε)).sum ≤ (3 * K_m) * A :=
    le_trans (prop59_top_match_le hm.nonneg_const hm.nonneg hm.bound hn
      hcalls.topMatch_length hcalls.topMatch_size)
      (lift_prop59_first_term (by linarith [hm.nonneg_const])
        (le_trans (le_add_of_nonneg_right (logExp_nonneg m))
          (le_trans (le_max_left _ _) (le_max_left _ _))))
  have hround : (roundMatchCalls.map (timeBound K ε)).sum ≤ (8 * (cRound : ℝ) * K_m) * A :=
    le_trans (prop59_round_match_le hm.nonneg_const hm.nonneg hm.bound hk
      hcalls.roundMatch_length hcalls.roundMatch_size)
      (lift_prop59_first_term (by positivity [hm.nonneg_const])
        (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hess : (essCalls.map (timeBound K ε)).sum ≤ ((cEss : ℝ) * K_e) * A :=
    le_trans (prop59_ess_le he.nonneg_const he.bound hcalls.ess_length hcalls.ess_size)
      (lift_prop59_first_term (mul_nonneg (Nat.cast_nonneg cEss) he.nonneg_const)
        (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hsplit : (splitCalls.map (timeBound K ε)).sum ≤ K_s * B :=
    le_trans (prop59_split_le hs.nonneg_const hs.bound hk hnk hcalls.split_length hcalls.split_size)
      (lift_prop59_second_term hs.nonneg_const (le_max_right _ _))
  have hflows := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add htop hround) hess) hsplit) hC₁
  have hc2 := mul_le_mul_of_nonneg_left (prop59_linA_le hn (hε'_nn m)) hC₂
  have hc3 := mul_le_mul_of_nonneg_left
    (prop59_linB_le (n := n) (m := m) (k := k) (wMax := wMax) (hε'_nn (n * k))) hC₃
  have ha : Ka * A ≤ K' * A :=
    mul_le_mul_of_nonneg_right (le_trans (le_max_left Ka Kb) (le_max_right 1 _)) hA_nn
  have hb : Kb * B ≤ K' * B :=
    mul_le_mul_of_nonneg_right (le_trans (le_max_right Ka Kb) (le_max_right 1 _)) hB_nn
  dsimp only [A, B, Ka, Kb] at hflows ha hb
  linarith

/-- Asymptotic bound for **Proposition 5.9**: combining the top-level matching calls,
`RoundAndRemove` matching calls, Operation (iii) essential-terminal calls, Operation (iii)
min-cost split-assignment calls, and linear/polylogarithmic overhead yields
`K' * ((n + 1) * (k + 1) * (m + 2) ^ (2 + ε' m) +`
`(m + 1) * (nk + 2) ^ (1 + ε' (nk)) * log (n wMax + 2) * log (n + 2))`. -/
theorem exists_prop59_time_bound {K C₁ C₂ C₃ : ℝ} {ε : ℕ → ℝ} (cRound cEss : ℕ)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ (K' : ℝ) (ε' : ℕ → ℝ), SubpolyWitness (fun K' ε' =>
      ∀ (topMatchCalls roundMatchCalls essCalls splitCalls : List MinCostFlow.Instance)
        (n m k wMax : ℕ),
        k ≤ n → n ≤ k + m → n ≤ n * k →
        Prop59Calls cRound cEss n m k wMax topMatchCalls roundMatchCalls essCalls splitCalls →
        C₁ * ((topMatchCalls.map (timeBound K ε)).sum +
              (roundMatchCalls.map (timeBound K ε)).sum +
              (essCalls.map (timeBound K ε)).sum +
              (splitCalls.map (timeBound K ε)).sum) +
          C₂ * (((n : ℝ) + m + 1) ^ 2 + ((n : ℝ) + 1) * ((k : ℝ) + 1) * ((m : ℝ) + 2) ^ 2) +
          C₃ * (((m : ℝ) + 1) * ((n : ℝ) * k + 2) *
            (Real.log ((n : ℝ) * wMax + 2) + Real.log ((n : ℝ) + 2))) ≤
          K' * (((n : ℝ) + 1) * ((k : ℝ) + 1) * ((m : ℝ) + 2) ^ (2 + ε' m) +
            ((m : ℝ) + 1) * ((n : ℝ) * k + 2) ^ (1 + ε' (n * k)) *
              Real.log ((n : ℝ) * wMax + 2) * Real.log ((n : ℝ) + 2))) K' ε' := by
  obtain ⟨K_m, ε_m, hm⟩ := exists_timeBound_matching (K := K) hε
  obtain ⟨K_e, ε_e, he⟩ := exists_timeBound_essential_compact (K := K) hε
  obtain ⟨K_s, ε_s, hs⟩ := exists_timeBound_splitCost (K := K) hε
  let ε' : ℕ → ℝ := fun x => max (max (ε_m x + logExp x) (ε_e x)) (ε_s x)
  have hε'_nn : ∀ x, 0 ≤ ε' x := fun x =>
    le_trans (add_nonneg (hm.nonneg x) (logExp_nonneg x))
      (le_trans (le_max_left _ _) (le_max_left _ _))
  have hε'_t : Tendsto ε' atTop (𝓝 0) :=
    tendsto_max_zero_of_tendsto
      (tendsto_max_zero_of_tendsto (tendsto_add_zero_of_tendsto hm.tendsto tendsto_logExp)
        he.tendsto) hs.tendsto
  let K' : ℝ := max 1 (max (C₁ * (3 * K_m + 8 * (cRound : ℝ) * K_m + (cEss : ℝ) * K_e) + 3 * C₂)
    (C₁ * K_s + C₃ * (2 * (Real.log 2)⁻¹)))
  exact ⟨K', ε', le_max_left _ _, hε'_nn, hε'_t,
    fun _ _ _ _ _ _ _ _ hk hn hnk hcalls =>
      prop59_combine_terms hC₁ hC₂ hC₃ hm he hs hk hn hnk hcalls⟩

end Papers.arxiv_2608_30945.RAM
