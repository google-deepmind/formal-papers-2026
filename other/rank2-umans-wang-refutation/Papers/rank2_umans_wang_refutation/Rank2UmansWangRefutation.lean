module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import PaperLib.Combinatorics.Additive.GeneralizedArithmeticProgression
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Int
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Zero-Bounded-Scale Rank-2 Refutation of the Umans-Wang Divisor Conjecture

This module proves, with zero `sorry`, zero custom axioms, and zero black-box analytic hypotheses,
the unconditional refutation of Umans and Wang's `BoundedRankStrongDivisorConjecture 2 α β` across
all `0 < α < 1 / 2` and `2 * β < if α ≤ 1 / 4 then 1 - α else 3 / 2 - 3 * α` without any
bounded-scale assumption on the progression step sizes. (In particular, at `α = 1 / 3` this refutes
every `β < 1 / 4`, strictly improving trivial pair counting `β < 1 / 6`, while leaving the point
`(1 / 3, 1 / 3)` open.)

## Main definitions and results

* `Papers.rank2_umans_wang_refutation.HasDivisorProperty`, `IsStrongDivisorPair`,
  `BoundedRankStrongDivisorConjecture`: built directly on `PaperLib.Nat.GeneralizedAP` to match
  `google-deepmind/formal-papers-2025/arxiv/2511.10851` (`DivisorConjectures.lean`) verbatim.
* `Papers.rank2_umans_wang_refutation.rank2_gap_semiprime_cover_lower_bound`: finite
  zero-bounded-scale rank-2 GAP semiprime-cover lower bound (collinear cube law and discrete
  lattice-packing law).
* `Papers.rank2_umans_wang_refutation.not_boundedRankStrongDivisorConjecture_two`: complete
  refutation of `BoundedRankStrongDivisorConjecture 2 α β` for `0 < α < 1 / 2` and
  `2 * β < if α ≤ 1 / 4 then 1 - α else 3 / 2 - 3 * α`.
-/

public section

namespace Papers.rank2_umans_wang_refutation

open PaperLib.Nat
open scoped BigOperators

/-! ### Replicated Umans-Wang (`arXiv:2511.10851`) Predicates -/

/-- Definition 3.1 of Umans and Wang (`arXiv:2511.10851`): a subset `A ⊆ ℤ` satisfies the
`n`-divisor property if all elements of `A` are strictly positive and every integer `i` with
`1 ≤ i ≤ n` divides at least one element of `A`. -/
def HasDivisorProperty (n : ℕ) (A : Set ℤ) : Prop :=
  (∀ a ∈ A, (0 : ℤ) < a) ∧ ∀ i : ℕ, 1 ≤ i → i ≤ n → ∃ a ∈ A, (i : ℤ) ∣ a

/-- Faithfully replicated `(n, α, β, δ)`-strong divisor pair predicate from
`Papers.arxiv_2511_10851.IsStrongDivisorPair`. -/
def IsStrongDivisorPair (n : ℕ) (α β δ : ℝ) (S T : GeneralizedAP) : Prop :=
  S.components ≠ [] ∧ T.components ≠ [] ∧
  (S.dim : ℝ) ≤ (n : ℝ) ^ δ ∧ (T.dim : ℝ) ≤ (n : ℝ) ^ δ ∧
  (∀ p ∈ S.components, 0 < p.step ∧
    (p.start : ℝ) ≤ Real.exp ((n : ℝ) ^ α) ∧ (p.step : ℝ) ≤ Real.exp ((n : ℝ) ^ α)) ∧
  (∀ p ∈ T.components, 0 < p.step ∧
    (p.start : ℝ) ≤ Real.exp ((n : ℝ) ^ α) ∧ (p.step : ℝ) ≤ Real.exp ((n : ℝ) ^ α)) ∧
  (∀ s ∈ S.toFinset, 0 < s ∧ (s : ℝ) ≤ Real.exp ((n : ℝ) ^ α)) ∧
  (∀ t ∈ T.toFinset, 0 < t ∧ (t : ℝ) ≤ Real.exp ((n : ℝ) ^ α)) ∧
  (S.prodSize : ℝ) ≤ (n : ℝ) ^ β ∧ (T.prodSize : ℝ) ≤ (n : ℝ) ^ β ∧
  HasDivisorProperty n
    { a : ℤ | ∃ s ∈ S.toFinset, ∃ t ∈ T.toFinset, a = (s : ℤ) - (t : ℤ) }

/-- Bounded-rank specialization of Umans and Wang's `StrongDivisorConjecture` where the combined
GAP rank `S.dim + T.dim` is bounded by a fixed constant `r`. -/
def BoundedRankStrongDivisorConjecture (r : ℕ) (α β : ℝ) : Prop :=
  ∃ o : ℕ → ℝ, (∀ n, 0 ≤ o n) ∧ Filter.Tendsto o Filter.atTop (nhds 0) ∧
    ∀ N : ℕ, ∃ n ≥ N, ∃ S T : GeneralizedAP,
      S.dim + T.dim ≤ r ∧ IsStrongDivisorPair n α β (o n) S T

/-! ### Prime-Band Lower Bound from Mathlib Chebyshev Bounds -/

/-- The explicit prime band `(√n / 8, √n] ∩ Primes`, whose pairwise products all lie in `[1, n]`. -/
private noncomputable def primeBand (n : ℕ) : Finset ℕ :=
  (Finset.Ioc ⌊Real.sqrt (n : ℝ) / 8⌋₊ ⌊Real.sqrt (n : ℝ)⌋₊).filter Nat.Prime

private theorem mem_primeBand_prime {n p : ℕ} (hp : p ∈ primeBand n) : Nat.Prime p :=
  (Finset.mem_filter.mp hp).2
private theorem mem_primeBand_gt {n p : ℕ} (hp : p ∈ primeBand n) :
    Real.sqrt (n : ℝ) / 8 < (p : ℝ) :=
  Nat.lt_of_floor_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
private theorem mem_primeBand_le_sqrt {n p : ℕ} (hp : p ∈ primeBand n) :
    (p : ℝ) ≤ Real.sqrt (n : ℝ) :=
  (Nat.le_floor_iff (Real.sqrt_nonneg _)).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
private theorem mem_primeBand_mul_le {n p q : ℕ} (hp : p ∈ primeBand n) (hq : q ∈ primeBand n) :
    p * q ≤ n := by
  exact_mod_cast (show ((p * q : ℕ) : ℝ) ≤ (n : ℝ) by
    rw [Nat.cast_mul]
    exact (mul_le_mul (mem_primeBand_le_sqrt hp) (mem_primeBand_le_sqrt hq)
      (Nat.cast_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (Nat.cast_nonneg _)))

private theorem theta_sub_theta_div_eight_eq_sum (n : ℕ) :
    Chebyshev.theta (Real.sqrt (n : ℝ)) - Chebyshev.theta (Real.sqrt (n : ℝ) / 8) =
      ∑ p ∈ primeBand n, Real.log (p : ℝ) := by
  unfold Chebyshev.theta primeBand
  have hle : ⌊Real.sqrt (n : ℝ) / 8⌋₊ ≤ ⌊Real.sqrt (n : ℝ)⌋₊ :=
    Nat.floor_le_floor (by linarith [Real.sqrt_nonneg (n : ℝ)])
  have hunion :
      (Finset.Ioc 0 ⌊Real.sqrt (n : ℝ)⌋₊).filter Nat.Prime =
        (Finset.Ioc 0 ⌊Real.sqrt (n : ℝ) / 8⌋₊).filter Nat.Prime ∪
          (Finset.Ioc ⌊Real.sqrt (n : ℝ) / 8⌋₊ ⌊Real.sqrt (n : ℝ)⌋₊).filter Nat.Prime := by
    ext p; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Ioc]
    refine ⟨fun ⟨⟨hp0, hphi⟩, hpr⟩ ↦
      if hm : p ≤ ⌊Real.sqrt (n : ℝ) / 8⌋₊ then Or.inl ⟨⟨hp0, hm⟩, hpr⟩
      else Or.inr ⟨⟨by omega, hphi⟩, hpr⟩,
      fun h ↦ h.elim (fun ⟨⟨hp0, hm⟩, hpr⟩ ↦ ⟨⟨hp0, hm.trans hle⟩, hpr⟩)
        (fun ⟨⟨hm, hphi⟩, hpr⟩ ↦ ⟨⟨lt_of_le_of_lt (Nat.zero_le _) hm, hphi⟩, hpr⟩)⟩
  have hdisj : Disjoint ((Finset.Ioc 0 ⌊Real.sqrt (n : ℝ) / 8⌋₊).filter Nat.Prime)
      ((Finset.Ioc ⌊Real.sqrt (n : ℝ) / 8⌋₊ ⌊Real.sqrt (n : ℝ)⌋₊).filter Nat.Prime) :=
    Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
  rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]

private theorem eventually_theta_gap :
    ∀ᶠ x : ℝ in Filter.atTop,
      (Real.log 2 / 2) * x ≤ Chebyshev.theta x - Chebyshev.theta (x / 8) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_ge_atTop
    (84 / Real.log 2)
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ), hpow] with x hx2 hxpow
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hge := Chebyshev.theta_ge' hx1
  have hle := Chebyshev.theta_le_log4_mul_x (x := x / 8) (by positivity)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog_x : Real.log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
    linarith [Real.log_le_rpow_div hx0 (by norm_num : (0 : ℝ) < 1 / 4)]
  have hlog_x2 : Real.log (x + 2) ≤ 12 * x ^ ((3 : ℝ) / 4) := by
    have h1 : Real.log (x + 2) ≤ 4 * (x + 2) ^ ((1 : ℝ) / 4) := by
      have := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ x + 2) (by norm_num : (0 : ℝ) < 1 / 4)
      linarith
    have h2 := Real.rpow_le_rpow (by linarith : (0 : ℝ) ≤ x + 2) (by linarith : x + 2 ≤ 3 * x)
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h3 := Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hx0 (z := (1 : ℝ) / 4)
    have h3c : (3 : ℝ) ^ ((1 : ℝ) / 4) ≤ 3 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one 3)
    have hx_m := Real.rpow_le_rpow_of_exponent_le hx1 (show (1 : ℝ) / 4 ≤ 3 / 4 by norm_num)
    have hx14 : 0 ≤ x ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hx0 _; nlinarith
  have hsqrt_log : 2 * Real.sqrt x * Real.log x ≤ 8 * x ^ ((3 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow]
    have hmul : x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 4) = x ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add (by linarith : (0 : ℝ) < x)]; norm_num
    have h1 := mul_le_mul_of_nonneg_left hlog_x (by positivity : 0 ≤ 2 * x ^ ((1 : ℝ) / 2))
    linarith [show 2 * x ^ ((1 : ℝ) / 2) * (4 * x ^ ((1 : ℝ) / 4)) =
      8 * x ^ ((3 : ℝ) / 4) by linarith [hmul]]
  have hlog2_le : Real.log 2 ≤ x ^ ((3 : ℝ) / 4) := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  have herr : 21 * x ^ ((3 : ℝ) / 4) ≤ (Real.log 2 / 4) * x := by
    have h2 := mul_le_mul_of_nonneg_right
      (show 84 ≤ Real.log 2 * x ^ ((1 : ℝ) / 4) by linarith [(div_le_iff₀ hlog2_pos).mp hxpow])
      (Real.rpow_nonneg hx0 ((3 : ℝ) / 4))
    rw [mul_assoc, show x ^ ((1 : ℝ) / 4) * x ^ ((3 : ℝ) / 4) = x by
      rw [← Real.rpow_add (by linarith : (0 : ℝ) < x)]; norm_num] at h2; linarith
  rw [hlog4] at hle; linarith

/-- Unconditional Chebyshev lower bound on the prime band `(√n / 8, √n]`: for all sufficiently
large `n`, `|(√n / 8, √n] ∩ Primes| ≥ (log 2) * √n / log n`. -/
private theorem eventually_card_primeBand_ge :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.log 2 * Real.sqrt (n : ℝ) / Real.log (n : ℝ) ≤ ((primeBand n).card : ℝ) := by
  have hgap := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
    eventually_theta_gap
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hgap] with n hn4 htheta
  dsimp only [Function.comp_apply] at htheta
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hsum_le :
      ∑ p ∈ primeBand n, Real.log (p : ℝ) ≤ ((primeBand n).card : ℝ) * (Real.log (n : ℝ) / 2) :=
    (Finset.sum_le_sum fun p hp ↦ Real.log_le_log
      (by exact_mod_cast (mem_primeBand_prime hp).pos) (mem_primeBand_le_sqrt hp)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, Real.log_sqrt (Nat.cast_nonneg n)])
  rw [theta_sub_theta_div_eight_eq_sum] at htheta
  rw [div_le_iff₀ hlogn_pos]; linarith

private theorem card_primeBand_divisors_le {n m : ℕ} {α : ℝ}
    (hn : 4096 ≤ n) (hm_pos : 0 < m) (hm_le : (m : ℝ) ≤ Real.exp ((n : ℝ) ^ α)) :
    ((primeBand n).filter fun p ↦ p ∣ m).card ≤ ⌊4 * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hquarter : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt (n : ℝ) / 8 := by
    have h8 : (8 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have hr := Real.rpow_le_rpow (by positivity) (show (8 : ℝ) ^ (4 : ℝ) ≤ (n : ℝ) by
        norm_num; exact_mod_cast hn) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)] at hr; norm_num at hr; exact hr
    have := mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg (Nat.cast_nonneg n) ((1 : ℝ) / 4))
    rw [← Real.rpow_add hn_pos, show (1 : ℝ) / 4 + 1 / 4 = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow] at this; linarith
  set D := (primeBand n).filter fun p ↦ p ∣ m
  have hprod_dvd : (∏ p ∈ D, p) ∣ m := Finset.prod_primes_dvd m
    (fun _ hp ↦ (mem_primeBand_prime (Finset.mem_filter.mp hp).1).prime)
    (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
  have hprod_pos : 0 < ∏ p ∈ D, p :=
    Finset.prod_pos fun _ hp ↦ (mem_primeBand_prime (Finset.mem_filter.mp hp).1).pos
  have hsum_log : (D.card : ℝ) * (Real.log (n : ℝ) / 4) ≤ (n : ℝ) ^ α := by
    have h1 : (D.card : ℝ) * (Real.log (n : ℝ) / 4) ≤ ∑ p ∈ D, Real.log (p : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _)
        (hquarter.trans_lt (mem_primeBand_gt (Finset.mem_filter.mp hp).1)).le
      rw [Real.log_rpow hn_pos] at h; linarith
    have h2 : ∑ p ∈ D, Real.log (p : ℝ) = Real.log ((∏ p ∈ D, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod]
      exact fun _ hp ↦ by exact_mod_cast (mem_primeBand_prime (Finset.mem_filter.mp hp).1).pos.ne'
    have h3 : Real.log ((∏ p ∈ D, p : ℕ) : ℝ) ≤ (n : ℝ) ^ α :=
      (Real.log_le_log (by exact_mod_cast hprod_pos)
        ((Nat.cast_le.mpr (Nat.le_of_dvd hm_pos hprod_dvd)).trans hm_le)).trans_eq (Real.log_exp _)
    linarith
  exact Nat.le_floor ((le_div_iff₀ hlogn_pos).mpr (by linarith))

/-! ### Pure Discrete Rank-2 GAP Pair-Covering Lower Bound (Zero Bounded-Scale) -/

private theorem pair_cover_card_sub_one_lt {Q : Finset ℕ} {B : Finset (ℕ × ℕ)}
    (inc : ℕ → ℕ × ℕ → Prop) [DecidableRel inc] {R K : ℕ}
    (hQ : 2 ≤ Q.card) (hcov : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → ∃ u ∈ B, inc p u ∧ inc q u)
    (hdeg : ∀ p ∈ Q, (B.filter (inc p)).card ≤ R)
    (hcap : ∀ u ∈ B, (Q.filter fun p ↦ inc p u).card ≤ K) :
    Q.card - 1 < K * R := by
  let degB : ℕ × ℕ → ℕ := fun u ↦ (Q.filter fun p ↦ inc p u).card
  have hsub : Q.offDiag ⊆ B.biUnion fun u ↦ (Q.filter fun p ↦ inc p u).offDiag := fun pq hpq ↦ by
    rcases Finset.mem_offDiag.mp hpq with ⟨hp, hq, hne⟩
    obtain ⟨u, hu, hpu, hqu⟩ := hcov pq.1 hp pq.2 hq hne
    exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_offDiag.mpr
      ⟨Finset.mem_filter.mpr ⟨hp, hpu⟩, Finset.mem_filter.mpr ⟨hq, hqu⟩, hne⟩⟩
  have hpairs : Q.card * (Q.card - 1) ≤ ∑ u ∈ B, degB u * (degB u - 1) := by
    rw [show Q.card * (Q.card - 1) = Q.offDiag.card by
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]]
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans_eq ?_)
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  have hsum_sq : (∑ u ∈ B, degB u * (degB u - 1)) + ∑ u ∈ B, degB u =
      ∑ u ∈ B, degB u * degB u := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by
      cases degB u with | zero => simp | succ k => simp [Nat.mul_succ]
  have hsum_pos : 0 < ∑ u ∈ B, degB u := by
    by_contra h0
    have hall := Finset.sum_eq_zero_iff.mp (by omega : ∑ u ∈ B, degB u = 0)
    have : ∑ u ∈ B, degB u * (degB u - 1) = 0 := Finset.sum_eq_zero fun u hu ↦ by simp [hall u hu]
    have := Nat.mul_le_mul hQ (by omega : 1 ≤ Q.card - 1); omega
  have hupper : ∑ u ∈ B, degB u * degB u ≤ K * ∑ u ∈ B, degB u := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun u hu ↦ Nat.mul_le_mul_right _ (hcap u hu)
  have hdeg_sum : ∑ u ∈ B, degB u ≤ Q.card * R := by
    rw [show ∑ u ∈ B, degB u = ∑ p ∈ Q, (B.filter (inc p)).card by
      simp only [degB, Finset.card_filter]; exact Finset.sum_comm]
    exact (Finset.sum_le_sum fun p hp ↦ hdeg p hp).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
  have hstrict : Q.card * (Q.card - 1) < Q.card * (K * R) := by
    have := Nat.mul_le_mul_left K hdeg_sum
    have : K * (Q.card * R) = Q.card * (K * R) := by ring
    omega
  exact Nat.lt_of_mul_lt_mul_left hstrict

/-! #### Branch I: Collinear Primes, Primitive Lines, and Cube Law -/

private abbrev det2 (u v w : ℕ × ℕ) : ℤ :=
  ((v.1 : ℤ) - u.1) * ((w.2 : ℤ) - u.2) - ((v.2 : ℤ) - u.2) * ((w.1 : ℤ) - u.1)

private abbrev IsNonCollinear (T : Finset (ℕ × ℕ)) : Prop :=
  ∃ u ∈ T, ∃ v ∈ T, ∃ w ∈ T, det2 u v w ≠ 0

private def IsPrimDir (v : ℤ × ℤ) : Prop :=
  Int.gcd v.1 v.2 = 1 ∧ (0 < v.1 ∨ (v.1 = 0 ∧ 0 < v.2))

private abbrev onLine (ℓ : (ℤ × ℤ) × ℤ) (u : ℕ × ℕ) : Prop :=
  ℓ.1.2 * (u.1 : ℤ) - ℓ.1.1 * (u.2 : ℤ) = ℓ.2

private def normDir (dx dy : ℤ) : ℤ × ℤ :=
  let g : ℤ := (Int.gcd dx dy : ℤ)
  let qx := dx / g; let qy := dy / g
  if 0 < qx ∨ (qx = 0 ∧ 0 < qy) then (qx, qy) else (-qx, -qy)

private theorem normDir_spec {dx dy : ℤ} (hne : dx ≠ 0 ∨ dy ≠ 0) :
    IsPrimDir (normDir dx dy) ∧
      ∃ s : ℤ, s ≠ 0 ∧ dx = s * (normDir dx dy).1 ∧ dy = s * (normDir dx dy).2 := by
  unfold normDir; dsimp only
  set gNat := Int.gcd dx dy
  have hg_pos : 0 < gNat := hne.elim (Int.gcd_pos_of_ne_zero_left dy)
    (Int.gcd_pos_of_ne_zero_right dx)
  have hmulx : (gNat : ℤ) * (dx / (gNat : ℤ)) = dx := Int.mul_ediv_cancel' (Int.gcd_dvd_left dx dy)
  have hmuly : (gNat : ℤ) * (dy / (gNat : ℤ)) = dy := Int.mul_ediv_cancel' (Int.gcd_dvd_right dx dy)
  set qx := dx / (gNat : ℤ); set qy := dy / (gNat : ℤ)
  have hgcd_q : Int.gcd qx qy = 1 := by
    set d := Int.gcd qx qy
    have hdx : ((gNat * d : ℕ) : ℤ) ∣ dx := by
      rcases Int.gcd_dvd_left qx qy with ⟨k, hk⟩
      exact ⟨k, by rw [Nat.cast_mul, mul_assoc, ← hk, hmulx]⟩
    have hdy : ((gNat * d : ℕ) : ℤ) ∣ dy := by
      rcases Int.gcd_dvd_right qx qy with ⟨k, hk⟩
      exact ⟨k, by rw [Nat.cast_mul, mul_assoc, ← hk, hmuly]⟩
    rcases Nat.dvd_gcd (Int.ofNat_dvd_left.mp hdx) (Int.ofNat_dvd_left.mp hdy) with ⟨k, hk⟩
    exact Nat.dvd_one.mp ⟨k, (Nat.eq_of_mul_eq_mul_left hg_pos (by
      change gNat = gNat * d * k at hk; linarith : gNat * (d * k) = gNat * 1)).symm⟩
  have hq_ne : qx ≠ 0 ∨ qy ≠ 0 := by
    by_contra hall; push Not at hall
    rw [hall.1, mul_zero] at hmulx; rw [hall.2, mul_zero] at hmuly
    exact hne.elim (· hmulx.symm) (· hmuly.symm)
  split_ifs with hpos
  · exact ⟨⟨hgcd_q, hpos⟩, (gNat : ℤ), by omega, hmulx.symm, hmuly.symm⟩
  · exact ⟨⟨by simpa only [Int.gcd, Int.natAbs_neg] using hgcd_q, by omega⟩, -(gNat : ℤ),
      by omega, by dsimp only; linarith, by dsimp only; linarith⟩

private theorem primDir_eq_of_cross_eq {v v' : ℤ × ℤ}
    (hv : IsPrimDir v) (hv' : IsPrimDir v') (hcross : v.1 * v'.2 = v.2 * v'.1) : v = v' := by
  have habs_eq : v.1.natAbs * v'.2.natAbs = v.2.natAbs * v'.1.natAbs := by
    simpa only [Int.natAbs_mul] using congrArg Int.natAbs hcross
  have h1_abs : v.1.natAbs = v'.1.natAbs := Nat.dvd_antisymm
    (Nat.Coprime.dvd_of_dvd_mul_left hv.1 ⟨v'.2.natAbs, habs_eq.symm⟩)
    (Nat.Coprime.dvd_of_dvd_mul_left hv'.1 ⟨v.2.natAbs, by linarith⟩)
  have hv1_nn : 0 ≤ v.1 := by rcases hv.2 with h | ⟨h, _⟩ <;> omega
  have hv1'_nn : 0 ≤ v'.1 := by rcases hv'.2 with h | ⟨h, _⟩ <;> omega
  have h1 : v.1 = v'.1 := by omega
  refine Prod.ext h1 ?_
  by_cases hz : v.1 = 0
  · have : 0 < v.2 := by rcases hv.2 with h | ⟨_, h⟩ <;> omega
    have : 0 < v'.2 := by rcases hv'.2 with h | ⟨_, h⟩ <;> omega
    have : v.2.natAbs = 1 := by have := hv.1; rw [hz] at this; simpa [Int.gcd] using this
    have : v'.2.natAbs = 1 := by have := hv'.1; rw [← h1, hz] at this; simpa [Int.gcd] using this
    omega
  · rw [← h1] at hcross; exact (mul_left_cancel₀ hz (by linarith : v.1 * v'.2 = v.1 * v.2)).symm

private theorem line_eq_of_two_mem {ℓ₁ ℓ₂ : (ℤ × ℤ) × ℤ} {u w : ℕ × ℕ}
    (h1 : IsPrimDir ℓ₁.1) (h2 : IsPrimDir ℓ₂.1) (hne : u ≠ w)
    (hu1 : onLine ℓ₁ u) (hw1 : onLine ℓ₁ w) (hu2 : onLine ℓ₂ u) (hw2 : onLine ℓ₂ w) : ℓ₁ = ℓ₂ := by
  have hd1 : ℓ₁.1.2 * ((w.1 : ℤ) - u.1) = ℓ₁.1.1 * ((w.2 : ℤ) - u.2) := by linarith
  have hd2 : ℓ₂.1.2 * ((w.1 : ℤ) - u.1) = ℓ₂.1.1 * ((w.2 : ℤ) - u.2) := by linarith
  have hcross : ℓ₁.1.1 * ℓ₂.1.2 = ℓ₁.1.2 * ℓ₂.1.1 := by
    by_cases hx : (w.1 : ℤ) - u.1 = 0
    · have hy : (w.2 : ℤ) - u.2 ≠ 0 := fun _ ↦ hne (Prod.ext (by omega) (by omega))
      have hprod : (ℓ₁.1.1 * ℓ₂.1.2 - ℓ₁.1.2 * ℓ₂.1.1) * ((w.2 : ℤ) - u.2) = 0 := by
        rw [show (ℓ₁.1.1 * ℓ₂.1.2 - ℓ₁.1.2 * ℓ₂.1.1) * ((w.2 : ℤ) - u.2) =
          ℓ₂.1.2 * (ℓ₁.1.1 * ((w.2 : ℤ) - u.2)) - ℓ₁.1.2 * (ℓ₂.1.1 * ((w.2 : ℤ) - u.2)) by ring,
          ← hd1, ← hd2]; ring
      linarith [(mul_eq_zero.mp hprod).resolve_right hy]
    · have hprod : (ℓ₁.1.1 * ℓ₂.1.2 - ℓ₁.1.2 * ℓ₂.1.1) * ((w.1 : ℤ) - u.1) = 0 := by
        rw [show (ℓ₁.1.1 * ℓ₂.1.2 - ℓ₁.1.2 * ℓ₂.1.1) * ((w.1 : ℤ) - u.1) =
          ℓ₁.1.1 * (ℓ₂.1.2 * ((w.1 : ℤ) - u.1)) - ℓ₂.1.1 * (ℓ₁.1.2 * ((w.1 : ℤ) - u.1)) by ring,
          hd2, hd1]; ring
      linarith [(mul_eq_zero.mp hprod).resolve_right hx]
  have hv := primDir_eq_of_cross_eq h1 h2 hcross
  exact Prod.ext hv (by rw [← hu1, ← hu2, hv])

private theorem exists_collinear_line {T : Finset (ℕ × ℕ)}
    (hcard : 2 ≤ T.card) (hcol : ¬ IsNonCollinear T) :
    ∃ ℓ : (ℤ × ℤ) × ℤ, IsPrimDir ℓ.1 ∧ ∀ w ∈ T, onLine ℓ w := by
  obtain ⟨u₀, hu₀, u₁, hu₁, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
  set dx : ℤ := (u₁.1 : ℤ) - u₀.1; set dy : ℤ := (u₁.2 : ℤ) - u₀.2
  have hd_ne : dx ≠ 0 ∨ dy ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (Prod.ext (by omega) (by omega))
  obtain ⟨hprim, s, hs_ne, hdx, hdy⟩ := normDir_spec hd_ne
  set v := normDir dx dy
  refine ⟨(v, v.2 * (u₀.1 : ℤ) - v.1 * (u₀.2 : ℤ)), hprim, fun w hw ↦ ?_⟩
  have hdet : det2 u₀ u₁ w = 0 := by by_contra hnz; exact hcol ⟨u₀, hu₀, u₁, hu₁, w, hw, hnz⟩
  have hmul : s * (v.1 * ((w.2 : ℤ) - u₀.2) - v.2 * ((w.1 : ℤ) - u₀.1)) = 0 := by
    rw [show s * (v.1 * ((w.2 : ℤ) - u₀.2) - v.2 * ((w.1 : ℤ) - u₀.1)) =
      (s * v.1) * ((w.2 : ℤ) - u₀.2) - (s * v.2) * ((w.1 : ℤ) - u₀.1) by ring, ← hdx, ← hdy]
    exact hdet
  linarith [(mul_eq_zero.mp hmul).resolve_left hs_ne]

private theorem onLine_step_param {ℓ : (ℤ × ℤ) × ℤ} {u₀ u : ℕ × ℕ}
    (hprim : IsPrimDir ℓ.1) (hu₀ : onLine ℓ u₀) (hu : onLine ℓ u) :
    ∃ t : ℤ, (u.1 : ℤ) = u₀.1 + t * ℓ.1.1 ∧ (u.2 : ℤ) = u₀.2 + t * ℓ.1.2 := by
  have hd : ℓ.1.2 * ((u.1 : ℤ) - u₀.1) = ℓ.1.1 * ((u.2 : ℤ) - u₀.2) := by linarith
  by_cases hz : ℓ.1.1 = 0
  · have hpos2 : 0 < ℓ.1.2 := by rcases hprim.2 with h | ⟨_, h⟩ <;> omega
    have hg1 : ℓ.1.2.natAbs = 1 := by have := hprim.1; rw [hz] at this; simpa [Int.gcd] using this
    have hv2 : ℓ.1.2 = 1 := by omega
    rw [hz, hv2] at hd
    exact ⟨(u.2 : ℤ) - u₀.2, by rw [hz]; omega, by rw [hv2]; omega⟩
  · obtain ⟨t, ht⟩ := (Int.isCoprime_iff_gcd_eq_one.mpr hprim.1).dvd_of_dvd_mul_left
      ⟨(u.2 : ℤ) - u₀.2, hd⟩
    exact ⟨t, by linarith, by
      linarith [mul_left_cancel₀ hz (show ℓ.1.1 * ((u.2 : ℤ) - u₀.2) = ℓ.1.1 * (t * ℓ.1.2) by
        rw [← hd, ht]; ring)]⟩

private theorem line_box_geometry {L₁ L₂ : ℕ} {ℓ : (ℤ × ℤ) × ℤ}
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hprim : IsPrimDir ℓ.1)
    (hcard : 1 ≤ ((Finset.range L₁ ×ˢ Finset.range L₂).filter (onLine ℓ)).card) :
    let B := Finset.range L₁ ×ˢ Finset.range L₂
    let Pts := B.filter (onLine ℓ)
    ∃ u_min ∈ Pts, ∃ k_max : ℕ,
      Pts.card ≤ k_max + 1 ∧ k_max * ℓ.1.1.natAbs < L₁ ∧ k_max * ℓ.1.2.natAbs < L₂ ∧
      k_max + 1 ≤ L₁ * L₂ ∧
      (∀ u ∈ Pts, ∃ k : ℕ, k ≤ k_max ∧
        (u.1 : ℤ) = u_min.1 + (k : ℤ) * ℓ.1.1 ∧ (u.2 : ℤ) = u_min.2 + (k : ℤ) * ℓ.1.2) ∧
      (1 ≤ k_max → ∃ u_step ∈ B,
        (u_step.1 : ℤ) = u_min.1 + ℓ.1.1 ∧ (u_step.2 : ℤ) = u_min.2 + ℓ.1.2) := by
  dsimp only
  set B := Finset.range L₁ ×ˢ Finset.range L₂
  set Pts := B.filter (onLine ℓ)
  let coord : ℕ × ℕ → ℕ := fun u ↦ if ℓ.1.1 = 0 then u.2 else u.1
  obtain ⟨u_min, hu_min, hmin⟩ := Finset.exists_min_image Pts coord (Finset.card_pos.mp (by omega))
  obtain ⟨u_max, hu_max, hmax⟩ := Finset.exists_max_image Pts coord (Finset.card_pos.mp (by omega))
  have hcoord_t : ∀ u w : ℕ × ℕ, ∀ t : ℤ,
      (w.1 : ℤ) = u.1 + t * ℓ.1.1 → (w.2 : ℤ) = u.2 + t * ℓ.1.2 →
      (coord u ≤ coord w ↔ 0 ≤ t) := by
    intro u w t h1 h2; simp only [coord]; split_ifs with hz
    · have : 0 < ℓ.1.2 := by rcases hprim.2 with h | ⟨_, h⟩ <;> omega
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    · have : 0 < ℓ.1.1 := by rcases hprim.2 with h | ⟨h, _⟩ <;> omega
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  obtain ⟨t_max, htm1, htm2⟩ := onLine_step_param hprim
    (Finset.mem_filter.mp hu_min).2 (Finset.mem_filter.mp hu_max).2
  have htm_nn : 0 ≤ t_max := (hcoord_t u_min u_max t_max htm1 htm2).mp (hmin u_max hu_max)
  set k_max : ℕ := t_max.toNat
  have hk_max_eq : (k_max : ℤ) = t_max := Int.toNat_of_nonneg htm_nn
  rw [← hk_max_eq] at htm1 htm2
  have hparam : ∀ u ∈ Pts, ∃ k : ℕ, k ≤ k_max ∧
      (u.1 : ℤ) = u_min.1 + (k : ℤ) * ℓ.1.1 ∧ (u.2 : ℤ) = u_min.2 + (k : ℤ) * ℓ.1.2 := fun u hu ↦ by
    obtain ⟨t, ht1, ht2⟩ := onLine_step_param hprim
      (Finset.mem_filter.mp hu_min).2 (Finset.mem_filter.mp hu).2
    have ht_nn : 0 ≤ t := (hcoord_t u_min u t ht1 ht2).mp (hmin u hu)
    have ht_le : t ≤ k_max := by
      have := (hcoord_t u u_max ((k_max : ℤ) - t) (by linarith) (by linarith)).mp (hmax u hu)
      linarith
    exact ⟨t.toNat, by omega, by rw [Int.toNat_of_nonneg ht_nn]; exact ht1,
      by rw [Int.toNat_of_nonneg ht_nn]; exact ht2⟩
  have hcard_le : Pts.card ≤ k_max + 1 := by
    refine (Finset.card_le_card (t := (Finset.range (k_max + 1)).image (fun (k : ℕ) ↦
      ((u_min.1 + (k : ℤ) * ℓ.1.1).toNat, (u_min.2 + (k : ℤ) * ℓ.1.2).toNat)))
      fun u hu ↦ ?_).trans (Finset.card_image_le.trans_eq (Finset.card_range _))
    obtain ⟨k, hk, h1, h2⟩ := hparam u hu
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), Prod.ext (by omega) (by omega)⟩
  have hmin1 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hu_min).1).1
  have hmin2 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hu_min).1).2
  have hmax1 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hu_max).1).1
  have hmax2 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hu_max).1).2
  have hbd1 : k_max * ℓ.1.1.natAbs < L₁ := by
    have : k_max * ℓ.1.1.natAbs = ((u_max.1 : ℤ) - u_min.1).natAbs := by
      rw [show (u_max.1 : ℤ) - u_min.1 = (k_max : ℤ) * ℓ.1.1 by linarith, Int.natAbs_mul]; simp
    omega
  have hbd2 : k_max * ℓ.1.2.natAbs < L₂ := by
    have : k_max * ℓ.1.2.natAbs = ((u_max.2 : ℤ) - u_min.2).natAbs := by
      rw [show (u_max.2 : ℤ) - u_min.2 = (k_max : ℤ) * ℓ.1.2 by linarith, Int.natAbs_mul]; simp
    omega
  have hkL : k_max + 1 ≤ L₁ * L₂ := by
    rcases hprim.2 with _ | ⟨_, _⟩
    · have : k_max < L₁ := by nlinarith [show 1 ≤ ℓ.1.1.natAbs by omega]
      have := Nat.le_mul_of_pos_right L₁ hL₂; omega
    · have : k_max < L₂ := by nlinarith [show 1 ≤ ℓ.1.2.natAbs by omega]
      have := Nat.le_mul_of_pos_left L₂ hL₁; omega
  refine ⟨u_min, hu_min, k_max, hcard_le, hbd1, hbd2, hkL, hparam, fun hk1 ↦ ?_⟩
  have hconv : ∀ (a b d L : ℤ), 0 ≤ a → a < L → 0 ≤ b → b < L → b = a + (k_max : ℤ) * d →
      0 ≤ a + d ∧ a + d < L := fun a b d L ha haL hb hbL hba ↦ by
    by_cases hs : 0 ≤ d
    · have := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ k_max by exact_mod_cast hk1) hs; omega
    · have := mul_le_mul_of_nonpos_right (show (1 : ℤ) ≤ k_max by exact_mod_cast hk1)
        (show d ≤ 0 by omega); omega
  have hstep1 := hconv u_min.1 u_max.1 ℓ.1.1 L₁ (by omega) (by omega) (by omega) (by omega) htm1
  have hstep2 := hconv u_min.2 u_max.2 ℓ.1.2 L₂ (by omega) (by omega) (by omega) (by omega) htm2
  exact ⟨(((u_min.1 : ℤ) + ℓ.1.1).toNat, ((u_min.2 : ℤ) + ℓ.1.2).toNat),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
    by omega, by omega⟩

private theorem pairwise_weight_cap_sum {α : Type*}
    (Lines : Finset α) (w : α → ℕ) (K : ℕ) (hM : 2 ≤ Lines.card)
    (hpair : ∀ ℓ₁ ∈ Lines, ∀ ℓ₂ ∈ Lines, ℓ₁ ≠ ℓ₂ → w ℓ₁ + w ℓ₂ ≤ K) :
    2 * ∑ ℓ ∈ Lines, w ℓ ≤ Lines.card * K := by
  classical
  have hsum_le :
      ∑ ℓ₁ ∈ Lines, ∑ ℓ₂ ∈ Lines.erase ℓ₁, (w ℓ₁ + w ℓ₂) ≤
        Lines.card * ((Lines.card - 1) * K) :=
    (Finset.sum_le_sum fun ℓ₁ hℓ₁ ↦ (Finset.sum_le_sum fun ℓ₂ hℓ₂ ↦
      hpair ℓ₁ hℓ₁ ℓ₂ (Finset.mem_of_mem_erase hℓ₂) (Finset.ne_of_mem_erase hℓ₂).symm).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hℓ₁])).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul])
  have hsum_eq :
      (∑ ℓ₁ ∈ Lines, ∑ ℓ₂ ∈ Lines.erase ℓ₁, (w ℓ₁ + w ℓ₂)) + 2 * ∑ ℓ ∈ Lines, w ℓ =
        2 * Lines.card * ∑ ℓ ∈ Lines, w ℓ := by
    have htot : (∑ ℓ₁ ∈ Lines, ∑ ℓ₂ ∈ Lines.erase ℓ₁, (w ℓ₁ + w ℓ₂)) +
        ∑ ℓ₁ ∈ Lines, (w ℓ₁ + w ℓ₁) = ∑ ℓ₁ ∈ Lines, ∑ ℓ₂ ∈ Lines, (w ℓ₁ + w ℓ₂) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ℓ₁ hℓ₁ ↦ by
        rw [add_comm]; exact Finset.add_sum_erase Lines (fun ℓ₂ ↦ w ℓ₁ + w ℓ₂) hℓ₁
    rw [Finset.sum_add_distrib, ← two_mul] at htot
    have hright : ∑ ℓ₁ ∈ Lines, ∑ ℓ₂ ∈ Lines, (w ℓ₁ + w ℓ₂) =
        2 * Lines.card * ∑ ℓ ∈ Lines, w ℓ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]; ring
    linarith
  have hL : (Lines.card - 1) * (2 * ∑ ℓ ∈ Lines, w ℓ) + 2 * ∑ ℓ ∈ Lines, w ℓ =
      2 * Lines.card * ∑ ℓ ∈ Lines, w ℓ := by
    cases hc : Lines.card with | zero => omega | succ m => simp only [Nat.add_sub_cancel]; ring
  have hR : (Lines.card - 1) * (Lines.card * K) = Lines.card * ((Lines.card - 1) * K) := by ring
  exact Nat.le_of_mul_le_mul_left (by omega :
    (Lines.card - 1) * (2 * ∑ ℓ ∈ Lines, w ℓ) ≤ (Lines.card - 1) * (Lines.card * K)) (by omega)

private theorem cube_algebra_step {V₁ K M T₀ L : ℕ}
    (hMK : 2 * V₁ ≤ M * K) (hdir : (M - 2) * ((T₀ - 1) * (T₀ - 1)) ≤ 2 * L) :
    (V₁ - K) * ((T₀ - 1) * (T₀ - 1)) ≤ L * K := by
  by_cases hVK : V₁ ≤ K
  · simp [Nat.sub_eq_zero_of_le hVK]
  · have hM2 : 2 * (V₁ - K) ≤ (M - 2) * K := by
      by_cases hM : M < 2
      · have := Nat.mul_le_mul_right K (by omega : M ≤ 1); omega
      · have : (M - 2) * K + 2 * K = M * K := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
    set S := (T₀ - 1) * (T₀ - 1)
    have := Nat.mul_le_mul_right S hM2; have := Nat.mul_le_mul_left K hdir
    nlinarith

/-! #### Branch II: Discrete `ℤ²` Lattice Basis and Parallelogram Packing (`r_p * p ≤ 25 * L`) -/

private def vecDet (w₁ w₂ : ℤ × ℤ) : ℤ := w₁.1 * w₂.2 - w₁.2 * w₂.1

private theorem vecDet_cramer (w₁ w₂ z : ℤ × ℤ) :
    vecDet w₁ w₂ * z.1 = vecDet z w₂ * w₁.1 + vecDet w₁ z * w₂.1 ∧
      vecDet w₁ w₂ * z.2 = vecDet z w₂ * w₁.2 + vecDet w₁ z * w₂.2 := by
  unfold vecDet; exact ⟨by ring, by ring⟩

private theorem prime_dvd_vecDet_of_inLat {p : ℕ} {a₁ a₂ : ℤ} {w₁ w₂ : ℤ × ℤ}
    (hp : Nat.Prime p) (hnot : ¬ ((p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂))
    (h1 : (p : ℤ) ∣ a₁ * w₁.1 + a₂ * w₁.2) (h2 : (p : ℤ) ∣ a₁ * w₂.1 + a₂ * w₂.2) :
    (p : ℤ) ∣ vecDet w₁ w₂ := by
  rcases h1 with ⟨k₁, hk₁⟩; rcases h2 with ⟨k₂, hk₂⟩
  have hprimeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd1 : (p : ℤ) ∣ a₁ * vecDet w₁ w₂ := ⟨k₁ * w₂.2 - k₂ * w₁.2, by
    unfold vecDet
    rw [show a₁ * (w₁.1 * w₂.2 - w₁.2 * w₂.1) = (a₁ * w₁.1 + a₂ * w₁.2) * w₂.2 -
      (a₁ * w₂.1 + a₂ * w₂.2) * w₁.2 by ring, hk₁, hk₂]; ring⟩
  have hdvd2 : (p : ℤ) ∣ a₂ * vecDet w₁ w₂ := ⟨k₂ * w₁.1 - k₁ * w₂.1, by
    unfold vecDet
    rw [show a₂ * (w₁.1 * w₂.2 - w₁.2 * w₂.1) = (a₁ * w₂.1 + a₂ * w₂.2) * w₁.1 -
      (a₁ * w₁.1 + a₂ * w₁.2) * w₂.1 by ring, hk₁, hk₂]; ring⟩
  by_cases ha₁ : (p : ℤ) ∣ a₁
  · exact (hprimeZ.dvd_or_dvd hdvd2).resolve_left fun ha₂ ↦ hnot ⟨ha₁, ha₂⟩
  · exact (hprimeZ.dvd_or_dvd hdvd1).resolve_left ha₁

private theorem exists_bezout_mul {p : ℕ} {a b : ℤ} (hp : Nat.Prime p) (ha : ¬ (p : ℤ) ∣ a) :
    ∃ x : ℤ, (p : ℤ) ∣ a * x + b := by
  have hgcd : Int.gcd a (p : ℤ) = 1 :=
    ((Nat.dvd_prime hp).mp (by simpa [Int.gcd] using Nat.gcd_dvd_right a.natAbs p)).resolve_right
      fun hp' ↦ ha (hp' ▸ Int.gcd_dvd_left a (p : ℤ))
  have hbez : (1 : ℤ) = a * Int.gcdA a (p : ℤ) + (p : ℤ) * Int.gcdB a (p : ℤ) := by
    have := Int.gcd_eq_gcd_ab a (p : ℤ); rw [hgcd] at this; exact_mod_cast this
  exact ⟨-b * Int.gcdA a (p : ℤ), b * Int.gcdB a (p : ℤ), by
    have := congrArg (b * ·) hbez; linarith⟩

private theorem exists_bezout_lat_vec {p : ℕ} {a₁ a₂ : ℤ}
    (hp : Nat.Prime p) (hnot : ¬ ((p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂)) :
    ∃ e₁ e₂ : ℤ × ℤ,
      (p : ℤ) ∣ a₁ * e₁.1 + a₂ * e₁.2 ∧ (p : ℤ) ∣ a₁ * e₂.1 + a₂ * e₂.2 ∧
      vecDet e₁ e₂ = (p : ℤ) := by
  by_cases ha₁ : (p : ℤ) ∣ a₁
  · obtain ⟨b, hb⟩ := exists_bezout_mul hp (b := a₁) (fun ha₂ ↦ hnot ⟨ha₁, ha₂⟩)
    exact ⟨(1, b), (0, (p : ℤ)), by simpa only [mul_one, add_comm] using hb,
      ⟨a₂, by ring⟩, by unfold vecDet; ring⟩
  · obtain ⟨b, hb⟩ := exists_bezout_mul hp (b := a₂) ha₁
    exact ⟨((p : ℤ), 0), (b, 1), ⟨a₁, by ring⟩, by simpa only [mul_one] using hb,
      by unfold vecDet; ring⟩

private theorem exists_lat_basis_in_box {L₁ L₂ p : ℕ} {c a₁ a₂ : ℤ}
    (hp : Nat.Prime p) (hnot : ¬ ((p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂))
    (hnc : IsNonCollinear
      ((Finset.range L₁ ×ˢ Finset.range L₂).filter
        fun u ↦ (p : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ))) :
    ∃ w₁ w₂ : ℤ × ℤ,
      (p : ℤ) ∣ a₁ * w₁.1 + a₂ * w₁.2 ∧ (p : ℤ) ∣ a₁ * w₂.1 + a₂ * w₂.2 ∧
      |w₁.1| ≤ (L₁ : ℤ) ∧ |w₁.2| ≤ (L₂ : ℤ) ∧ |w₂.1| ≤ (L₁ : ℤ) ∧ |w₂.2| ≤ (L₂ : ℤ) ∧
      vecDet w₁ w₂ = (p : ℤ) := by
  classical
  let Pred : ℕ → Prop := fun d ↦
    0 < d ∧ ∃ w₁ w₂ : ℤ × ℤ,
      (p : ℤ) ∣ a₁ * w₁.1 + a₂ * w₁.2 ∧ (p : ℤ) ∣ a₁ * w₂.1 + a₂ * w₂.2 ∧
      |w₁.1| ≤ (L₁ : ℤ) ∧ |w₁.2| ≤ (L₂ : ℤ) ∧ |w₂.1| ≤ (L₁ : ℤ) ∧ |w₂.2| ≤ (L₂ : ℤ) ∧
      vecDet w₁ w₂ = (d : ℤ)
  have hex : ∃ d : ℕ, Pred d := by
    obtain ⟨u₀, hu₀, u₁, hu₁, u₂, hu₂, hdet_ne⟩ := hnc
    set v₁ : ℤ × ℤ := ((u₁.1 : ℤ) - u₀.1, (u₁.2 : ℤ) - u₀.2)
    set v₂ : ℤ × ℤ := ((u₂.1 : ℤ) - u₀.1, (u₂.2 : ℤ) - u₀.2)
    have hvd : vecDet v₁ v₂ ≠ 0 := hdet_ne
    have hv₁_lat : (p : ℤ) ∣ a₁ * v₁.1 + a₂ * v₁.2 := by
      rw [show a₁ * v₁.1 + a₂ * v₁.2 = (c + a₁ * (u₁.1 : ℤ) + a₂ * (u₁.2 : ℤ)) -
        (c + a₁ * (u₀.1 : ℤ) + a₂ * (u₀.2 : ℤ)) by dsimp only [v₁]; ring]
      exact dvd_sub (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₀).2
    have hv₂_lat : (p : ℤ) ∣ a₁ * v₂.1 + a₂ * v₂.2 := by
      rw [show a₁ * v₂.1 + a₂ * v₂.2 = (c + a₁ * (u₂.1 : ℤ) + a₂ * (u₂.2 : ℤ)) -
        (c + a₁ * (u₀.1 : ℤ) + a₂ * (u₀.2 : ℤ)) by dsimp only [v₂]; ring]
      exact dvd_sub (Finset.mem_filter.mp hu₂).2 (Finset.mem_filter.mp hu₀).2
    have h01 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hu₀).1).1
    have h02 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hu₀).1).2
    have h11 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hu₁).1).1
    have h12 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hu₁).1).2
    have h21 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hu₂).1).1
    have h22 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hu₂).1).2
    have hv₁b : |v₁.1| ≤ (L₁ : ℤ) ∧ |v₁.2| ≤ (L₂ : ℤ) :=
      ⟨abs_le.mpr (by dsimp only [v₁]; omega), abs_le.mpr (by dsimp only [v₁]; omega)⟩
    have hv₂b : |v₂.1| ≤ (L₁ : ℤ) ∧ |v₂.2| ≤ (L₂ : ℤ) :=
      ⟨abs_le.mpr (by dsimp only [v₂]; omega), abs_le.mpr (by dsimp only [v₂]; omega)⟩
    by_cases hpos : 0 < vecDet v₁ v₂
    · exact ⟨(vecDet v₁ v₂).toNat, by omega, v₁, v₂, hv₁_lat, hv₂_lat,
        hv₁b.1, hv₁b.2, hv₂b.1, hv₂b.2, by omega⟩
    · have : vecDet v₂ v₁ = -vecDet v₁ v₂ := by unfold vecDet; ring
      exact ⟨(vecDet v₂ v₁).toNat, by omega, v₂, v₁, hv₂_lat, hv₁_lat,
        hv₂b.1, hv₂b.2, hv₁b.1, hv₁b.2, by omega⟩
  obtain ⟨hD_pos, w₁, w₂, hw₁_lat, hw₂_lat, hw₁1, hw₁2, hw₂1, hw₂2, hdetD⟩ := Nat.find_spec hex
  have hmin : ∀ d < Nat.find hex, ¬ Pred d := fun d hd ↦ Nat.find_min hex hd
  generalize Nat.find hex = D at hD_pos hdetD hmin
  have hp_le_D : p ≤ D := Nat.le_of_dvd hD_pos
    (Int.ofNat_dvd.mp (hdetD ▸ prime_dvd_vecDet_of_inLat hp hnot hw₁_lat hw₂_lat))
  by_cases hEq : D = p
  · rw [hEq] at hdetD; exact ⟨w₁, w₂, hw₁_lat, hw₂_lat, hw₁1, hw₁2, hw₂1, hw₂2, hdetD⟩
  · exfalso
    obtain ⟨e₁, e₂, he₁_lat, he₂_lat, he_det⟩ := exists_bezout_lat_vec hp hnot
    have hD_posZ : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD_pos
    have hnot_both : ¬ ((∃ α₁ β₁ : ℤ, e₁.1 = α₁ * w₁.1 + β₁ * w₂.1 ∧ e₁.2 = α₁ * w₁.2 + β₁ * w₂.2)
        ∧ (∃ α₂ β₂ : ℤ, e₂.1 = α₂ * w₁.1 + β₂ * w₂.1 ∧ e₂.2 = α₂ * w₁.2 + β₂ * w₂.2)) := by
      rintro ⟨⟨α₁, β₁, h1x, h1y⟩, ⟨α₂, β₂, h2x, h2y⟩⟩
      have hdet_mul : vecDet e₁ e₂ = (α₁ * β₂ - β₁ * α₂) * vecDet w₁ w₂ := by
        unfold vecDet; rw [h1x, h1y, h2x, h2y]; ring
      rw [he_det, hdetD] at hdet_mul
      have hD_dvd : (D : ℤ) ∣ (p : ℤ) := ⟨α₁ * β₂ - β₁ * α₂, by linarith⟩
      have hD_le_p := Nat.le_of_dvd hp.pos (Int.ofNat_dvd.mp hD_dvd)
      omega
    have hex_z : ∃ z : ℤ × ℤ, (p : ℤ) ∣ a₁ * z.1 + a₂ * z.2 ∧
        ¬ (∃ α β : ℤ, z.1 = α * w₁.1 + β * w₂.1 ∧ z.2 = α * w₁.2 + β * w₂.2) := by
      by_cases h1 : ∃ α β : ℤ, e₁.1 = α * w₁.1 + β * w₂.1 ∧ e₁.2 = α * w₁.2 + β * w₂.2
      · exact ⟨e₂, he₂_lat, fun h2 ↦ hnot_both ⟨h1, h2⟩⟩
      · exact ⟨e₁, he₁_lat, h1⟩
    obtain ⟨z, hz_lat, hz_not⟩ := hex_z
    set q₁ := vecDet z w₂ / (D : ℤ); set q₂ := vecDet w₁ z / (D : ℤ)
    set u : ℤ × ℤ := (z.1 - q₁ * w₁.1 - q₂ * w₂.1, z.2 - q₁ * w₁.2 - q₂ * w₂.2)
    have hu_lat : (p : ℤ) ∣ a₁ * u.1 + a₂ * u.2 := by
      rw [show a₁ * u.1 + a₂ * u.2 = (a₁ * z.1 + a₂ * z.2) - q₁ * (a₁ * w₁.1 + a₂ * w₁.2) -
          q₂ * (a₁ * w₂.1 + a₂ * w₂.2) by dsimp only [u]; ring]
      exact dvd_sub (dvd_sub hz_lat (dvd_mul_of_dvd_right hw₁_lat q₁))
        (dvd_mul_of_dvd_right hw₂_lat q₂)
    set c₁ := vecDet u w₂; set c₂ := vecDet w₁ u
    have hc₁_eq : c₁ = vecDet z w₂ % (D : ℤ) := by
      rw [show c₁ = vecDet z w₂ - q₁ * vecDet w₁ w₂ by dsimp only [c₁, u]; unfold vecDet; ring,
        hdetD]; linarith [Int.mul_ediv_add_emod (vecDet z w₂) (D : ℤ)]
    have hc₂_eq : c₂ = vecDet w₁ z % (D : ℤ) := by
      rw [show c₂ = vecDet w₁ z - q₂ * vecDet w₁ w₂ by dsimp only [c₂, u]; unfold vecDet; ring,
        hdetD]; linarith [Int.mul_ediv_add_emod (vecDet w₁ z) (D : ℤ)]
    have hc₁_lo : 0 ≤ c₁ := hc₁_eq ▸ Int.emod_nonneg _ (by omega)
    have hc₁_hi : c₁ < (D : ℤ) := hc₁_eq ▸ Int.emod_lt_of_pos _ hD_posZ
    have hc₂_lo : 0 ≤ c₂ := hc₂_eq ▸ Int.emod_nonneg _ (by omega)
    have hc₂_hi : c₂ < (D : ℤ) := hc₂_eq ▸ Int.emod_lt_of_pos _ hD_posZ
    have hcr1 : (D : ℤ) * u.1 = c₁ * w₁.1 + c₂ * w₂.1 := hdetD ▸ (vecDet_cramer w₁ w₂ u).1
    have hcr2 : (D : ℤ) * u.2 = c₁ * w₁.2 + c₂ * w₂.2 := hdetD ▸ (vecDet_cramer w₁ w₂ u).2
    have hc_ne : c₁ ≠ 0 ∨ c₂ ≠ 0 := by
      by_contra hall; push Not at hall
      have h1 : u.1 = 0 := (mul_eq_zero.mp (by rw [hcr1, hall.1, hall.2]; ring)).resolve_left
        (by omega)
      have h2 : u.2 = 0 := (mul_eq_zero.mp (by rw [hcr2, hall.1, hall.2]; ring)).resolve_left
        (by omega)
      exact hz_not ⟨q₁, q₂, by dsimp only [u] at h1; linarith, by dsimp only [u] at h2; linarith⟩
    have box_of_comb : ∀ (v : ℤ × ℤ) (a b : ℤ), 0 ≤ a → 0 ≤ b → a + b ≤ (D : ℤ) →
        (D : ℤ) * v.1 = a * w₁.1 + b * w₂.1 → (D : ℤ) * v.2 = a * w₁.2 + b * w₂.2 →
        |v.1| ≤ (L₁ : ℤ) ∧ |v.2| ≤ (L₂ : ℤ) := fun v a b ha hb hab hv1 hv2 ↦ by
      have h11 := abs_le.mp hw₁1; have h21 := abs_le.mp hw₂1
      have h12 := abs_le.mp hw₁2; have h22 := abs_le.mp hw₂2
      exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩
    by_cases hsum : c₁ + c₂ ≤ (D : ℤ)
    · have hb := box_of_comb u c₁ c₂ hc₁_lo hc₂_lo hsum hcr1 hcr2
      by_cases hc1p : 0 < c₁
      · exact hmin c₁.toNat (by omega)
          ⟨by omega, u, w₂, hu_lat, hw₂_lat, hb.1, hb.2, hw₂1, hw₂2, by omega⟩
      · exact hmin c₂.toNat (by omega)
          ⟨by omega, w₁, u, hw₁_lat, hu_lat, hw₁1, hw₁2, hb.1, hb.2, by omega⟩
    · set u' : ℤ × ℤ := (w₁.1 + w₂.1 - u.1, w₁.2 + w₂.2 - u.2)
      have hu'_lat : (p : ℤ) ∣ a₁ * u'.1 + a₂ * u'.2 := by
        rw [show a₁ * u'.1 + a₂ * u'.2 = (a₁ * w₁.1 + a₂ * w₁.2) + (a₁ * w₂.1 + a₂ * w₂.2) -
          (a₁ * u.1 + a₂ * u.2) by dsimp only [u']; ring]
        exact dvd_sub (dvd_add hw₁_lat hw₂_lat) hu_lat
      have hc₁'_eq : vecDet u' w₂ = (D : ℤ) - c₁ := by
        rw [show vecDet u' w₂ = vecDet w₁ w₂ - vecDet u w₂ by dsimp only [u']; unfold vecDet; ring,
          hdetD]
      have hb := box_of_comb u' ((D : ℤ) - c₁) ((D : ℤ) - c₂) (by omega) (by omega) (by omega)
        (by dsimp only [u']; linarith) (by dsimp only [u']; linarith)
      exact hmin ((D : ℤ) - c₁).toNat (by omega)
        ⟨by omega, u', w₂, hu'_lat, hw₂_lat, hb.1, hb.2, hw₂1, hw₂2, by omega⟩

private theorem card_fundamental_parallelogram_ge {L₁ L₂ p : ℕ} {a₁ a₂ : ℤ} {w₁ w₂ : ℤ × ℤ}
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hp : Nat.Prime p) (hnot : ¬ ((p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂))
    (hw₁_lat : (p : ℤ) ∣ a₁ * w₁.1 + a₂ * w₁.2) (hw₂_lat : (p : ℤ) ∣ a₁ * w₂.1 + a₂ * w₂.2)
    (hw₁1 : |w₁.1| ≤ (L₁ : ℤ)) (hw₁2 : |w₁.2| ≤ (L₂ : ℤ))
    (hw₂1 : |w₂.1| ≤ (L₁ : ℤ)) (hw₂2 : |w₂.2| ≤ (L₂ : ℤ))
    (hdetp : vecDet w₁ w₂ = (p : ℤ)) :
    p ≤ ((Finset.Ioo (-2 * (L₁ : ℤ)) (2 * (L₁ : ℤ)) ×ˢ
      Finset.Ioo (-2 * (L₂ : ℤ)) (2 * (L₂ : ℤ))).filter fun u ↦
        0 ≤ vecDet u w₂ ∧ vecDet u w₂ < (p : ℤ) ∧
        0 ≤ vecDet w₁ u ∧ vecDet w₁ u < (p : ℤ)).card := by
  have hp_posZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  set F : Finset (ℤ × ℤ) :=
    (Finset.Ioo (-2 * (L₁ : ℤ)) (2 * (L₁ : ℤ)) ×ˢ Finset.Ioo (-2 * (L₂ : ℤ)) (2 * (L₂ : ℤ))).filter
      fun u ↦ 0 ≤ vecDet u w₂ ∧ vecDet u w₂ < (p : ℤ) ∧ 0 ≤ vecDet w₁ u ∧ vecDet w₁ u < (p : ℤ)
  let red : ℤ × ℤ → ℤ × ℤ := fun z ↦
    let q₁ := vecDet z w₂ / (p : ℤ); let q₂ := vecDet w₁ z / (p : ℤ)
    (z.1 - q₁ * w₁.1 - q₂ * w₂.1, z.2 - q₁ * w₁.2 - q₂ * w₂.2)
  have red_mem_F : ∀ z : ℤ × ℤ, red z ∈ F := fun z ↦ by
    have h1 : vecDet (red z) w₂ = vecDet z w₂ % (p : ℤ) := by
      rw [show vecDet (red z) w₂ = vecDet z w₂ - (vecDet z w₂ / (p : ℤ)) * vecDet w₁ w₂ by
        dsimp only [red]; unfold vecDet; ring, hdetp]
      linarith [Int.mul_ediv_add_emod (vecDet z w₂) (p : ℤ)]
    have h2 : vecDet w₁ (red z) = vecDet w₁ z % (p : ℤ) := by
      rw [show vecDet w₁ (red z) = vecDet w₁ z - (vecDet w₁ z / (p : ℤ)) * vecDet w₁ w₂ by
        dsimp only [red]; unfold vecDet; ring, hdetp]
      linarith [Int.mul_ediv_add_emod (vecDet w₁ z) (p : ℤ)]
    have h1l : 0 ≤ vecDet (red z) w₂ := h1 ▸ Int.emod_nonneg _ (by omega)
    have h1h : vecDet (red z) w₂ < (p : ℤ) := h1 ▸ Int.emod_lt_of_pos _ hp_posZ
    have h2l : 0 ≤ vecDet w₁ (red z) := h2 ▸ Int.emod_nonneg _ (by omega)
    have h2h : vecDet w₁ (red z) < (p : ℤ) := h2 ▸ Int.emod_lt_of_pos _ hp_posZ
    have hcr := vecDet_cramer w₁ w₂ (red z); rw [hdetp] at hcr
    have := abs_le.mp hw₁1; have := abs_le.mp hw₂1; have := abs_le.mp hw₁2; have := abs_le.mp hw₂2
    have : (1 : ℤ) ≤ (L₁ : ℤ) := by exact_mod_cast hL₁
    have : (1 : ℤ) ≤ (L₂ : ℤ) := by exact_mod_cast hL₂
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Ioo.mpr ⟨by nlinarith, by nlinarith⟩,
       Finset.mem_Ioo.mpr ⟨by nlinarith, by nlinarith⟩⟩, h1l, h1h, h2l, h2h⟩
  have hlat_eq : ∀ z₁ z₂ : ℤ × ℤ, red z₁ = red z₂ →
      (p : ℤ) ∣ a₁ * (z₁.1 - z₂.1) + a₂ * (z₁.2 - z₂.2) := fun z₁ z₂ heq ↦ by
    set dq₁ := vecDet z₁ w₂ / (p : ℤ) - vecDet z₂ w₂ / (p : ℤ)
    set dq₂ := vecDet w₁ z₁ / (p : ℤ) - vecDet w₁ z₂ / (p : ℤ)
    have hx : z₁.1 - z₂.1 = dq₁ * w₁.1 + dq₂ * w₂.1 := by
      have := congrArg Prod.fst heq; dsimp only [red, dq₁, dq₂] at this ⊢; linarith
    have hy : z₁.2 - z₂.2 = dq₁ * w₁.2 + dq₂ * w₂.2 := by
      have := congrArg Prod.snd heq; dsimp only [red, dq₁, dq₂] at this ⊢; linarith
    rw [hx, hy, show a₁ * (dq₁ * w₁.1 + dq₂ * w₂.1) + a₂ * (dq₁ * w₁.2 + dq₂ * w₂.2) =
      dq₁ * (a₁ * w₁.1 + a₂ * w₁.2) + dq₂ * (a₁ * w₂.1 + a₂ * w₂.2) by ring]
    exact dvd_add (dvd_mul_of_dvd_right hw₁_lat dq₁) (dvd_mul_of_dvd_right hw₂_lat dq₂)
  let φ : ℕ → ℤ × ℤ := fun k ↦ if (p : ℤ) ∣ a₁ then red (0, (k : ℤ)) else red ((k : ℤ), 0)
  have hsub : (Finset.range p).image φ ⊆ F := fun _ hu ↦ by
    rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩; dsimp only [φ]; split_ifs <;> exact red_mem_F _
  have hinj : Set.InjOn φ (Finset.range p : Set ℕ) := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    have hk1 := Finset.mem_range.mp hk₁; have hk2 := Finset.mem_range.mp hk₂
    have hprimeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hdvd : (p : ℤ) ∣ ((k₁ : ℤ) - k₂) := by
      dsimp only [φ] at heq; split_ifs at heq with ha₁
      · have hlat := hlat_eq _ _ heq; simp only [sub_self, mul_zero, zero_add] at hlat
        exact (hprimeZ.dvd_or_dvd hlat).resolve_left fun ha₂ ↦ hnot ⟨ha₁, ha₂⟩
      · have hlat := hlat_eq _ _ heq; simp only [sub_self, mul_zero, add_zero] at hlat
        exact (hprimeZ.dvd_or_dvd hlat).resolve_left ha₁
    rcases hdvd with ⟨q, hq⟩; have : q = 0 := by nlinarith
    rw [this, mul_zero] at hq; omega
  exact (Finset.card_range p).symm.trans_le
    ((Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card hsub))

private theorem noncollinear_card_mul_prime_le {L₁ L₂ p : ℕ} {c a₁ a₂ : ℤ}
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hp : Nat.Prime p) (hnot : ¬ ((p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂))
    (hnc : IsNonCollinear ((Finset.range L₁ ×ˢ Finset.range L₂).filter
      fun u ↦ (p : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ))) :
    ((Finset.range L₁ ×ˢ Finset.range L₂).filter
      fun u ↦ (p : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).card * p ≤ 25 * (L₁ * L₂) := by
  set Sp := (Finset.range L₁ ×ˢ Finset.range L₂).filter
    fun u ↦ (p : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)
  obtain ⟨w₁, w₂, hw₁_lat, hw₂_lat, hw₁1, hw₁2, hw₂1, hw₂2, hdetp⟩ :=
    exists_lat_basis_in_box hp hnot hnc
  have hp_posZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  set F : Finset (ℤ × ℤ) :=
    (Finset.Ioo (-2 * (L₁ : ℤ)) (2 * (L₁ : ℤ)) ×ˢ Finset.Ioo (-2 * (L₂ : ℤ)) (2 * (L₂ : ℤ))).filter
      fun u ↦ 0 ≤ vecDet u w₂ ∧ vecDet u w₂ < (p : ℤ) ∧ 0 ≤ vecDet w₁ u ∧ vecDet w₁ u < (p : ℤ)
  have hF_ge : p ≤ F.card :=
    card_fundamental_parallelogram_ge hL₁ hL₂ hp hnot hw₁_lat hw₂_lat hw₁1 hw₁2 hw₂1 hw₂2 hdetp
  let Target : Finset (ℤ × ℤ) :=
    Finset.Ico (-2 * (L₁ : ℤ)) (3 * (L₁ : ℤ)) ×ˢ Finset.Ico (-2 * (L₂ : ℤ)) (3 * (L₂ : ℤ))
  let pack : (ℕ × ℕ) × (ℤ × ℤ) → ℤ × ℤ := fun xu ↦ ((xu.1.1 : ℤ) + xu.2.1, (xu.1.2 : ℤ) + xu.2.2)
  have hpack_mem : (Sp ×ˢ F).image pack ⊆ Target := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨⟨x, u⟩, hxu, rfl⟩
    rcases Finset.mem_product.mp hxu with ⟨hx, hu⟩; dsimp only at hx hu
    have hx1 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
    have hx2 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2
    have hu1 := Finset.mem_Ioo.mp (Finset.mem_product.mp (Finset.mem_filter.mp hu).1).1
    have hu2 := Finset.mem_Ioo.mp (Finset.mem_product.mp (Finset.mem_filter.mp hu).1).2
    simp only [pack, Target]
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
  have hpack_inj : Set.InjOn pack ((Sp ×ˢ F : Finset _) : Set _) := by
    rintro ⟨x₁, u₁⟩ h1 ⟨x₂, u₂⟩ h2 heq
    rcases Finset.mem_product.mp h1 with ⟨hx₁, hu₁⟩
    rcases Finset.mem_product.mp h2 with ⟨hx₂, hu₂⟩; dsimp only at hx₁ hu₁ hx₂ hu₂
    have hpx : (x₁.1 : ℤ) + u₁.1 = (x₂.1 : ℤ) + u₂.1 := congrArg Prod.fst heq
    have hpy : (x₁.2 : ℤ) + u₁.2 = (x₂.2 : ℤ) + u₂.2 := congrArg Prod.snd heq
    set du : ℤ × ℤ := (u₁.1 - u₂.1, u₁.2 - u₂.2)
    have hdu_lat : (p : ℤ) ∣ a₁ * du.1 + a₂ * du.2 := by
      rw [show du.1 = (x₂.1 : ℤ) - x₁.1 by dsimp only [du]; omega,
        show du.2 = (x₂.2 : ℤ) - x₁.2 by dsimp only [du]; omega,
        show a₁ * ((x₂.1 : ℤ) - x₁.1) + a₂ * ((x₂.2 : ℤ) - x₁.2) =
          (c + a₁ * (x₂.1 : ℤ) + a₂ * (x₂.2 : ℤ)) - (c + a₁ * (x₁.1 : ℤ) + a₂ * (x₁.2 : ℤ)) by ring]
      exact dvd_sub (Finset.mem_filter.mp hx₂).2 (Finset.mem_filter.mp hx₁).2
    have hu₁_det := (Finset.mem_filter.mp hu₁).2; have hu₂_det := (Finset.mem_filter.mp hu₂).2
    have hz1 : vecDet du w₂ = 0 := by
      rcases prime_dvd_vecDet_of_inLat hp hnot hdu_lat hw₂_lat with ⟨q, hq⟩
      have : vecDet du w₂ = vecDet u₁ w₂ - vecDet u₂ w₂ := by dsimp only [du]; unfold vecDet; ring
      have : q = 0 := by nlinarith
      rw [hq, this, mul_zero]
    have hz2 : vecDet w₁ du = 0 := by
      rcases prime_dvd_vecDet_of_inLat hp hnot hw₁_lat hdu_lat with ⟨q, hq⟩
      have : vecDet w₁ du = vecDet w₁ u₁ - vecDet w₁ u₂ := by dsimp only [du]; unfold vecDet; ring
      have : q = 0 := by nlinarith
      rw [hq, this, mul_zero]
    have hcr := vecDet_cramer w₁ w₂ du
    simp only [hdetp, hz1, hz2, zero_mul, add_zero] at hcr
    have hdu1z : u₁.1 - u₂.1 = 0 := (mul_eq_zero.mp hcr.1).resolve_left (by omega)
    have hdu2z : u₁.2 - u₂.2 = 0 := (mul_eq_zero.mp hcr.2).resolve_left (by omega)
    have hx_eq : x₁ = x₂ := Prod.ext (by omega) (by omega)
    have hu_eq : u₁ = u₂ := Prod.ext (by omega) (by omega)
    exact Prod.ext hx_eq hu_eq
  have hTarget_card : Target.card = 25 * (L₁ * L₂) := by
    simp only [Target, Finset.card_product, Int.card_Ico]
    rw [show (3 * (L₁ : ℤ) - -2 * (L₁ : ℤ)).toNat = 5 * L₁ by omega,
      show (3 * (L₂ : ℤ) - -2 * (L₂ : ℤ)).toNat = 5 * L₂ by omega]; ring
  calc Sp.card * p ≤ Sp.card * F.card := Nat.mul_le_mul_left Sp.card hF_ge
    _ = ((Sp ×ˢ F).image pack).card := by
        rw [Finset.card_image_of_injOn hpack_inj, Finset.card_product]
    _ ≤ 25 * (L₁ * L₂) := (Finset.card_le_card hpack_mem).trans_eq hTarget_card

/-! #### Headline Finite Rank-2 GAP Semiprime-Cover Lower Bound -/

/-- Unconditional finite zero-bounded-scale rank-2 GAP semiprime-cover lower bound:
for any rank-2 affine linear form `f(x, y) = c + a₁ * x + a₂ * y` on a box
`[0, L₁) × [0, L₂)` taking positive values in `(0, H]` whose values pair-cover a finite set `P`
of primes `≥ p_min` (with `|P| ≥ 2`) such that every `m ∈ (0, H]` has at most `K` prime divisors
in `P`, setting `W = (|P| - 2 * K) / 2`, either:
1. `(W - 2 * K - 1) * p_min ≤ 25 * K * (L₁ * L₂)` (yielding `L ≥ Ω(n ^ (1 - α))`), or
2. `(W - K) * ((W / K - 1) * (W / K - 1)) ≤ (L₁ * L₂) * K` (yielding `L ≥ Ω(n ^ (3 / 2 - 3 * α))`).

No upper bound on `|c|`, `|a₁|`, or `|a₂|` is assumed anywhere in the proof. -/
theorem rank2_gap_semiprime_cover_lower_bound
    {L₁ L₂ p_min H K : ℕ} {c a₁ a₂ : ℤ} {P : Finset ℕ}
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hP_card : 2 ≤ P.card)
    (hP_prime : ∀ p ∈ P, Nat.Prime p) (hP_ge : ∀ p ∈ P, p_min ≤ p)
    (hB_val : ∀ u ∈ Finset.range L₁ ×ˢ Finset.range L₂,
      0 < c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ∧ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ≤ H)
    (hcap : ∀ m : ℕ, 0 < m → m ≤ H → (P.filter fun p ↦ p ∣ m).card ≤ K)
    (hcov : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      ∃ u ∈ Finset.range L₁ ×ˢ Finset.range L₂,
        (p : ℤ) ∣ (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)) ∧
        (q : ℤ) ∣ (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ))) :
    let W := (P.card - 2 * K) / 2
    (W - 2 * K - 1) * p_min ≤ 25 * K * (L₁ * L₂) ∨
      (W - K) * ((W / K - 1) * (W / K - 1)) ≤ (L₁ * L₂) * K := by
  classical
  dsimp only
  by_cases hp0 : p_min = 0
  · left; simp [hp0]
  have hp_min_pos : 0 < p_min := by omega
  set B := Finset.range L₁ ×ˢ Finset.range L₂
  let f : ℕ × ℕ → ℤ := fun u ↦ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)
  let S : ℕ → Finset (ℕ × ℕ) := fun p ↦ B.filter fun u ↦ (p : ℤ) ∣ f u
  have hcap_u : ∀ u ∈ B, (P.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card ≤ K := fun u hu ↦ by
    have hval := hB_val u hu
    have heq : (P.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u) = (P.filter fun p ↦ p ∣ (f u).natAbs) := by
      ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
    rw [heq]; exact hcap (f u).natAbs (by dsimp only [f]; omega) (by dsimp only [f]; omega)
  have hK_pos : 1 ≤ K := by
    obtain ⟨p, hp, q, hq, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
    obtain ⟨u, hu, hpu, _⟩ := hcov p hp q hq hne
    have hm : p ∈ P.filter fun (r : ℕ) ↦ (r : ℤ) ∣ f u := Finset.mem_filter.mpr ⟨hp, hpu⟩
    exact (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨p, hm⟩)).trans (hcap_u u hu)
  set P_bad := P.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂
  have hP_bad_le : P_bad.card ≤ K := by
    have h0B : (0, 0) ∈ B :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hL₁, Finset.mem_range.mpr hL₂⟩
    refine (Finset.card_le_card (fun p hp ↦ ?_)).trans (hcap_u (0, 0) h0B)
    have hpP := (Finset.mem_filter.mp hp).1; obtain ⟨ha₁, ha₂⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
    obtain ⟨q, hq, hqp⟩ : ∃ q ∈ P, q ≠ p := if hxp : x = p then ⟨y, hy, by omega⟩ else ⟨x, hx, hxp⟩
    obtain ⟨u, _, hpu, _⟩ := hcov p hpP q hq hqp.symm
    refine Finset.mem_filter.mpr ⟨hpP, ?_⟩
    rw [show f (0, 0) = f u - a₁ * (u.1 : ℤ) - a₂ * (u.2 : ℤ) by dsimp only [f]; ring]
    exact dvd_sub (dvd_sub hpu (dvd_mul_of_dvd_left ha₁ _)) (dvd_mul_of_dvd_left ha₂ _)
  set P₀ := P \ P_bad
  have hP₀_card : P.card ≤ P₀.card + K := by
    have : P₀.card + P_bad.card = P.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ P)
    omega
  set P₁ := P₀.filter fun p ↦ (S p).card ≤ 1
  set P_col := P₀.filter fun p ↦ 2 ≤ (S p).card ∧ ¬ IsNonCollinear (S p)
  set P_nc := P₀.filter fun p ↦ IsNonCollinear (S p)
  have hP₀_split : P₀.card ≤ P₁.card + P_col.card + P_nc.card := by
    refine (Finset.card_le_card (t := P₁ ∪ P_col ∪ P_nc) fun p hp ↦ ?_).trans
      ((Finset.card_union_le _ _).trans (by gcongr; exact Finset.card_union_le _ _))
    by_cases hnc : IsNonCollinear (S p)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hnc⟩)
    · by_cases h1 : (S p).card ≤ 1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1⟩))
      · exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, by omega, hnc⟩))
  have hP₁_le : P₁.card ≤ K := by
    by_cases h1 : P₁.card ≤ 1
    · omega
    · obtain ⟨p₀, hp₀, q₀, hq₀, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < P₁.card)
      have hp₀P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp₀).1).1
      have hq₀P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq₀).1).1
      obtain ⟨u₀, hu₀, hp₀u, _⟩ := hcov p₀ hp₀P q₀ hq₀P hne
      have hSp₀_sub : ∀ u ∈ S p₀, u = u₀ := fun u hu ↦ by
        by_contra hne_u
        have := Finset.one_lt_card.mpr ⟨u, hu, u₀, Finset.mem_filter.mpr ⟨hu₀, hp₀u⟩, hne_u⟩
        have := (Finset.mem_filter.mp hp₀).2; omega
      refine (Finset.card_le_card (fun q hq ↦ ?_)).trans (hcap_u u₀ hu₀)
      have hqP := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1
      refine Finset.mem_filter.mpr ⟨hqP, ?_⟩
      by_cases hqp : q = p₀
      · subst hqp; exact hp₀u
      · obtain ⟨u, hu, hpu, hqu⟩ := hcov p₀ hp₀P q hqP (Ne.symm hqp)
        rwa [← hSp₀_sub u (Finset.mem_filter.mpr ⟨hu, hpu⟩)]
  set W := (P.card - 2 * K) / 2
  rcases (show W ≤ P_col.card ∨ W ≤ P_nc.card by omega) with hW_col | hW_nc
  · set V₁ := P_col.card
    have hPcolP : ∀ p ∈ P_col, p ∈ P :=
      fun _ hp ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
    have hex_line : ∀ p ∈ P_col, ∃ ℓ : (ℤ × ℤ) × ℤ, IsPrimDir ℓ.1 ∧ ∀ u ∈ S p, onLine ℓ u :=
      fun p hp ↦ exists_collinear_line (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2
    let lineOf : ℕ → (ℤ × ℤ) × ℤ := fun p ↦
      if hp : p ∈ P_col then Classical.choose (hex_line p hp) else ((1, 0), 0)
    have hline_prim : ∀ p ∈ P_col, IsPrimDir (lineOf p).1 := fun p hp ↦ by
      dsimp only [lineOf]; split_ifs; exact (Classical.choose_spec (hex_line p hp)).1
    have hline_sub : ∀ p ∈ P_col, ∀ u ∈ S p, onLine (lineOf p) u := fun p hp ↦ by
      dsimp only [lineOf]; split_ifs; exact (Classical.choose_spec (hex_line p hp)).2
    set Lines := P_col.image lineOf; set M_L := Lines.card
    by_cases hM_le : M_L ≤ 1
    · left
      by_cases hV_small : V₁ ≤ 2 * K + 1
      · simp [show W - 2 * K - 1 = 0 by omega]
      · obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < P_col.card)
        set ℓ := lineOf p₀
        have hall_eq : ∀ p ∈ P_col, lineOf p = ℓ := fun p hp ↦ by
          by_contra hne
          have : 1 < Lines.card := Finset.one_lt_card.mpr ⟨lineOf p,
            Finset.mem_image_of_mem lineOf hp, ℓ, Finset.mem_image_of_mem lineOf hp₀, hne⟩
          omega
        set Pts := B.filter (onLine ℓ)
        have hSp_sub : ∀ p ∈ P_col, S p ⊆ Pts := fun p hp u hu ↦
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, hall_eq p hp ▸ hline_sub p hp u hu⟩
        have hPts_ge2 : 2 ≤ Pts.card :=
          (Finset.mem_filter.mp hp₀).2.1.trans (Finset.card_le_card (hSp_sub p₀ hp₀))
        obtain ⟨u_min, hu_min, k_max, hPts_le, _, _, hkL, hparam, hstep⟩ :=
          line_box_geometry hL₁ hL₂ (hline_prim p₀ hp₀) (show 1 ≤ Pts.card by omega)
        change Pts.card ≤ k_max + 1 at hPts_le
        obtain ⟨u_step, hu_step_B, hst1, hst2⟩ := hstep (by omega)
        have hu_min_B : u_min ∈ B := (Finset.mem_filter.mp hu_min).1
        set d₁ : ℤ := a₁ * ℓ.1.1 + a₂ * ℓ.1.2
        have hd₁_eq : d₁ = f u_step - f u_min := by dsimp only [d₁, f]; rw [hst1, hst2]; ring
        by_cases hd0 : d₁ = 0
        · exfalso
          have hsub : P_col ⊆ P.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u_min := fun p hp ↦ by
            obtain ⟨u, hu⟩ := Finset.card_pos.mp
              (show 0 < (S p).card by have := (Finset.mem_filter.mp hp).2.1; omega)
            obtain ⟨k, _, hu1, hu2⟩ := hparam u (hSp_sub p hp hu)
            have hfu : f u = f u_min := by
              have : f u - f u_min = (k : ℤ) * d₁ := by dsimp only [f, d₁]; rw [hu1, hu2]; ring
              rw [hd0, mul_zero] at this; linarith
            exact Finset.mem_filter.mpr ⟨hPcolP p hp, hfu ▸ (Finset.mem_filter.mp hu).2⟩
          have := (Finset.card_le_card hsub).trans (hcap_u u_min hu_min_B); omega
        · have hd1_leH : d₁.natAbs ≤ H := by
            have := hB_val u_step hu_step_B; have := hB_val u_min hu_min_B
            dsimp only [f] at hd₁_eq; omega
          set P_badL := P_col.filter fun (p : ℕ) ↦ (p : ℤ) ∣ d₁
          have hbadL_le : P_badL.card ≤ K :=
            (Finset.card_le_card (fun p hp ↦ Finset.mem_filter.mpr
              ⟨hPcolP p (Finset.mem_filter.mp hp).1,
                Int.ofNat_dvd_left.mp (Finset.mem_filter.mp hp).2⟩)).trans
              (hcap d₁.natAbs (Int.natAbs_pos.mpr hd0) hd1_leH)
          set P_good := P_col \ P_badL
          have hgood_card : V₁ ≤ P_good.card + K := by
            have : P_good.card + P_badL.card = V₁ :=
              Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ P_col)
            omega
          have hgood_deg : ∀ p ∈ P_good, (S p).card ≤ (L₁ * L₂) / p_min + 1 := fun p hp ↦ by
            have hp_col := (Finset.mem_sdiff.mp hp).1; have hpP := hPcolP p hp_col
            have hp_ndvd : ¬ (p : ℤ) ∣ d₁ := fun h ↦
              (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨hp_col, h⟩)
            have hp_primeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (hP_prime p hpP)
            let kOf : ℕ × ℕ → ℕ :=
              fun u ↦ if hu : u ∈ Pts then Classical.choose (hparam u hu) else 0
            have hkOf : ∀ u ∈ Pts, kOf u ≤ k_max ∧ (u.1 : ℤ) = u_min.1 + (kOf u : ℤ) * ℓ.1.1 ∧
                (u.2 : ℤ) = u_min.2 + (kOf u : ℤ) * ℓ.1.2 := fun u hu ↦ by
              dsimp only [kOf]; split_ifs; exact Classical.choose_spec (hparam u hu)
            let qMap : ℕ × ℕ → ℕ := fun u ↦ kOf u / p
            have hq_sub : (S p).image qMap ⊆ Finset.range (k_max / p + 1) := fun _ hy ↦ by
              rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
              exact Finset.mem_range.mpr
                (Nat.lt_succ_of_le (Nat.div_le_div_right (hkOf u (hSp_sub p hp_col hu)).1))
            have hq_inj : Set.InjOn qMap ((S p : Finset _) : Set _) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
              have hs1 := hkOf u₁ (hSp_sub p hp_col hu₁); have hs2 := hkOf u₂ (hSp_sub p hp_col hu₂)
              have hdiff : (p : ℤ) ∣ ((kOf u₁ : ℤ) - kOf u₂) * d₁ := by
                rw [show ((kOf u₁ : ℤ) - kOf u₂) * d₁ = f u₁ - f u₂ by
                  dsimp only [f, d₁]; rw [hs1.2.1, hs1.2.2, hs2.2.1, hs2.2.2]; ring]
                exact dvd_sub (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₂).2
              have hmod : kOf u₁ % p = kOf u₂ % p := by
                exact_mod_cast Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd
                  ((hp_primeZ.dvd_or_dvd hdiff).resolve_right hp_ndvd))
              have hk_eq : kOf u₁ = kOf u₂ := by
                have h1 := Nat.div_add_mod (kOf u₁) p; have h2 := Nat.div_add_mod (kOf u₂) p
                have hdiv : kOf u₁ / p = kOf u₂ / p := heq; rw [hdiv, hmod] at h1; omega
              rw [hk_eq] at hs1; exact Prod.ext (by omega) (by omega)
            have hcard_p := (Finset.card_image_of_injOn hq_inj).symm.trans_le
              ((Finset.card_le_card hq_sub).trans_eq (Finset.card_range _))
            have := (Nat.div_le_div_right (by omega : k_max ≤ L₁ * L₂)).trans
              (Nat.div_le_div_left (hP_ge p hpP) hp_min_pos); omega
          have hKR := pair_cover_card_sub_one_lt (Q := P_good) (B := B)
            (fun p u ↦ (p : ℤ) ∣ f u) (R := (L₁ * L₂) / p_min + 1) (K := K) (by omega)
            (fun p hp q hq hne ↦ hcov p (hPcolP p (Finset.mem_sdiff.mp hp).1)
              q (hPcolP q (Finset.mem_sdiff.mp hq).1) hne) hgood_deg
            (fun u hu ↦ (Finset.card_le_card (Finset.filter_subset_filter _ fun p hp ↦
              hPcolP p (Finset.mem_sdiff.mp hp).1)).trans (hcap_u u hu))
          have hsub_le : V₁ - 2 * K - 1 ≤ K * ((L₁ * L₂) / p_min) := by
            have : K * ((L₁ * L₂) / p_min + 1) = K * ((L₁ * L₂) / p_min) + K := by ring
            omega
          have hmul1 : (W - 2 * K - 1) * p_min ≤ K * (L₁ * L₂) :=
            (Nat.mul_le_mul_right p_min
              (by omega : W - 2 * K - 1 ≤ K * ((L₁ * L₂) / p_min))).trans
              (by rw [mul_assoc]; exact Nat.mul_le_mul_left K (Nat.div_mul_le_self _ _))
          have := Nat.mul_le_mul_right (K * (L₁ * L₂)) (by decide : 1 ≤ 25); linarith
    · right
      have hLines_prim : ∀ ℓ ∈ Lines, IsPrimDir ℓ.1 := fun _ hℓ ↦ by
        rcases Finset.mem_image.mp hℓ with ⟨p, hp, rfl⟩; exact hline_prim p hp
      have hinter : ∀ ℓ₁ ∈ Lines, ∀ ℓ₂ ∈ Lines, ℓ₁ ≠ ℓ₂ →
          ∃ u ∈ B, onLine ℓ₁ u ∧ onLine ℓ₂ u ∧
            (∀ u' ∈ B, onLine ℓ₁ u' → onLine ℓ₂ u' → u' = u) ∧
            (∀ p ∈ P_col, lineOf p = ℓ₁ ∨ lineOf p = ℓ₂ → (p : ℤ) ∣ f u) := by
        intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
        rcases Finset.mem_image.mp hℓ₁ with ⟨p₁, hp₁, rfl⟩
        rcases Finset.mem_image.mp hℓ₂ with ⟨p₂, hp₂, rfl⟩
        obtain ⟨u, huB, hp₁u, hp₂u⟩ := hcov p₁ (hPcolP p₁ hp₁) p₂ (hPcolP p₂ hp₂)
          (fun h ↦ hne (congrArg lineOf h))
        have hu1 := hline_sub p₁ hp₁ u (Finset.mem_filter.mpr ⟨huB, hp₁u⟩)
        have hu2 := hline_sub p₂ hp₂ u (Finset.mem_filter.mpr ⟨huB, hp₂u⟩)
        have huniq : ∀ u' ∈ B, onLine (lineOf p₁) u' → onLine (lineOf p₂) u' → u' = u :=
          fun _ _ hu'1 hu'2 ↦ by
            by_contra hne_u
            exact hne (line_eq_of_two_mem (hline_prim p₁ hp₁) (hline_prim p₂ hp₂)
              hne_u hu'1 hu1 hu'2 hu2)
        refine ⟨u, huB, hu1, hu2, huniq, fun p hp hor ↦ ?_⟩
        rcases hor with heq1 | heq2
        · obtain ⟨u', hu'B, hpu', hp₂u'⟩ := hcov p (hPcolP p hp) p₂ (hPcolP p₂ hp₂)
            (fun h ↦ hne (heq1.symm.trans (congrArg lineOf h)))
          rwa [← huniq u' hu'B (heq1 ▸ hline_sub p hp u' (Finset.mem_filter.mpr ⟨hu'B, hpu'⟩))
            (hline_sub p₂ hp₂ u' (Finset.mem_filter.mpr ⟨hu'B, hp₂u'⟩))]
        · obtain ⟨u', hu'B, hpu', hp₁u'⟩ := hcov p (hPcolP p hp) p₁ (hPcolP p₁ hp₁)
            (fun h ↦ hne ((congrArg lineOf h).symm.trans heq2))
          rwa [← huniq u' hu'B (hline_sub p₁ hp₁ u' (Finset.mem_filter.mpr ⟨hu'B, hp₁u'⟩))
            (heq2 ▸ hline_sub p hp u' (Finset.mem_filter.mpr ⟨hu'B, hpu'⟩))]
      have hdir_inj : Set.InjOn Prod.fst (Lines : Set ((ℤ × ℤ) × ℤ)) := fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ hfst ↦ by
        by_contra hne
        obtain ⟨u, _, hu1, hu2, _, _⟩ := hinter ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
        exact hne (Prod.ext hfst (by rw [← hu1, ← hu2, hfst]))
      let w : (ℤ × ℤ) × ℤ → ℕ := fun ℓ ↦ (P_col.filter fun p ↦ lineOf p = ℓ).card
      have hw_sum : ∑ ℓ ∈ Lines, w ℓ = V₁ := by
        dsimp only [w]; rw [← Finset.card_biUnion]
        · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_filter, Lines, Finset.mem_image]
          exact ⟨fun ⟨_, _, hp, _⟩ ↦ hp, fun hp ↦ ⟨lineOf p, ⟨p, hp, rfl⟩, hp, rfl⟩⟩
        · intro ℓ₁ _ ℓ₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          exact fun p h1 h2 ↦
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hw_pair : ∀ ℓ₁ ∈ Lines, ∀ ℓ₂ ∈ Lines, ℓ₁ ≠ ℓ₂ → w ℓ₁ + w ℓ₂ ≤ K :=
        fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne ↦ by
          obtain ⟨u, huB, _, _, _, hhit⟩ := hinter ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
          have hdisj : Disjoint (P_col.filter fun p ↦ lineOf p = ℓ₁)
              (P_col.filter fun p ↦ lineOf p = ℓ₂) := Finset.disjoint_left.mpr fun p h1 h2 ↦
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          rw [← Finset.card_union_of_disjoint hdisj]
          refine (Finset.card_le_card (fun p hp ↦ ?_)).trans (hcap_u u huB)
          rcases Finset.mem_union.mp hp with h1 | h2
          · exact Finset.mem_filter.mpr ⟨hPcolP p (Finset.mem_filter.mp h1).1,
              hhit p (Finset.mem_filter.mp h1).1 (Or.inl (Finset.mem_filter.mp h1).2)⟩
          · exact Finset.mem_filter.mpr ⟨hPcolP p (Finset.mem_filter.mp h2).1,
              hhit p (Finset.mem_filter.mp h2).1 (Or.inr (Finset.mem_filter.mp h2).2)⟩
      have hMK : 2 * V₁ ≤ M_L * K := hw_sum ▸ pairwise_weight_cap_sum Lines w K (by omega) hw_pair
      set T₀ := V₁ / K
      have hline_pts : ∀ ℓ ∈ Lines, T₀ ≤ (B.filter (onLine ℓ)).card := fun ℓ hℓ ↦ by
        have hsub : P_col ⊆ (B.filter (onLine ℓ)).biUnion fun u ↦
            P.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u := fun p hp ↦ by
          by_cases heq : lineOf p = ℓ
          · obtain ⟨u, hu⟩ := Finset.card_pos.mp
              (show 0 < (S p).card by have := (Finset.mem_filter.mp hp).2.1; omega)
            exact Finset.mem_biUnion.mpr ⟨u,
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, heq ▸ hline_sub p hp u hu⟩,
              Finset.mem_filter.mpr ⟨hPcolP p hp, (Finset.mem_filter.mp hu).2⟩⟩
          · obtain ⟨u, huB, hu1, _, _, hhit⟩ :=
              hinter ℓ hℓ (lineOf p) (Finset.mem_image_of_mem lineOf hp) (Ne.symm heq)
            exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨huB, hu1⟩,
              Finset.mem_filter.mpr ⟨hPcolP p hp, hhit p hp (Or.inr rfl)⟩⟩
        have hV1_le := (Finset.card_le_card hsub).trans
          (Finset.card_biUnion_le_card_mul _ _ K fun u hu ↦ hcap_u u (Finset.mem_filter.mp hu).1)
        exact Nat.div_le_of_le_mul (by linarith)
      have hcube_V₁ : (V₁ - K) * ((T₀ - 1) * (T₀ - 1)) ≤ (L₁ * L₂) * K := by
        by_cases hT : T₀ ≤ 1
        · simp [show T₀ - 1 = 0 by omega]
        · set D := T₀ - 1; have hD_pos : 0 < D := by omega
          have hbox_dir : ∀ ℓ ∈ Lines, D * ℓ.1.1.natAbs < L₁ ∧ D * ℓ.1.2.natAbs < L₂ :=
            fun ℓ hℓ ↦ by
              have := hline_pts ℓ hℓ
              obtain ⟨_, _, k_max, hkle, hbd1, hbd2, _, _, _⟩ :=
                line_box_geometry hL₁ hL₂ (hLines_prim ℓ hℓ)
                  (show 1 ≤ (B.filter (onLine ℓ)).card by omega)
              change (B.filter (onLine ℓ)).card ≤ k_max + 1 at hkle
              exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : D ≤ k_max)) hbd1,
                lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : D ≤ k_max)) hbd2⟩
          set L_axis := Lines.filter fun ℓ ↦ ℓ.1.1 = 0 ∨ ℓ.1.2 = 0
          set L_diag := Lines.filter fun ℓ ↦ ¬ (ℓ.1.1 = 0 ∨ ℓ.1.2 = 0)
          have haxis_le : L_axis.card ≤ 2 := by
            have hsub : L_axis.image Prod.fst ⊆
                ({((0 : ℤ), (1 : ℤ)), ((1 : ℤ), (0 : ℤ))} : Finset _) := fun _ hv ↦ by
              rcases Finset.mem_image.mp hv with ⟨ℓ, hℓ, rfl⟩
              have hpr := hLines_prim ℓ (Finset.mem_filter.mp hℓ).1
              rcases (Finset.mem_filter.mp hℓ).2 with h1 | h2
              · have : 0 < ℓ.1.2 := by rcases hpr.2 with h | ⟨_, h⟩ <;> omega
                have : ℓ.1.2.natAbs = 1 := by
                  have := hpr.1; rw [h1] at this; simpa [Int.gcd] using this
                rw [show ℓ.1 = (0, 1) from Prod.ext h1 (by omega)]; simp
              · have : 0 < ℓ.1.1 := by rcases hpr.2 with h | ⟨_, h⟩ <;> omega
                have : ℓ.1.1.natAbs = 1 := by
                  have := hpr.1; rw [h2] at this; simpa [Int.gcd] using this
                rw [show ℓ.1 = (1, 0) from Prod.ext (by omega) h2]; simp
            have hinj := hdir_inj.mono (Finset.filter_subset (fun ℓ ↦ ℓ.1.1 = 0 ∨ ℓ.1.2 = 0) Lines)
            exact (Finset.card_image_of_injOn hinj).symm.trans_le
              ((Finset.card_le_card hsub).trans (by decide))
          have hdiag_le : L_diag.card ≤ 2 * (L₁ / D) * (L₂ / D) := by
            let enc : (ℤ × ℤ) × ℤ → ℕ × Bool × ℕ :=
              fun ℓ ↦ (ℓ.1.1.natAbs, decide (0 < ℓ.1.2), ℓ.1.2.natAbs)
            set BoxEnc := Finset.Icc 1 (L₁ / D) ×ˢ ((Finset.univ : Finset Bool) ×ˢ
              Finset.Icc 1 (L₂ / D))
            have hsub : L_diag.image enc ⊆ BoxEnc := fun _ hy ↦ by
              rcases Finset.mem_image.mp hy with ⟨ℓ, hℓ, rfl⟩
              have hnz := (Finset.mem_filter.mp hℓ).2; push Not at hnz
              obtain ⟨hb1, hb2⟩ := hbox_dir ℓ (Finset.mem_filter.mp hℓ).1
              have h1 : ℓ.1.1.natAbs ≤ L₁ / D :=
                (Nat.le_div_iff_mul_le hD_pos).mpr (by rw [mul_comm]; omega)
              have h2 : ℓ.1.2.natAbs ≤ L₂ / D :=
                (Nat.le_div_iff_mul_le hD_pos).mpr (by rw [mul_comm]; omega)
              exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hnz.1, h1⟩,
                Finset.mem_product.mpr ⟨Finset.mem_univ _,
                  Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hnz.2, h2⟩⟩⟩
            have hinj : Set.InjOn enc (L_diag : Set _) := fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq ↦ by
              have h1L := (Finset.mem_filter.mp hℓ₁).1; have h2L := (Finset.mem_filter.mp hℓ₂).1
              have h1nz := (Finset.mem_filter.mp hℓ₁).2; have h2nz := (Finset.mem_filter.mp hℓ₂).2
              push Not at h1nz h2nz
              have hx1 : 0 < ℓ₁.1.1 := by rcases (hLines_prim ℓ₁ h1L).2 with h | ⟨h, _⟩ <;> omega
              have hx2 : 0 < ℓ₂.1.1 := by rcases (hLines_prim ℓ₂ h2L).2 with h | ⟨h, _⟩ <;> omega
              have h1eq : ℓ₁.1.1.natAbs = ℓ₂.1.1.natAbs := congrArg Prod.fst heq
              have h2sgn : 0 < ℓ₁.1.2 ↔ 0 < ℓ₂.1.2 :=
                decide_eq_decide.mp (congrArg (Prod.fst ∘ Prod.snd) heq)
              have h2abs : ℓ₁.1.2.natAbs = ℓ₂.1.2.natAbs := congrArg (Prod.snd ∘ Prod.snd) heq
              exact hdir_inj h1L h2L (Prod.ext (by omega) (by omega))
            calc L_diag.card = (L_diag.image enc).card := (Finset.card_image_of_injOn hinj).symm
              _ ≤ BoxEnc.card := Finset.card_le_card hsub
              _ = 2 * (L₁ / D) * (L₂ / D) := by
                  simp only [BoxEnc, Finset.card_product, Nat.card_Icc, Finset.card_univ,
                    Fintype.card_bool, Nat.add_sub_cancel]; ring
          have hM_le_sum : M_L ≤ 2 + 2 * (L₁ / D) * (L₂ / D) := by
            have htot : L_axis.card + L_diag.card = M_L := Finset.card_filter_add_card_filter_not
              (s := Lines) (p := fun ℓ ↦ ℓ.1.1 = 0 ∨ ℓ.1.2 = 0)
            omega
          have hdir_ineq : (M_L - 2) * (D * D) ≤ 2 * (L₁ * L₂) := by
            refine (Nat.mul_le_mul_right (D * D) (by omega :
              M_L - 2 ≤ 2 * (L₁ / D) * (L₂ / D))).trans ?_
            rw [show 2 * (L₁ / D) * (L₂ / D) * (D * D) =
              2 * (((L₁ / D) * D) * ((L₂ / D) * D)) by ring]
            have := Nat.div_mul_le_self L₁ D; have := Nat.div_mul_le_self L₂ D; gcongr
          exact cube_algebra_step hMK hdir_ineq
      have hdiv_mono := Nat.div_le_div_right (c := K) hW_col
      exact (Nat.mul_le_mul (Nat.sub_le_sub_right hW_col K)
        (Nat.mul_le_mul (Nat.sub_le_sub_right hdiv_mono 1)
          (Nat.sub_le_sub_right hdiv_mono 1))).trans hcube_V₁
  · left
    set V₂ := P_nc.card
    by_cases hV2 : V₂ ≤ 1
    · simp [show W - 2 * K - 1 = 0 by omega]
    · have hdeg_nc : ∀ p ∈ P_nc, (S p).card ≤ (25 * (L₁ * L₂)) / p_min := fun p hp ↦ by
        have hp₀ := (Finset.mem_filter.mp hp).1; have hpP := (Finset.mem_sdiff.mp hp₀).1
        have hnot : ¬ ((p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂) := fun h ↦
          (Finset.mem_sdiff.mp hp₀).2 (Finset.mem_filter.mpr ⟨hpP, h⟩)
        exact ((Nat.le_div_iff_mul_le (hP_prime p hpP).pos).mpr
          (noncollinear_card_mul_prime_le hL₁ hL₂ (hP_prime p hpP) hnot
            (Finset.mem_filter.mp hp).2)).trans (Nat.div_le_div_left (hP_ge p hpP) hp_min_pos)
      have hKR := pair_cover_card_sub_one_lt (Q := P_nc) (B := B)
        (fun p u ↦ (p : ℤ) ∣ f u) (R := (25 * (L₁ * L₂)) / p_min) (K := K) (by omega)
        (fun p hp q hq hne ↦ hcov p (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
          q (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1 hne)
        hdeg_nc
        (fun u hu ↦ (Finset.card_le_card (Finset.filter_subset_filter _ fun p hp ↦
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1)).trans (hcap_u u hu))
      have hstep : (W - 2 * K - 1) * p_min ≤ K * (25 * (L₁ * L₂)) :=
        (Nat.mul_le_mul_right p_min
          (by omega : W - 2 * K - 1 ≤ K * ((25 * (L₁ * L₂)) / p_min))).trans
          (by rw [mul_assoc]; exact Nat.mul_le_mul_left K (Nat.div_mul_le_self _ _))
      linarith

/-! ### Complete End-to-End Refutation of `BoundedRankStrongDivisorConjecture 2 α β` -/

private theorem eventually_rpow_lt_const_mul_rpow {γ₁ γ₂ c : ℝ} (hc : 0 < c) (hγ : γ₁ < γ₂) :
    ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ γ₁ < c * (n : ℝ) ^ γ₂ := by
  have ht := (tendsto_rpow_atTop (by linarith : 0 < γ₂ - γ₁)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), ht.eventually_gt_atTop c⁻¹] with n hn hgt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1 : 1 < c * (n : ℝ) ^ (γ₂ - γ₁) := by
    have := mul_lt_mul_of_pos_left hgt hc; rwa [mul_inv_cancel₀ hc.ne'] at this
  have h2 := mul_lt_mul_of_pos_left h1 (Real.rpow_pos_of_pos hn_pos γ₁)
  rw [mul_one, ← mul_assoc, mul_comm ((n : ℝ) ^ γ₁) c, mul_assoc, ← Real.rpow_add hn_pos,
    add_sub_cancel] at h2; exact h2

private theorem branch1_real_lower_bound {n V K L p_min : ℕ} {α : ℝ}
    (hn : 4 ≤ n) (h64V : 64 ≤ V) (h64K : 64 * K ≤ V)
    (hV_ge : Real.log 2 * Real.sqrt (n : ℝ) / Real.log (n : ℝ) ≤ (V : ℝ))
    (hK_le : (K : ℝ) ≤ 4 * (n : ℝ) ^ α / Real.log (n : ℝ))
    (hpmin : Real.sqrt (n : ℝ) / 8 < (p_min : ℝ))
    (hB1 : ((V - 2 * K) / 2 - 2 * K - 1) * p_min ≤ 25 * K * L) :
    (Real.log 2 / 8000) * (n : ℝ) ^ (1 - α) ≤ (L : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set W := (V - 2 * K) / 2
  have hW10 : (V : ℝ) / 10 ≤ ((W - 2 * K - 1 : ℕ) : ℝ) := by
    have : (V : ℝ) ≤ 8 * ((W - 2 * K - 1 : ℕ) : ℝ) + 7 := by
      exact_mod_cast (by omega : V ≤ 8 * (W - 2 * K - 1) + 7)
    have : (64 : ℝ) ≤ (V : ℝ) := by exact_mod_cast h64V
    linarith
  have hB1_real : ((W - 2 * K - 1 : ℕ) : ℝ) * (p_min : ℝ) ≤ 25 * (K : ℝ) * (L : ℝ) := by
    exact_mod_cast hB1
  have hLHS : (Real.log 2 / 80) * ((n : ℝ) / Real.log (n : ℝ)) ≤
      ((W - 2 * K - 1 : ℕ) : ℝ) * (p_min : ℝ) := by
    have h2 := mul_le_mul (show (Real.log 2 * Real.sqrt (n : ℝ) / Real.log (n : ℝ)) / 10 ≤
      ((W - 2 * K - 1 : ℕ) : ℝ) by linarith) hpmin.le (by positivity) (Nat.cast_nonneg _)
    rw [show ((Real.log 2 * Real.sqrt (n : ℝ) / Real.log (n : ℝ)) / 10) * (Real.sqrt (n : ℝ) / 8) =
      (Real.log 2 / 80) * ((Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) / Real.log (n : ℝ)) by ring,
      Real.mul_self_sqrt (Nat.cast_nonneg n)] at h2; exact h2
  have hRHS : 25 * (K : ℝ) * (L : ℝ) ≤ 100 * ((n : ℝ) ^ α / Real.log (n : ℝ)) * (L : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith [show 4 * (n : ℝ) ^ α / Real.log (n : ℝ) =
      4 * ((n : ℝ) ^ α / Real.log (n : ℝ)) by ring]) (Nat.cast_nonneg L)
  have hmul := mul_le_mul_of_nonneg_right (hLHS.trans (hB1_real.trans hRHS)) hlogn_pos.le
  rw [show (Real.log 2 / 80) * ((n : ℝ) / Real.log (n : ℝ)) * Real.log (n : ℝ) =
      (Real.log 2 / 80) * (n : ℝ) by field_simp,
    show 100 * ((n : ℝ) ^ α / Real.log (n : ℝ)) * (L : ℝ) * Real.log (n : ℝ) =
      100 * ((n : ℝ) ^ α * (L : ℝ)) by field_simp] at hmul
  rw [Real.rpow_sub hn_pos, Real.rpow_one, ← mul_div_assoc,
    div_le_iff₀ (Real.rpow_pos_of_pos hn_pos α)]; linarith

private theorem branch2_real_lower_bound {n V K L : ℕ} {α : ℝ}
    (hn : 4 ≤ n) (h64V : 64 ≤ V) (h64K : 64 * K ≤ V) (hK1 : 1 ≤ K)
    (hV_ge : Real.log 2 * Real.sqrt (n : ℝ) / Real.log (n : ℝ) ≤ (V : ℝ))
    (hK_le : (K : ℝ) ≤ 4 * (n : ℝ) ^ α / Real.log (n : ℝ))
    (hB2 : ((V - 2 * K) / 2 - K) * (((V - 2 * K) / 2 / K - 1) * ((V - 2 * K) / 2 / K - 1)) ≤
      L * K) :
    (Real.log 2 / 32) ^ 3 * (n : ℝ) ^ (3 / 2 - 3 * α) ≤ (L : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  set W := (V - 2 * K) / 2
  have hB2_real : ((W - K : ℕ) : ℝ) * (((W / K - 1 : ℕ) : ℝ) * ((W / K - 1 : ℕ) : ℝ)) ≤
      (L : ℝ) * (K : ℝ) := by exact_mod_cast hB2
  have hratio_ge : (Real.log 2 / 32) * (n : ℝ) ^ ((1 : ℝ) / 2 - α) ≤ (V : ℝ) / (8 * (K : ℝ)) := by
    have h1 := (div_le_div_of_nonneg_right hV_ge (by positivity :
        (0 : ℝ) ≤ 8 * (4 * (n : ℝ) ^ α / Real.log (n : ℝ)))).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg V) (by positivity)
        (mul_le_mul_of_nonneg_left hK_le (by norm_num : (0 : ℝ) ≤ 8)))
    rw [show Real.log 2 * Real.sqrt (n : ℝ) / Real.log (n : ℝ) /
        (8 * (4 * (n : ℝ) ^ α / Real.log (n : ℝ))) =
        (Real.log 2 / 32) * (n : ℝ) ^ ((1 : ℝ) / 2 - α) by
      rw [Real.rpow_sub hn_pos, ← Real.sqrt_eq_rpow]
      have : (n : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hn_pos α).ne'
      field_simp; norm_num] at h1; exact h1
  have hWmK : (V : ℝ) / 8 ≤ ((W - K : ℕ) : ℝ) := by
    have : (V : ℝ) ≤ 8 * ((W - K : ℕ) : ℝ) := by exact_mod_cast (by omega : V ≤ 8 * (W - K))
    linarith
  have hWK : (V : ℝ) / (8 * (K : ℝ)) ≤ ((W / K - 1 : ℕ) : ℝ) := by
    have hwk1 : 1 ≤ W / K := (Nat.le_div_iff_mul_le hK1).mpr (by omega)
    have := Nat.div_add_mod W K; have := Nat.mod_lt W hK1
    have : (W : ℝ) < (K : ℝ) * ((W / K : ℕ) : ℝ) + (K : ℝ) := by
      exact_mod_cast (by omega : W < K * (W / K) + K)
    have : (V : ℝ) ≤ 2 * (W : ℝ) + 1 + 2 * (K : ℝ) := by
      exact_mod_cast (by omega : V ≤ 2 * W + 1 + 2 * K)
    have : 64 * (K : ℝ) ≤ (V : ℝ) := by exact_mod_cast h64K
    have : (64 : ℝ) ≤ (V : ℝ) := by exact_mod_cast h64V
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (K : ℝ)), Nat.cast_sub hwk1, Nat.cast_one]
    linarith
  have hcube_ge : ((V : ℝ) / (8 * (K : ℝ))) ^ 3 ≤ (L : ℝ) := by
    have hmul := (mul_le_mul hWmK (mul_le_mul hWK hWK (by positivity) (Nat.cast_nonneg _))
      (by positivity) (Nat.cast_nonneg _)).trans hB2_real
    have : ((V : ℝ) / (8 * (K : ℝ))) ^ 3 * (K : ℝ) =
        (V : ℝ) / 8 * ((V : ℝ) / (8 * (K : ℝ)) * ((V : ℝ) / (8 * (K : ℝ)))) := by field_simp
    exact le_of_mul_le_mul_right (by linarith) hK_pos
  refine le_trans ?_ hcube_ge
  have h1 := pow_le_pow_left₀ (by positivity) hratio_ge 3
  rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
    show ((1 : ℝ) / 2 - α) * (3 : ℕ) = 3 / 2 - 3 * α by norm_num; ring] at h1; exact h1

/-- Complete unconditional refutation of Umans and Wang's `BoundedRankStrongDivisorConjecture 2 α β`
across the full exponent range `0 < α < 1 / 2` and
`2 * β < if α ≤ 1 / 4 then 1 - α else 3 / 2 - 3 * α`, proved end-to-end from Mathlib's Chebyshev
bounds and the zero-bounded-scale rank-2 GAP semiprime-cover lower bound. -/
theorem not_boundedRankStrongDivisorConjecture_two
    (α β : ℝ) (hα₀ : 0 < α) (hα_half : α < 1 / 2)
    (hβ : 2 * β < if α ≤ 1 / 4 then 1 - α else 3 / 2 - 3 * α) :
    ¬ BoundedRankStrongDivisorConjecture 2 α β := by
  have hβ₁ : 2 * β < 1 - α := by split_ifs at hβ with h <;> linarith
  have hβ₂ : 2 * β < 3 / 2 - 3 * α := by split_ifs at hβ with h <;> linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hratio_K : ∀ᶠ n : ℕ in Filter.atTop, 4 * (n : ℝ) ^ α / Real.log (n : ℝ) ≤
      (Real.log 2 / 64) * Real.sqrt (n : ℝ) / Real.log (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), eventually_rpow_lt_const_mul_rpow (γ₁ := α)
      (γ₂ := 1 / 2) (c := Real.log 2 / 256) (by positivity) hα_half] with n hn h
    have hlog := Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < n)
    rw [Real.sqrt_eq_rpow]; exact div_le_div_of_nonneg_right (by linarith) hlog.le
  have hV_large : ∀ᶠ n : ℕ in Filter.atTop,
      64 ≤ Real.log 2 * Real.sqrt (n : ℝ) / Real.log (n : ℝ) := by
    have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).bound
      (by positivity : (0 : ℝ) < Real.log 2 / 64)
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ),
      tendsto_natCast_atTop_atTop.eventually hlog] with n hn hln
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos := Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < n)
    rw [Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hln
    have hsqrt_ge : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    rw [le_div_iff₀ hlog_pos]; nlinarith
  have hK_ge1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ 4 * (n : ℝ) ^ α / Real.log (n : ℝ) := by
    have hlog := (isLittleO_log_rpow_atTop hα₀).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ),
      tendsto_natCast_atTop_atTop.eventually hlog] with n hn hln
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos := Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < n)
    rw [Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
      one_mul] at hln
    rw [le_div_iff₀ hlog_pos]; linarith
  have hev := ((((((Filter.eventually_ge_atTop 4096).and eventually_card_primeBand_ge).and
    hratio_K).and hV_large).and hK_ge1).and
      (eventually_rpow_lt_const_mul_rpow (c := Real.log 2 / 8000) (by positivity) hβ₁)).and
      (eventually_rpow_lt_const_mul_rpow (c := (Real.log 2 / 32) ^ 3) (by positivity) hβ₂)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  rintro ⟨_, _, _, hconj⟩
  obtain ⟨n, hn, S, T, hrank, hSne, hTne, _, _, _, _, hvS, _, hpS, hpT, hdiv⟩ := hconj N₀
  obtain ⟨⟨⟨⟨⟨⟨hn4096, hV_ge⟩, hK_small⟩, hV64⟩, hK1_real⟩, hlt1⟩, hlt2⟩ := hN₀ n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rcases S with ⟨_ | ⟨p₁, cs₁⟩⟩; · exact hSne rfl
  rcases T with ⟨_ | ⟨p₂, cs₂⟩⟩; · exact hTne rfl
  have hcs₁ : cs₁ = [] := List.eq_nil_of_length_eq_zero (by
    simp only [GeneralizedAP.dim_eq_length, List.length_cons] at hrank; omega)
  have hcs₂ : cs₂ = [] := List.eq_nil_of_length_eq_zero (by
    simp only [GeneralizedAP.dim_eq_length, List.length_cons] at hrank; omega)
  subst hcs₁ hcs₂
  set L₁ := p₁.bound + 1; set L₂ := p₂.bound + 1
  have hL_le : ((L₁ * L₂ : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β) := by
    rw [Nat.cast_mul]
    simp only [GeneralizedAP.prodSize_cons, GeneralizedAP.prodSize_nil, mul_one] at hpS hpT
    exact (mul_le_mul hpS hpT (Nat.cast_nonneg _) (Real.rpow_nonneg hn_pos.le _)).trans_eq
      (by rw [← Real.rpow_add hn_pos, ← two_mul])
  set c : ℤ := (p₁.start : ℤ) - (p₂.start : ℤ)
  set a₁ : ℤ := (p₁.step : ℤ); set a₂ : ℤ := -(p₂.step : ℤ)
  set H : ℕ := ⌊Real.exp ((n : ℝ) ^ α)⌋₊; set K : ℕ := ⌊4 * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊
  set p_min : ℕ := ⌊Real.sqrt (n : ℝ) / 8⌋₊ + 1
  have hB_val : ∀ u ∈ Finset.range L₁ ×ˢ Finset.range L₂,
      0 < c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ∧ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ≤ H := by
    intro u hu; rcases Finset.mem_product.mp hu with ⟨hu1, hu2⟩
    set s := p₁.start + u.1 * p₁.step; set t := p₂.start + u.2 * p₂.step
    have hs : s ∈ (GeneralizedAP.mk [p₁]).toFinset := GeneralizedAP.toFinset_singleton p₁ ▸
      ArithProg.mem_toFinset.mpr ⟨u.1, Nat.lt_succ_iff.mp (Finset.mem_range.mp hu1), rfl⟩
    have ht : t ∈ (GeneralizedAP.mk [p₂]).toFinset := GeneralizedAP.toFinset_singleton p₂ ▸
      ArithProg.mem_toFinset.mpr ⟨u.2, Nat.lt_succ_iff.mp (Finset.mem_range.mp hu2), rfl⟩
    have hval_eq : c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) = (s : ℤ) - (t : ℤ) := by
      dsimp only [c, a₁, a₂, s, t]; push_cast; ring
    have hpos : (0 : ℤ) < (s : ℤ) - (t : ℤ) := hdiv.1 _ ⟨s, hs, t, ht, rfl⟩
    have hle_H : s - t ≤ H := Nat.le_floor ((Nat.cast_le.mpr (Nat.sub_le s t)).trans (hvS s hs).2)
    rw [hval_eq]; exact ⟨hpos, by omega⟩
  have hcov : ∀ p ∈ primeBand n, ∀ q ∈ primeBand n, p ≠ q →
      ∃ u ∈ Finset.range L₁ ×ˢ Finset.range L₂,
        (p : ℤ) ∣ (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)) ∧
        (q : ℤ) ∣ (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)) := fun p hp q hq _ ↦ by
    obtain ⟨_, ⟨s, hs, t, ht, rfl⟩, hdvd⟩ := hdiv.2 (p * q)
      (Nat.mul_pos (mem_primeBand_prime hp).pos (mem_primeBand_prime hq).pos)
      (mem_primeBand_mul_le hp hq)
    rw [GeneralizedAP.toFinset_singleton] at hs ht
    obtain ⟨j₁, hj₁, rfl⟩ := ArithProg.mem_toFinset.mp hs
    obtain ⟨j₂, hj₂, rfl⟩ := ArithProg.mem_toFinset.mp ht
    have hid : c + a₁ * (j₁ : ℤ) + a₂ * (j₂ : ℤ) =
        ((p₁.start + j₁ * p₁.step : ℕ) : ℤ) - ((p₂.start + j₂ * p₂.step : ℕ) : ℤ) := by
      dsimp only [c, a₁, a₂]; push_cast; ring
    exact ⟨(j₁, j₂), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj₁),
      Finset.mem_range.mpr (Nat.lt_succ_of_le hj₂)⟩,
      by rw [hid]; exact dvd_trans (by exact_mod_cast dvd_mul_right p q) hdvd,
      by rw [hid]; exact dvd_trans (by exact_mod_cast dvd_mul_left q p) hdvd⟩
  have h64V : 64 ≤ (primeBand n).card := by exact_mod_cast (hV64.trans hV_ge)
  have hK_le_real : (K : ℝ) ≤ 4 * (n : ℝ) ^ α / Real.log (n : ℝ) := Nat.floor_le (by positivity)
  have hK1 : 1 ≤ K := Nat.le_floor (by simpa only [Nat.cast_one] using hK1_real)
  have h64K : 64 * K ≤ (primeBand n).card := by
    have h1 := mul_le_mul_of_nonneg_left (hK_le_real.trans hK_small) (by norm_num : (0 : ℝ) ≤ 64)
    have h2 : 64 * ((Real.log 2 / 64) * Real.sqrt (n : ℝ) / Real.log (n : ℝ)) =
        Real.log 2 * Real.sqrt (n : ℝ) / Real.log (n : ℝ) := by ring
    exact_mod_cast (show 64 * (K : ℝ) ≤ ((primeBand n).card : ℝ) by linarith)
  have hpmin_real : Real.sqrt (n : ℝ) / 8 < (p_min : ℝ) := by
    dsimp only [p_min]; exact_mod_cast Nat.lt_floor_add_one (Real.sqrt (n : ℝ) / 8)
  rcases rank2_gap_semiprime_cover_lower_bound (Nat.succ_pos _) (Nat.succ_pos _)
    (by omega : 2 ≤ (primeBand n).card) (fun _ hp ↦ mem_primeBand_prime hp)
    (fun p hp ↦ Nat.succ_le_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1) hB_val
    (fun m hm_pos hm_le ↦ card_primeBand_divisors_le hn4096 hm_pos
      ((Nat.cast_le.mpr hm_le).trans (Nat.floor_le (Real.exp_nonneg _)))) hcov with hB1 | hB2
  · linarith [branch1_real_lower_bound (by omega) h64V h64K hV_ge hK_le_real hpmin_real hB1,
      hL_le, hlt1]
  · linarith [branch2_real_lower_bound (by omega) h64V h64K hK1 hV_ge hK_le_real hB2, hL_le, hlt2]

end Papers.rank2_umans_wang_refutation

end
