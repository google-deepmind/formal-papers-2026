module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

import PaperLib.NumberTheory.ExplicitPrimeBounds.Rosser1941
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short-Interval Prime Bands and Divisor-Cap Bounds via Rosser (1941)

This internal helper module provides sharp short-interval prime-band cardinality lower bounds
and divisor-count upper bounds derived from `PaperLib.NumberTheory.ExplicitPrimeBounds.Rosser1941`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems.
-/

public section

namespace Papers.rank2_umans_wang_refutation

open scoped BigOperators

/-- Prime band `(⌊lam * x⌋₊, ⌊x⌋₊] ∩ Primes` at real scale `x` and ratio `lam`. -/
@[expose] noncomputable def scaledPrimeBand (lam x : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊lam * x⌋₊ ⌊x⌋₊).filter Nat.Prime

/-- Every element of `scaledPrimeBand lam x` is prime. -/
theorem mem_scaledPrimeBand_prime {lam x : ℝ} {p : ℕ} (hp : p ∈ scaledPrimeBand lam x) :
    Nat.Prime p :=
  (Finset.mem_filter.mp hp).2

/-- Every element of `scaledPrimeBand lam x` strictly exceeds `lam * x`. -/
theorem mem_scaledPrimeBand_gt {lam x : ℝ} {p : ℕ} (hp : p ∈ scaledPrimeBand lam x) :
    lam * x < (p : ℝ) :=
  Nat.lt_of_floor_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1

/-- Every element of `scaledPrimeBand lam x` is at most `x` when `0 ≤ x`. -/
theorem mem_scaledPrimeBand_le {lam x : ℝ} {p : ℕ} (hx : 0 ≤ x)
    (hp : p ∈ scaledPrimeBand lam x) : (p : ℝ) ≤ x :=
  (Nat.le_floor_iff hx).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2

private theorem card_filter_Ioc_prime_add_primeCounting {a b : ℕ} (hab : a ≤ b) :
    ((Finset.Ioc a b).filter Nat.Prime).card + Nat.primeCounting a = Nat.primeCounting b := by
  have hcount : ∀ k : ℕ, Nat.primeCounting k = ((Finset.range (k + 1)).filter Nat.Prime).card := by
    intro k; rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  rw [hcount a, hcount b]
  have hunion : (Finset.range (b + 1)).filter Nat.Prime =
      ((Finset.Ioc a b).filter Nat.Prime) ∪ ((Finset.range (a + 1)).filter Nat.Prime) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Ioc, Finset.mem_range]
    constructor
    · intro ⟨hpb, hpr⟩
      by_cases hpa : p ≤ a
      · exact Or.inr ⟨by omega, hpr⟩
      · exact Or.inl ⟨⟨by omega, by omega⟩, hpr⟩
    · rintro (⟨⟨_, hpb⟩, hpr⟩ | ⟨hpa, hpr⟩)
      · exact ⟨by omega, hpr⟩
      · exact ⟨by omega, hpr⟩
  have hdisj : Disjoint ((Finset.Ioc a b).filter Nat.Prime)
      ((Finset.range (a + 1)).filter Nat.Prime) := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).1
    have := Finset.mem_range.mp (Finset.mem_filter.mp h2).1; omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- Sharp short-interval prime count from Rosser (1941): for any `0 < lam < 1` and `c < 1 - lam`,
eventually as `x → ∞`, `|(⌊lam * x⌋₊, ⌊x⌋₊] ∩ Primes| ≥ c * x / log x`. -/
theorem eventually_card_scaledPrimeBand_ge {lam c : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hc : c < 1 - lam) :
    ∀ᶠ x : ℝ in Filter.atTop,
      c * x / Real.log x ≤ ((scaledPrimeBand lam x).card : ℝ) := by
  set δ : ℝ := (1 - lam - c) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  set C : ℝ := 4 - Real.log (lam / 2)
  have hlog_lam2_neg : Real.log (lam / 2) < 0 := Real.log_neg (by positivity) (by linarith)
  have hC_pos : 0 < C := by dsimp only [C]; linarith
  have hlog_ge1 := Real.tendsto_log_atTop.eventually_ge_atTop
    (max (max 2 ((2 * (1 - δ) + 1) / δ)) (max (C + 1) ((lam + δ) * C / δ)))
  have hlog_le_x : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ x := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < x)]
  filter_upwards [Filter.eventually_ge_atTop (max (110 / lam) (2 / lam)),
    hlog_ge1, hlog_le_x] with x hx_big hlog_big hlogx_le
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 / lam)
    (le_trans (le_max_right _ _) hx_big)
  have hlamx_ge : 110 ≤ lam * x := by
    have h1 : 110 / lam ≤ x := le_trans (le_max_left _ _) hx_big
    linarith [(div_le_iff₀ hlam0).mp h1]
  have h2_le_lamx : 2 ≤ lam * x := by linarith
  set N₁ := ⌊lam * x⌋₊; set N₂ := ⌊x⌋₊
  have hN₁_ge : 55 ≤ N₁ := Nat.le_floor (by norm_num; linarith)
  have hN₁_le_N₂ : N₁ ≤ N₂ := Nat.floor_le_floor (by nlinarith)
  have hN₂_ge : 55 ≤ N₂ := le_trans hN₁_ge hN₁_le_N₂
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2)
    (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlog_big)
  have hN₂_hi : (N₂ : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hN₂_lo : x - 1 < (N₂ : ℝ) := by linarith [Nat.lt_floor_add_one x]
  have hN₁_hi : (N₁ : ℝ) ≤ lam * x := Nat.floor_le (by positivity)
  have hN₁_lo : (lam / 2) * x ≤ (N₁ : ℝ) := by
    have := Nat.lt_floor_add_one (lam * x); linarith
  have hlogN₂_le : Real.log (N₂ : ℝ) ≤ Real.log x :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < N₂)) hN₂_hi
  have hlogN₁_ge : Real.log x - C ≤ Real.log (N₁ : ℝ) - 4 := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (lam / 2) * x) hN₁_lo
    rw [Real.log_mul (by positivity) hx_pos.ne'] at h1
    dsimp only [C]; linarith
  have hlogx_gt_C : 0 < Real.log x - C := by
    have := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlog_big; linarith
  have hpi₂ : (1 - δ) * x / Real.log x < (Nat.primeCounting N₂ : ℝ) := by
    have hR := _root_.Nat.div_log_add_two_lt_primeCounting hN₂_ge
    refine lt_of_le_of_lt ?_ hR
    have h1 : (1 - δ) * x / Real.log x ≤ (x - 1) / (Real.log x + 2) := by
      rw [div_le_div_iff₀ hlogx_pos (by linarith)]
      have hlog_ge_ratio : (2 * (1 - δ) + 1) / δ ≤ Real.log x :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlog_big
      have hmul : 2 * (1 - δ) + 1 ≤ δ * Real.log x := by
        linarith [(div_le_iff₀ hδ).mp hlog_ge_ratio]
      nlinarith
    have h2 : (x - 1) / (Real.log x + 2) ≤ (N₂ : ℝ) / (Real.log (N₂ : ℝ) + 2) := by
      have hlogN₂_pos : 0 < Real.log (N₂ : ℝ) + 2 := by
        have := _root_.Nat.four_lt_log hN₂_ge; linarith
      exact (div_le_div_of_nonneg_right hN₂_lo.le (by linarith)).trans
        (div_le_div_of_nonneg_left (by positivity) hlogN₂_pos (by linarith))
    exact h1.trans h2
  have hpi₁ : (Nat.primeCounting N₁ : ℝ) < (lam + δ) * x / Real.log x := by
    have hR := _root_.Nat.primeCounting_lt_div_log_sub_four hN₁_ge
    refine lt_of_lt_of_le hR ?_
    have hlogN₁_pos : 0 < Real.log (N₁ : ℝ) - 4 := by
      have := _root_.Nat.four_lt_log hN₁_ge; linarith
    have h1 : (N₁ : ℝ) / (Real.log (N₁ : ℝ) - 4) ≤ lam * x / (Real.log x - C) :=
      (div_le_div_of_nonneg_right hN₁_hi hlogN₁_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) hlogx_gt_C hlogN₁_ge)
    have h2 : lam * x / (Real.log x - C) ≤ (lam + δ) * x / Real.log x := by
      rw [div_le_div_iff₀ hlogx_gt_C hlogx_pos]
      have hlog_ge_ratio : (lam + δ) * C / δ ≤ Real.log x :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlog_big
      have hmul : (lam + δ) * C ≤ δ * Real.log x := by
        linarith [(div_le_iff₀ hδ).mp hlog_ge_ratio]
      nlinarith
    exact h1.trans h2
  have hcard_eq : ((scaledPrimeBand lam x).card : ℝ) =
      (Nat.primeCounting N₂ : ℝ) - (Nat.primeCounting N₁ : ℝ) := by
    have hnat := card_filter_Ioc_prime_add_primeCounting hN₁_le_N₂
    have hreal : ((scaledPrimeBand lam x).card : ℝ) + (Nat.primeCounting N₁ : ℝ) =
        (Nat.primeCounting N₂ : ℝ) := by exact_mod_cast hnat
    linarith
  rw [hcard_eq]
  have hdiff : (1 - δ) * x / Real.log x - (lam + δ) * x / Real.log x = c * x / Real.log x := by
    dsimp only [δ]; ring
  linarith

/-- Divisor-count upper bound in a scaled prime band `scaledPrimeBand lam (n ^ θ)`: for any
`0 < lam`, `0 < θ`, `C > 1 / θ`, eventually for all `n` every `m ∈ (0, exp(n^α)]` has at most
`⌊C * n ^ α / log n⌋₊` prime divisors in `scaledPrimeBand lam (n ^ θ)`. -/
theorem eventually_card_scaledPrimeBand_divisors_le {lam θ α C : ℝ}
    (hlam0 : 0 < lam) (hθ : 0 < θ) (hC : 1 / θ < C) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ m : ℕ, 0 < m → (m : ℝ) ≤ Real.exp ((n : ℝ) ^ α) →
      ((scaledPrimeBand lam ((n : ℝ) ^ θ)).filter fun p ↦ p ∣ m).card ≤
        ⌊C * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ := by
  have hC_pos : 0 < C := lt_trans (by positivity) hC
  have hinv_lt : 1 / C < θ := by
    rw [div_lt_iff₀ hC_pos]
    have := (div_lt_iff₀ hθ).mp hC; linarith
  have hpow := (tendsto_rpow_atTop (by linarith : 0 < θ - 1 / C)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hpow.eventually_ge_atTop lam⁻¹]
    with n hn4 hge m hm_pos hm_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlam_pow : (n : ℝ) ^ (1 / C) ≤ lam * (n : ℝ) ^ θ := by
    have h1 : 1 ≤ lam * (n : ℝ) ^ (θ - 1 / C) := by
      have := mul_le_mul_of_nonneg_left hge hlam0.le; rwa [mul_inv_cancel₀ hlam0.ne'] at this
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn_pos.le (1 / C))
    rw [one_mul, mul_assoc, ← Real.rpow_add hn_pos, sub_add_cancel] at h2; exact h2
  set D := (scaledPrimeBand lam ((n : ℝ) ^ θ)).filter fun p ↦ p ∣ m
  have hprod_dvd : (∏ p ∈ D, p) ∣ m := Finset.prod_primes_dvd m
    (fun _ hp ↦ (mem_scaledPrimeBand_prime (Finset.mem_filter.mp hp).1).prime)
    (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
  have hprod_pos : 0 < ∏ p ∈ D, p :=
    Finset.prod_pos fun _ hp ↦ (mem_scaledPrimeBand_prime (Finset.mem_filter.mp hp).1).pos
  have hsum_log : (D.card : ℝ) * (Real.log (n : ℝ) / C) ≤ (n : ℝ) ^ α := by
    have h1 : (D.card : ℝ) * (Real.log (n : ℝ) / C) ≤ ∑ p ∈ D, Real.log (p : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _)
        (hlam_pow.trans_lt (mem_scaledPrimeBand_gt (Finset.mem_filter.mp hp).1)).le
      rw [Real.log_rpow hn_pos] at h
      linarith [show (1 / C) * Real.log (n : ℝ) = Real.log (n : ℝ) / C by ring]
    have h2 : ∑ p ∈ D, Real.log (p : ℝ) = Real.log ((∏ p ∈ D, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod]
      exact fun _ hp ↦ by
        exact_mod_cast (mem_scaledPrimeBand_prime (Finset.mem_filter.mp hp).1).pos.ne'
    have h3 : Real.log ((∏ p ∈ D, p : ℕ) : ℝ) ≤ (n : ℝ) ^ α :=
      (Real.log_le_log (by exact_mod_cast hprod_pos)
        ((Nat.cast_le.mpr (Nat.le_of_dvd hm_pos hprod_dvd)).trans hm_le)).trans_eq (Real.log_exp _)
    linarith
  exact Nat.le_floor ((le_div_iff₀ hlogn_pos).mpr (by
    have h := mul_le_mul_of_nonneg_left hsum_log hC_pos.le
    rw [show C * ((D.card : ℝ) * (Real.log (n : ℝ) / C)) = (D.card : ℝ) * Real.log (n : ℝ) by
      field_simp] at h
    exact h))

/-- Eventual power comparison `n ^ γ₁ < c * n ^ γ₂` for `0 < c` and `γ₁ < γ₂`. -/
theorem eventually_rpow_lt_const_mul_rpow {γ₁ γ₂ c : ℝ} (hc : 0 < c) (hγ : γ₁ < γ₂) :
    ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ γ₁ < c * (n : ℝ) ^ γ₂ := by
  have ht := (tendsto_rpow_atTop (by linarith : 0 < γ₂ - γ₁)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), ht.eventually_gt_atTop c⁻¹] with n hn hgt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1 : 1 < c * (n : ℝ) ^ (γ₂ - γ₁) := by
    have := mul_lt_mul_of_pos_left hgt hc; rwa [mul_inv_cancel₀ hc.ne'] at this
  have h2 := mul_lt_mul_of_pos_left h1 (Real.rpow_pos_of_pos hn_pos γ₁)
  rw [mul_one, ← mul_assoc, mul_comm ((n : ℝ) ^ γ₁) c, mul_assoc, ← Real.rpow_add hn_pos,
    add_sub_cancel] at h2; exact h2

end Papers.rank2_umans_wang_refutation

end
