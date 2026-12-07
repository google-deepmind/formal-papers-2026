module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.rank2_umans_wang_refutation.CriticalAlgebraicCurveCollapse
public import Papers.rank2_umans_wang_refutation.PrimeBandRosser
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Critical `(1 / 3, 1 / 3)` Height, Smooth-Absorption, and Parabolic Barriers (`Theorems B-1..B-3`)

This module formalizes unconditionally (under standard Lean axioms `[propext, Classical.choice,
Quot.sound]`) Theorems B-1, Tightened B-2, and B-3 at the critical `(1 / 3, 1 / 3)` regime:

* `Papers.rank2_umans_wang_refutation.eventually_log_lcm_ge`: asymptotic PNT/Chebyshev lower bound
  `(1 - ε) * n ≤ log (lcm(1, ..., n))` derived directly from `PrimeBandRosser`.
* **Theorem B-1** (`critical_height_phase_transition_refutation`,
  `critical_height_base2_refutation`, `critical_height_two_rpow_third_refutation`): unconditional
  refutation of ALL ranks whenever `|B| ≤ C * n ^ (2 / 3)` and `H ≤ exp (c * n ^ (1 / 3))` with
  `C * c < 1` (including `H ≤ 2 ^ (n ^ (1 / 3))`).
* **Tightened Theorem B-2** (`zero_smooth_absorption_dvd`, `zero_smooth_absorption_log_le`,
  `zero_smooth_absorption_canonical_o`): exact finite-`n` divisibility
  `g ^ (|B| - 1) * lcm(1..n) ∣ ∏ u ∈ B, f u`, exact log inequality
  `(|B| - 1) * log g ≤ |B| * log H - log (lcm(1..n))`, and canonical `log g = o(n ^ (1 / 3))`.
* **Theorem B-3** (`parabolic_nonneg_product_span_card_le`, `pairwise_sum_le_half_mul`,
  `parabolic_height_barrier_twoSided`, `parabolic_height_barrier_oneSided`): exact parabolic
  height barriers `c ≥ c₀ + √(2 / C₂)` (two-sided) and `c ≥ c₀ + 2 / √C₂` (one-sided).
-/

public section

namespace Papers.rank2_umans_wang_refutation

open scoped BigOperators

/-! ### 1. Asymptotic `lcm(1..n)` Lower Bound from `PrimeBandRosser` -/

private theorem lcm_Icc_one_pos {n : ℕ} : 0 < (Finset.Icc 1 n).lcm id := by
  refine Nat.pos_of_ne_zero ?_
  intro h0
  rw [Finset.lcm_eq_zero_iff] at h0
  rcases h0 with ⟨x, hx, hx0⟩
  have h1 := (Finset.mem_Icc.mp hx).1
  dsimp only [id] at hx0
  omega

private theorem prod_primes_dvd_of_forall_dvd {P : Finset ℕ} {m : ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p) (hd : ∀ p ∈ P, p ∣ m) : (∏ p ∈ P, p) ∣ m := by
  classical
  have hcop_prod : ∀ (p : ℕ) (s : Finset ℕ), (∀ q ∈ s, Nat.Coprime p q) →
      Nat.Coprime p (∏ q ∈ s, q) := by
    intro p s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert q t hqt iht =>
      intro hc
      rw [Finset.prod_insert hqt]
      exact (hc q (Finset.mem_insert_self q t)).mul_right
        (iht fun r hr ↦ hc r (Finset.mem_insert_of_mem hr))
  induction P using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hpr : Nat.Prime p := hP p (Finset.mem_insert_self p s)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      hcop_prod p s fun q hq ↦
        (Nat.coprime_primes hpr (hP q (Finset.mem_insert_of_mem hq))).mpr (fun h ↦ hp (h ▸ hq))
    exact hcop.mul_dvd_of_dvd_of_dvd (hd p (Finset.mem_insert_self p s))
      (ih (fun q hq ↦ hP q (Finset.mem_insert_of_mem hq))
        (fun q hq ↦ hd q (Finset.mem_insert_of_mem hq)))

/-- Asymptotic PNT/Chebyshev lower bound on `log (lcm(1, ..., n))`: for every `ε > 0`, eventually
`(1 - ε) * n ≤ Real.log ((Finset.Icc 1 n).lcm id)`. -/
theorem eventually_log_lcm_ge {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (1 - ε) * (n : ℝ) ≤ Real.log (((Finset.Icc 1 n).lcm id : ℕ) : ℝ) := by
  set δ : ℝ := min (ε / 4) (1 / 4)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_q : δ ≤ 1 / 4 := min_le_right _ _
  have hδ_le_e : δ ≤ ε / 4 := min_le_left _ _
  set lam : ℝ := δ
  set c : ℝ := 1 - 2 * δ
  have hlam0 : 0 < lam := hδ_pos
  have hlam1 : lam < 1 := by dsimp only [lam]; linarith
  have hc_lt : c < 1 - lam := by dsimp only [c, lam]; linarith
  have hcard_ev := tendsto_natCast_atTop_atTop.eventually
    (eventually_card_scaledPrimeBand_ge hlam0 hlam1 hc_lt)
  have hlog_ev := tendsto_natCast_atTop_atTop.eventually
    (Real.tendsto_log_atTop.eventually_ge_atTop (max 2 ((-Real.log lam) / δ)))
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hcard_ev, hlog_ev] with n hn hcard hlog_big
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hlog_big)
  set P := scaledPrimeBand lam (n : ℝ)
  have hprod_dvd : (∏ p ∈ P, p) ∣ (Finset.Icc 1 n).lcm id := by
    refine prod_primes_dvd_of_forall_dvd (fun p hp ↦ mem_scaledPrimeBand_prime hp) ?_
    intro p hp
    have hpr := mem_scaledPrimeBand_prime hp
    have hle : p ≤ n := by exact_mod_cast mem_scaledPrimeBand_le hn_pos.le hp
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hpr.one_lt.le, hle⟩)
  have hprod_pos : 0 < ∏ p ∈ P, p := Finset.prod_pos fun p hp ↦ (mem_scaledPrimeBand_prime hp).pos
  have hprod_le : ((∏ p ∈ P, p : ℕ) : ℝ) ≤ (((Finset.Icc 1 n).lcm id : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.le_of_dvd lcm_Icc_one_pos hprod_dvd)
  have hlog_le : Real.log ((∏ p ∈ P, p : ℕ) : ℝ) ≤
      Real.log (((Finset.Icc 1 n).lcm id : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast hprod_pos) hprod_le
  have hsum_eq : Real.log ((∏ p ∈ P, p : ℕ) : ℝ) = ∑ p ∈ P, Real.log (p : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    exact fun p hp ↦ by exact_mod_cast (mem_scaledPrimeBand_prime hp).pos.ne'
  have hlog_lam_add : (1 - δ) * Real.log (n : ℝ) ≤ Real.log (lam * (n : ℝ)) := by
    rw [Real.log_mul hlam0.ne' hn_pos.ne']
    have h1 : (-Real.log lam) / δ ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlog_big
    have h2 : -Real.log lam ≤ δ * Real.log (n : ℝ) := by linarith [(div_le_iff₀ hδ_pos).mp h1]
    linarith
  have hsum_ge : (P.card : ℝ) * ((1 - δ) * Real.log (n : ℝ)) ≤ ∑ p ∈ P, Real.log (p : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp ↦ hlog_lam_add.trans ?_
    exact Real.log_le_log (by positivity) (mem_scaledPrimeBand_gt hp).le
  have hmain : c * (1 - δ) * (n : ℝ) ≤ (P.card : ℝ) * ((1 - δ) * Real.log (n : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right hcard (show 0 ≤ (1 - δ) * Real.log (n : ℝ) by
      have : 0 ≤ 1 - δ := by linarith
      positivity)
    refine le_trans ?_ h1
    have hrew : c * (n : ℝ) / Real.log (n : ℝ) * ((1 - δ) * Real.log (n : ℝ)) =
        c * (1 - δ) * (n : ℝ) := by field_simp [hlog_pos.ne']
    rw [hrew]
  have hcoeff : 1 - ε ≤ c * (1 - δ) := by dsimp only [c]; nlinarith
  have hfinal : (1 - ε) * (n : ℝ) ≤ c * (1 - δ) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hcoeff hn_pos.le
  linarith

/-! ### 2. Theorem B-1: Height-Constant Phase Transition `C * c < 1` (All Ranks) -/

/-- **Theorem B-1 (`C * c < 1` Refutation, All Ranks):**
For ANY `C > 0` and `c > 0` with `C * c < 1`, eventually as `n → ∞`, NO finite index set `B`
of size `|B| ≤ C * n ^ (2 / 3)` and values `0 < f u ≤ exp (c * n ^ (1 / 3))` can cover multiples
of every integer `1 ≤ i ≤ n`. -/
theorem critical_height_phase_transition_refutation {C c : ℝ}
    (_hC : 0 < C) (hc : 0 < c) (hCc : C * c < 1) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ {α : Type*} (B : Finset α) (f : α → ℕ),
        (B.card : ℝ) ≤ C * (n : ℝ) ^ (2 / 3 : ℝ) →
        (∀ u ∈ B, 0 < f u ∧ (f u : ℝ) ≤ Real.exp (c * (n : ℝ) ^ (1 / 3 : ℝ))) →
        (∀ i : ℕ, 1 ≤ i → i ≤ n → ∃ u ∈ B, i ∣ f u) → False := by
  set ε : ℝ := (1 - C * c) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), eventually_log_lcm_ge hε]
    with n hn1 hlcm α B f hB hf hcov
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlcm_dvd : (Finset.Icc 1 n).lcm id ∣ ∏ u ∈ B, f u := by
    refine Finset.lcm_dvd fun i hi ↦ ?_
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
    obtain ⟨u, hu, hd⟩ := hcov i hi1 hin
    exact dvd_trans hd (Finset.dvd_prod_of_mem f hu)
  have hprod_pos : 0 < ∏ u ∈ B, f u := Finset.prod_pos fun u hu ↦ (hf u hu).1
  have hlog_prod_ge : Real.log (((Finset.Icc 1 n).lcm id : ℕ) : ℝ) ≤
      Real.log ((∏ u ∈ B, f u : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast lcm_Icc_one_pos)
      (Nat.cast_le.mpr (Nat.le_of_dvd hprod_pos hlcm_dvd))
  have hlog_prod_le : Real.log ((∏ u ∈ B, f u : ℕ) : ℝ) ≤ C * c * (n : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod (fun u hu ↦ by exact_mod_cast (hf u hu).1.ne')]
    have hsum : ∑ u ∈ B, Real.log (f u : ℝ) ≤ (B.card : ℝ) * (c * (n : ℝ) ^ (1 / 3 : ℝ)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun u hu ↦ ?_
      exact (Real.log_le_log (by exact_mod_cast (hf u hu).1) (hf u hu).2).trans_eq (Real.log_exp _)
    refine hsum.trans ?_
    have hmul := mul_le_mul_of_nonneg_right hB (show 0 ≤ c * (n : ℝ) ^ (1 / 3 : ℝ) by positivity)
    refine hmul.trans_eq ?_
    calc C * (n : ℝ) ^ (2 / 3 : ℝ) * (c * (n : ℝ) ^ (1 / 3 : ℝ))
        = C * c * ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) := by ring
      _ = C * c * (n : ℝ) ^ ((2 / 3 : ℝ) + 1 / 3) := by rw [← Real.rpow_add hn_pos]
      _ = C * c * (n : ℝ) := by norm_num
  have hcontra : (1 - ε) * (n : ℝ) ≤ C * c * (n : ℝ) := hlcm.trans (hlog_prod_ge.trans hlog_prod_le)
  have hlt : C * c * (n : ℝ) < (1 - ε) * (n : ℝ) :=
    mul_lt_mul_of_pos_right (by dsimp only [ε]; linarith) hn_pos
  linarith

/-- **Theorem B-1 (Base-2 Height Corollary, All Ranks):**
Whenever `C * c₂ * log 2 < 1`, eventually NO finite cover of size `|B| ≤ C * n ^ (2 / 3)` and
height `2 ^ (c₂ * n ^ (1 / 3))` can cover divisors of `1..n`. -/
theorem critical_height_base2_refutation {C c₂ : ℝ}
    (hC : 0 < C) (hc₂ : 0 < c₂) (hbound : C * (c₂ * Real.log 2) < 1) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ {α : Type*} (B : Finset α) (f : α → ℕ),
        (B.card : ℝ) ≤ C * (n : ℝ) ^ (2 / 3 : ℝ) →
        (∀ u ∈ B, 0 < f u ∧ (f u : ℝ) ≤ (2 : ℝ) ^ (c₂ * (n : ℝ) ^ (1 / 3 : ℝ))) →
        (∀ i : ℕ, 1 ≤ i → i ≤ n → ∃ u ∈ B, i ∣ f u) → False := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  filter_upwards [critical_height_phase_transition_refutation hC (mul_pos hc₂ hlog2) hbound]
    with n hcontra α B f hB hf hcov
  refine hcontra B f hB (fun u hu ↦ ⟨(hf u hu).1, ?_⟩) hcov
  refine (hf u hu).2.trans_eq ?_
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1; ring

/-- **Theorem B-1 (Canonical `H ≤ 2 ^ (n ^ (1 / 3))` Refutation, All Ranks):**
At `C = 1`, `c₂ = 1`, `H ≤ 2 ^ (n ^ (1 / 3))` is unconditionally refuted for all ranks. -/
theorem critical_height_two_rpow_third_refutation :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ {α : Type*} (B : Finset α) (f : α → ℕ),
        (B.card : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) →
        (∀ u ∈ B, 0 < f u ∧ (f u : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ (1 / 3 : ℝ))) →
        (∀ i : ℕ, 1 ≤ i → i ≤ n → ∃ u ∈ B, i ∣ f u) → False := by
  have hbd : (1 : ℝ) * (1 * Real.log 2) < 1 := by
    have hlog2_lt1 : Real.log 2 < 1 :=
      (Real.log_lt_iff_lt_exp (by norm_num)).mpr
        (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
    linarith
  filter_upwards [critical_height_base2_refutation one_pos one_pos hbd] with n h α B f hB hf hcov
  exact h B f (by simpa using hB) (fun u hu ↦ by simpa using hf u hu) hcov

/-! ### 3. Tightened Theorem B-2: Zero Smooth Absorption (All Ranks) -/

/-- **Tightened Theorem B-2 (Exact Finite-`n` Integer Divisibility, All Ranks):**
If `B` is nonempty (`1 ≤ |B|`), `g ∣ f u` for every `u ∈ B`, and `f(B)` covers multiples of all
`1 ≤ i ≤ n`, then `g ^ (|B| - 1) * lcm(1, ..., n) ∣ ∏ u ∈ B, f u`. -/
theorem zero_smooth_absorption_dvd {α : Type*} {B : Finset α} {f : α → ℕ} {g n : ℕ}
    (hB : 1 ≤ B.card) (hg : ∀ u ∈ B, g ∣ f u)
    (hcov : ∀ i : ℕ, 1 ≤ i → i ≤ n → ∃ u ∈ B, i ∣ f u) :
    g ^ (B.card - 1) * (Finset.Icc 1 n).lcm id ∣ ∏ u ∈ B, f u := by
  let h : α → ℕ := fun u ↦ f u / g
  have hmul : ∀ u ∈ B, g * h u = f u := fun u hu ↦ Nat.mul_div_cancel' (hg u hu)
  have hlcm : (Finset.Icc 1 n).lcm id ∣ g * ∏ u ∈ B, h u := by
    refine Finset.lcm_dvd fun i hi ↦ ?_
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
    obtain ⟨u, hu, hd⟩ := hcov i hi1 hin
    rw [← hmul u hu] at hd
    exact dvd_trans hd (Nat.mul_dvd_mul_left g (Finset.dvd_prod_of_mem h hu))
  have h1 := Nat.mul_dvd_mul_left (g ^ (B.card - 1)) hlcm
  refine dvd_trans h1 (dvd_of_eq ?_)
  calc g ^ (B.card - 1) * (g * ∏ u ∈ B, h u)
      = (g ^ (B.card - 1) * g) * ∏ u ∈ B, h u := by ring
    _ = g ^ B.card * ∏ u ∈ B, h u := by
        rw [← pow_succ, Nat.sub_add_cancel hB]
    _ = (∏ _u ∈ B, g) * ∏ u ∈ B, h u := by rw [Finset.prod_const]
    _ = ∏ u ∈ B, (g * h u) := by rw [Finset.prod_mul_distrib]
    _ = ∏ u ∈ B, f u := Finset.prod_congr rfl hmul

/-- **Tightened Theorem B-2 (Exact Finite-`n` Logarithmic Bound, All Ranks):**
Under the hypotheses of `zero_smooth_absorption_dvd` with `0 < f u ≤ H` and `1 ≤ g`,
`(|B| - 1) * log g ≤ |B| * log H - log (lcm(1, ..., n))`. -/
theorem zero_smooth_absorption_log_le {α : Type*} {B : Finset α} {f : α → ℕ} {g n : ℕ} {H : ℝ}
    (hB : 1 ≤ B.card) (hg1 : 1 ≤ g) (hH : 0 < H)
    (hf : ∀ u ∈ B, 0 < f u ∧ (f u : ℝ) ≤ H)
    (hg : ∀ u ∈ B, g ∣ f u)
    (hcov : ∀ i : ℕ, 1 ≤ i → i ≤ n → ∃ u ∈ B, i ∣ f u) :
    ((B.card - 1 : ℕ) : ℝ) * Real.log (g : ℝ) ≤
      (B.card : ℝ) * Real.log H - Real.log (((Finset.Icc 1 n).lcm id : ℕ) : ℝ) := by
  have hdvd := zero_smooth_absorption_dvd hB hg hcov
  have hprod_pos : 0 < ∏ u ∈ B, f u := Finset.prod_pos fun u hu ↦ (hf u hu).1
  have hle_nat : g ^ (B.card - 1) * (Finset.Icc 1 n).lcm id ≤ ∏ u ∈ B, f u :=
    Nat.le_of_dvd hprod_pos hdvd
  have hprod_le : ((∏ u ∈ B, f u : ℕ) : ℝ) ≤ H ^ B.card := by
    rw [Nat.cast_prod]
    have hprod_ind : ∀ s : Finset α, (∀ u ∈ s, 0 < f u ∧ (f u : ℝ) ≤ H) →
        ∏ u ∈ s, (f u : ℝ) ≤ H ^ s.card := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
        have ha_le := (hs a (Finset.mem_insert_self a s)).2
        have hs_le := ih fun u hu ↦ hs u (Finset.mem_insert_of_mem hu)
        have ha_nn : (0 : ℝ) ≤ (f a : ℝ) := Nat.cast_nonneg _
        have hs_nn : (0 : ℝ) ≤ ∏ u ∈ s, (f u : ℝ) := Finset.prod_nonneg fun u _ ↦ Nat.cast_nonneg _
        exact mul_le_mul ha_le hs_le hs_nn hH.le
    exact hprod_ind B hf
  have hLHS_pos : (0 : ℝ) < ((g ^ (B.card - 1) * (Finset.Icc 1 n).lcm id : ℕ) : ℝ) := by
    have : 0 < g ^ (B.card - 1) * (Finset.Icc 1 n).lcm id :=
      Nat.mul_pos (pow_pos (by omega) _) lcm_Icc_one_pos
    exact_mod_cast this
  have hlog := Real.log_le_log hLHS_pos ((Nat.cast_le.mpr hle_nat).trans hprod_le)
  rw [Nat.cast_mul, Nat.cast_pow,
    Real.log_mul (by positivity) (by exact_mod_cast lcm_Icc_one_pos.ne'),
    Real.log_pow, Real.log_pow] at hlog
  linarith

/-- **Tightened Theorem B-2 (Canonical `(1 / 3, 1 / 3)` Zero Smooth Absorption, All Ranks):**
At the canonical parameters `|B| ≤ n ^ (2 / 3)` and `H = exp (n ^ (1 / 3))`, every common divisor
`g` of `{f u : u ∈ B}` satisfies `log g = o(n ^ (1 / 3))`, ruling out smooth absorption
`g = lcm(1, ..., c₀ n ^ (1 / 3))` for every `c₀ > 0` across all ranks. -/
theorem zero_smooth_absorption_canonical_o {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ {α : Type*} (B : Finset α) (f : α → ℕ) (g : ℕ),
        1 ≤ g →
        (B.card : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) →
        (∀ u ∈ B, 0 < f u ∧ g ∣ f u ∧ (f u : ℝ) ≤ Real.exp ((n : ℝ) ^ (1 / 3 : ℝ))) →
        (∀ i : ℕ, 1 ≤ i → i ≤ n → ∃ u ∈ B, i ∣ f u) →
        Real.log (g : ℝ) ≤ ε * (n : ℝ) ^ (1 / 3 : ℝ) := by
  set δ : ℝ := min (ε / 2) (1 / 4)
  have hδ_pos : 0 < δ := by positivity
  have hδ_q : δ ≤ 1 / 4 := min_le_right _ _
  have hδ_e : δ ≤ ε / 2 := min_le_left _ _
  have hpow_big := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (4 : ℝ)
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), eventually_log_lcm_ge hδ_pos, hpow_big]
    with n hn1 hlcm h4 α B f g hg1 hB hf hcov
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogg_nn : 0 ≤ Real.log (g : ℝ) := Real.log_nonneg (by exact_mod_cast hg1)
  have hlcm_dvd : (Finset.Icc 1 n).lcm id ∣ ∏ u ∈ B, f u := by
    refine Finset.lcm_dvd fun i hi ↦ ?_
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
    obtain ⟨u, hu, hd⟩ := hcov i hi1 hin
    exact dvd_trans hd (Finset.dvd_prod_of_mem f hu)
  have hprod_pos : 0 < ∏ u ∈ B, f u := Finset.prod_pos fun u hu ↦ (hf u hu).1
  have hB_lo : (1 - δ) * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (B.card : ℝ) := by
    have hlog_le : Real.log (((Finset.Icc 1 n).lcm id : ℕ) : ℝ) ≤
        (B.card : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
      have h1 := Real.log_le_log (by exact_mod_cast lcm_Icc_one_pos)
        (Nat.cast_le.mpr (Nat.le_of_dvd hprod_pos hlcm_dvd))
      rw [Nat.cast_prod, Real.log_prod (fun u hu ↦ by exact_mod_cast (hf u hu).1.ne')] at h1
      refine h1.trans ?_
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun u hu ↦ ?_
      exact (Real.log_le_log (by exact_mod_cast (hf u hu).1) (hf u hu).2.2).trans_eq
        (Real.log_exp _)
    have h2 : (1 - δ) * (n : ℝ) ≤ (B.card : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := hlcm.trans hlog_le
    have hsplit : (n : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h2' : (1 - δ) * (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) ≤
        (B.card : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
      calc (1 - δ) * (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)
          = (1 - δ) * ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) := by ring
        _ = (1 - δ) * (n : ℝ) := by rw [← hsplit]
        _ ≤ (B.card : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := h2
    exact le_of_mul_le_mul_right h2' (Real.rpow_pos_of_pos hn_pos _)
  dsimp only [Function.comp_apply] at h4
  have hB_ge2 : 2 ≤ B.card := by
    have : (2 : ℝ) < (B.card : ℝ) := by nlinarith
    exact_mod_cast this.le
  have hB1_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) ≤ ((B.card - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ B.card), Nat.cast_one]; nlinarith
  have hlog_bd := zero_smooth_absorption_log_le (by omega : 1 ≤ B.card) hg1 (Real.exp_pos _)
    (fun u hu ↦ ⟨(hf u hu).1, (hf u hu).2.2⟩) (fun u hu ↦ (hf u hu).2.1) hcov
  rw [Real.log_exp] at hlog_bd
  have hBn : (B.card : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hn_pos.le (1 / 3 : ℝ))
    refine h1.trans_eq ?_
    rw [← Real.rpow_add hn_pos]; norm_num
  have hmul_le : (1 / 2 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log (g : ℝ) ≤ δ * (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hB1_ge hlogg_nn
    linarith
  have hsplit : (n : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hfin : (1 / 2 : ℝ) * Real.log (g : ℝ) ≤ δ * (n : ℝ) ^ (1 / 3 : ℝ) := by
    refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos hn_pos (2 / 3 : ℝ))
    calc (n : ℝ) ^ (2 / 3 : ℝ) * ((1 / 2 : ℝ) * Real.log (g : ℝ))
        = (1 / 2 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log (g : ℝ) := by ring
      _ ≤ δ * (n : ℝ) := hmul_le
      _ = δ * ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) := by rw [← hsplit]
      _ = (n : ℝ) ^ (2 / 3 : ℝ) * (δ * (n : ℝ) ^ (1 / 3 : ℝ)) := by ring
  nlinarith [Real.rpow_nonneg hn_pos.le (1 / 3 : ℝ)]

/-! ### 4. Theorem B-3: Exact Parabolic Height Barriers -/

/-- **One-Sided Parabolic Product Span Cardinality Bound (`I ⊆ ℤ≥0`):**
If `I : Finset ℤ` consists of nonnegative integers whose distinct-pair products `a * b` (`a ≠ b`)
have span at most `L₂ ≥ 0`, then `|I| ≤ √L₂ + 2`. -/
theorem parabolic_nonneg_product_span_card_le {I : Finset ℤ} {L₂ : ℝ} (_hL₂ : 0 ≤ L₂)
    (hnn : ∀ i ∈ I, 0 ≤ i)
    (hspan : ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ∀ d ∈ I, a ≠ b → c ≠ d →
      ((a * b - c * d : ℤ) : ℝ) ≤ L₂) :
    (I.card : ℝ) ≤ Real.sqrt L₂ + 2 := by
  by_cases hM : I.card < 3
  · have h2 : (I.card : ℝ) ≤ 2 := by exact_mod_cast (by omega : I.card ≤ 2)
    linarith [Real.sqrt_nonneg L₂]
  have hM3 : 3 ≤ I.card := by omega
  let e : Fin I.card ↪o ℤ := I.orderEmbOfFin rfl
  have hgap : ∀ i j : Fin I.card, i ≤ j → e i + ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) ≤ e j := by
    intro i j hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hij)
    induction d generalizing j with
    | zero =>
      have : i = j := Fin.ext (by omega)
      subst this; omega
    | succ d ih =>
      let prev : Fin I.card := ⟨(i : ℕ) + d, by omega⟩
      have h1 := ih (j := prev) (Fin.le_iff_val_le_val.mpr (by dsimp [prev]; omega)) rfl
      have hlt : e prev < e j := e.strictMono (Fin.lt_def.mpr (by dsimp [prev]; omega))
      have hpv : (prev : ℕ) = (i : ℕ) + d := rfl
      rw [hpv] at h1
      omega
  let f0 : Fin I.card := ⟨0, by omega⟩
  let f1 : Fin I.card := ⟨1, by omega⟩
  let f2 : Fin I.card := ⟨I.card - 2, by omega⟩
  let fL : Fin I.card := ⟨I.card - 1, by omega⟩
  have he0_nn : 0 ≤ e f0 := hnn _ (Finset.orderEmbOfFin_mem I rfl f0)
  have hL0 : e f0 + ((I.card : ℤ) - 1) ≤ e fL := by
    have h := hgap f0 fL (Fin.le_iff_val_le_val.mpr (by dsimp [f0, fL]; omega))
    have hf0 : (f0 : ℕ) = 0 := rfl
    have hfL : (fL : ℕ) = I.card - 1 := rfl
    rw [hf0, hfL] at h; omega
  have h20 : e f0 + ((I.card : ℤ) - 2) ≤ e f2 := by
    have h := hgap f0 f2 (Fin.le_iff_val_le_val.mpr (by dsimp [f0, f2]; omega))
    have hf0 : (f0 : ℕ) = 0 := rfl
    have hf2 : (f2 : ℕ) = I.card - 2 := rfl
    rw [hf0, hf2] at h; omega
  have h21 : e f1 ≤ e f2 := e.monotone (Fin.le_iff_val_le_val.mpr (by dsimp [f1, f2]; omega))
  have hprod_ge : ((I.card : ℤ) - 2) ^ 2 ≤ e fL * e f2 - e f0 * e f1 := by
    have hid : e fL * e f2 - e f0 * e f1 =
        (e fL - e f0) * e f2 + e f0 * (e f2 - e f1) := by ring
    rw [hid]
    have h1 : ((I.card : ℤ) - 2) ^ 2 ≤ (e fL - e f0) * e f2 := by nlinarith
    have h2 : 0 ≤ e f0 * (e f2 - e f1) := mul_nonneg he0_nn (by omega)
    linarith
  have hbd := hspan _ (Finset.orderEmbOfFin_mem I rfl fL) _ (Finset.orderEmbOfFin_mem I rfl f2)
    _ (Finset.orderEmbOfFin_mem I rfl f0) _ (Finset.orderEmbOfFin_mem I rfl f1)
    (fun h ↦ by have := congrArg Fin.val (e.injective h); dsimp [fL, f2] at this; omega)
    (fun h ↦ by have := congrArg Fin.val (e.injective h); dsimp [f0, f1] at this; omega)
  have hsq : ((I.card : ℝ) - 2) ^ 2 ≤ L₂ := by
    have hcast : ((I.card : ℝ) - 2) ^ 2 ≤ ((e fL * e f2 - e f0 * e f1 : ℤ) : ℝ) := by
      exact_mod_cast hprod_ge
    exact hcast.trans hbd
  have hrt : (I.card : ℝ) - 2 ≤ Real.sqrt L₂ := by
    rw [← Real.sqrt_sq (by exact_mod_cast (by omega : 0 ≤ (I.card : ℤ) - 2) :
      (0 : ℝ) ≤ (I.card : ℝ) - 2)]
    exact Real.sqrt_le_sqrt hsq
  linarith

/-- **Exact Pairwise-Sum Bound (`M ≥ 2`):**
If `2 ≤ |s|` and `u j + u k ≤ L₀` for every distinct pair `j ≠ k` in `s`, then
`∑ k ∈ s, u k ≤ (|s| / 2) * L₀`. -/
theorem pairwise_sum_le_half_mul {ι : Type*} {s : Finset ι} {u : ι → ℝ} {L₀ : ℝ}
    (hs : 2 ≤ s.card) (hpair : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → u j + u k ≤ L₀) :
    ∑ k ∈ s, u k ≤ ((s.card : ℝ) / 2) * L₀ := by
  classical
  have hsum_le : ∑ j ∈ s, ∑ k ∈ s.erase j, (u j + u k) ≤
      ∑ j ∈ s, ∑ _k ∈ s.erase j, L₀ :=
    Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun k hk ↦
      hpair j hj k (Finset.mem_of_mem_erase hk) (Finset.mem_erase.mp hk).1.symm
  have hRHS : ∑ j ∈ s, ∑ _k ∈ s.erase j, L₀ =
      (s.card : ℝ) * ((s.card - 1 : ℕ) : ℝ) * L₀ := by
    have hinner : ∀ j ∈ s, ∑ _k ∈ s.erase j, L₀ = ((s.card - 1 : ℕ) : ℝ) * L₀ := by
      intro j hj
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hj]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hLHS : ∑ j ∈ s, ∑ k ∈ s.erase j, (u j + u k) =
      2 * ((s.card - 1 : ℕ) : ℝ) * ∑ k ∈ s, u k := by
    have hinner : ∀ j ∈ s, ∑ k ∈ s.erase j, (u j + u k) =
        ((s.card - 1 : ℕ) : ℝ) * u j + ((∑ k ∈ s, u k) - u j) := by
      intro j hj
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hj,
        Finset.sum_erase_eq_sub hj]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hsub : ((s.card - 1 : ℕ) : ℝ) = (s.card : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ s.card), Nat.cast_one]
    rw [hsub]; ring
  rw [hLHS, hRHS] at hsum_le
  have hm1_pos : (0 : ℝ) < ((s.card - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s.card - 1)
  have h2 : 2 * ∑ k ∈ s, u k ≤ (s.card : ℝ) * L₀ := by
    refine le_of_mul_le_mul_right ?_ hm1_pos
    linarith
  linarith

private theorem parabolic_barrier_core {c₀ c K_coeff : ℝ}
    (hK : 0 < K_coeff)
    (hwit : ∀ N : ℕ, ∃ n ≥ N, ∃ (g : ℕ) (I : Finset ℤ) (u : ℤ → ℤ),
      1 ≤ g ∧ c₀ * (n : ℝ) ^ (1 / 3 : ℝ) ≤ Real.log (g : ℝ) ∧
      (I.card : ℝ) ≤ K_coeff * (n : ℝ) ^ (1 / 6 : ℝ) + 3 ∧
      (∀ i ∈ I, 0 < u i ∧ ((u i : ℤ) : ℝ) ≤ Real.exp (c * (n : ℝ) ^ (1 / 3 : ℝ))) ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
        (g : ℝ) * ((u i : ℤ) : ℝ) * ((u j : ℤ) : ℝ) ≤
          Real.exp (c * (n : ℝ) ^ (1 / 3 : ℝ))) ∧
      (∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) →
        ∃ i ∈ I, (p : ℤ) ∣ u i)) :
    c₀ + 2 / K_coeff ≤ c := by
  by_contra hlt
  push Not at hlt
  set gap : ℝ := (c₀ + 2 / K_coeff) - c
  have hgap : 0 < gap := by dsimp only [gap]; linarith
  set δ : ℝ := min (1 / 8) ((K_coeff * gap) / 8)
  have hδ : 0 < δ := by positivity
  have hδ_le8 : δ ≤ 1 / 8 := min_le_left _ _
  have hδ_gap : δ ≤ (K_coeff * gap) / 8 := min_le_right _ _
  have hlam0 : (0 : ℝ) < δ := hδ
  have hlam1 : δ < 1 := by linarith
  have hc_lt : 1 - 2 * δ < 1 - δ := by linarith
  have hcard_ev := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_card_scaledPrimeBand_ge hlam0 hlam1 hc_lt)
  have hlog_ev := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    tendsto_natCast_atTop_atTop).eventually
    (Real.tendsto_log_atTop.eventually_ge_atTop (max 2 ((-Real.log δ) / δ)))
  have hsixth_ev := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (max (3 / (δ * K_coeff)) (2 * (|c| + 1)))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop (4 : ℕ)).and (hcard_ev.and (hlog_ev.and hsixth_ev)))
  obtain ⟨n, hnN, g, I, u, hg1, hlogg, hIcard, hpos_hi, hpair_H, hcovP⟩ := hwit N
  obtain ⟨hn4, hcard, hlog_big, hsixth⟩ := hN n hnN
  dsimp only [Function.comp_apply] at hcard hlog_big hsixth
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set x : ℝ := (n : ℝ) ^ (1 / 2 : ℝ)
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hn_pos _
  have hlogx_pos : 0 < Real.log x :=
    lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hlog_big)
  set P := scaledPrimeBand δ x
  have hprod_dvd : (∏ p ∈ P, p) ∣ ∏ i ∈ I, (u i).natAbs := by
    refine prod_primes_dvd_of_forall_dvd (fun p hp ↦ mem_scaledPrimeBand_prime hp) fun p hp ↦ ?_
    obtain ⟨i, hi, hd⟩ := hcovP p (mem_scaledPrimeBand_prime hp)
      (mem_scaledPrimeBand_le hx_pos.le hp)
    exact dvd_trans (Int.ofNat_dvd_left.mp hd) (Finset.dvd_prod_of_mem _ hi)
  have hprodI_pos : 0 < ∏ i ∈ I, (u i).natAbs :=
    Finset.prod_pos fun i hi ↦ by have := (hpos_hi i hi).1; omega
  have hprodP_pos : 0 < ∏ p ∈ P, p := Finset.prod_pos fun p hp ↦ (mem_scaledPrimeBand_prime hp).pos
  have hsumP_le : ∑ p ∈ P, Real.log (p : ℝ) ≤ ∑ i ∈ I, Real.log ((u i : ℤ) : ℝ) := by
    have hle := Real.log_le_log (by exact_mod_cast hprodP_pos)
      (Nat.cast_le.mpr (Nat.le_of_dvd hprodI_pos hprod_dvd))
    rw [Nat.cast_prod, Nat.cast_prod,
      Real.log_prod (fun p hp ↦ by exact_mod_cast (mem_scaledPrimeBand_prime hp).pos.ne'),
      Real.log_prod (fun i hi ↦ by
        have := (hpos_hi i hi).1; exact_mod_cast (by omega : (u i).natAbs ≠ 0))] at hle
    refine hle.trans_eq (Finset.sum_congr rfl fun i hi ↦ ?_)
    have hui : 0 < u i := (hpos_hi i hi).1
    have hcast : (((u i).natAbs : ℕ) : ℤ) = u i := Int.natAbs_of_nonneg hui.le
    congr 1
    exact (Int.cast_natCast (u i).natAbs).symm.trans (congrArg (Int.cast (R := ℝ)) hcast)
  have hsumP_ge : (1 - 3 * δ) * x ≤ ∑ p ∈ P, Real.log (p : ℝ) := by
    have hlog_lam : (1 - δ) * Real.log x ≤ Real.log (δ * x) := by
      rw [Real.log_mul hδ.ne' hx_pos.ne']
      have h1 : (-Real.log δ) / δ ≤ Real.log x := le_trans (le_max_right _ _) hlog_big
      linarith [(div_le_iff₀ hδ).mp h1]
    have h1 : (P.card : ℝ) * ((1 - δ) * Real.log x) ≤ ∑ p ∈ P, Real.log (p : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun p hp ↦ hlog_lam.trans
        (Real.log_le_log (by positivity) (mem_scaledPrimeBand_gt hp).le)
    have h2 : (1 - 2 * δ) * (1 - δ) * x ≤ (P.card : ℝ) * ((1 - δ) * Real.log x) := by
      have hm := mul_le_mul_of_nonneg_right hcard (show 0 ≤ (1 - δ) * Real.log x by
        have : 0 ≤ 1 - δ := by linarith
        positivity)
      refine le_trans ?_ hm
      rw [show (1 - 2 * δ) * x / Real.log x * ((1 - δ) * Real.log x) =
        (1 - 2 * δ) * (1 - δ) * x by field_simp [hlogx_pos.ne']]
    have h3 : (1 - 3 * δ) * x ≤ (1 - 2 * δ) * (1 - δ) * x :=
      mul_le_mul_of_nonneg_right (by nlinarith) hx_pos.le
    linarith
  have hI_ge2 : 2 ≤ I.card := by
    by_contra hlt2
    have hle1 : I.card ≤ 1 := by omega
    have hsum_le1 : ∑ i ∈ I, Real.log ((u i : ℤ) : ℝ) ≤
        max c 0 * (n : ℝ) ^ (1 / 3 : ℝ) := by
      calc ∑ i ∈ I, Real.log ((u i : ℤ) : ℝ)
          ≤ ∑ _i ∈ I, max c 0 * (n : ℝ) ^ (1 / 3 : ℝ) := Finset.sum_le_sum fun i hi ↦ by
            have h1 := (Real.log_le_log (by exact_mod_cast (hpos_hi i hi).1)
              (hpos_hi i hi).2).trans_eq (Real.log_exp _)
            exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left c 0) (by positivity))
        _ = (I.card : ℝ) * (max c 0 * (n : ℝ) ^ (1 / 3 : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * (max c 0 * (n : ℝ) ^ (1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hle1) (by positivity)
        _ = max c 0 * (n : ℝ) ^ (1 / 3 : ℝ) := one_mul _
    have h16_gt : 2 * (|c| + 1) ≤ (n : ℝ) ^ (1 / 6 : ℝ) := le_trans (le_max_right _ _) hsixth
    have hmax_le : max c 0 < (1 - 3 * δ) * (n : ℝ) ^ (1 / 6 : ℝ) := by
      have : max c 0 ≤ |c| := max_le (le_abs_self c) (abs_nonneg c)
      nlinarith [abs_nonneg c]
    have hx_split : x = (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
      dsimp only [x]; rw [← Real.rpow_add hn_pos]; norm_num
    have hmul_lt : max c 0 * (n : ℝ) ^ (1 / 3 : ℝ) < (1 - 3 * δ) * x := by
      rw [hx_split, ← mul_assoc]
      exact mul_lt_mul_of_pos_right hmax_le (Real.rpow_pos_of_pos hn_pos _)
    linarith
  have hpair_log : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Real.log ((u i : ℤ) : ℝ) + Real.log ((u j : ℤ) : ℝ) ≤
        (c - c₀) * (n : ℝ) ^ (1 / 3 : ℝ) := by
    intro i hi j hj hij
    have hui : (0 : ℝ) < ((u i : ℤ) : ℝ) := by exact_mod_cast (hpos_hi i hi).1
    have huj : (0 : ℝ) < ((u j : ℤ) : ℝ) := by exact_mod_cast (hpos_hi j hj).1
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
    have hlog := (Real.log_le_log (by positivity) (hpair_H i hi j hj hij)).trans_eq (Real.log_exp _)
    rw [Real.log_mul (by positivity) huj.ne', Real.log_mul hg_pos.ne' hui.ne'] at hlog
    linarith
  have hsumI_le : ∑ i ∈ I, Real.log ((u i : ℤ) : ℝ) ≤
      ((I.card : ℝ) / 2) * ((c - c₀) * (n : ℝ) ^ (1 / 3 : ℝ)) :=
    pairwise_sum_le_half_mul hI_ge2 hpair_log
  have hcm_pos : 0 < c - c₀ := by
    have hsum_pos : 0 < ∑ i ∈ I, Real.log ((u i : ℤ) : ℝ) := by
      have : 0 < (1 - 3 * δ) * x := mul_pos (by linarith) hx_pos
      linarith
    have hhalf_pos : (0 : ℝ) < (I.card : ℝ) / 2 := by
      have : (0 : ℝ) < (I.card : ℝ) := by exact_mod_cast (by omega : 0 < I.card)
      positivity
    have hprod_pos' : 0 < (c - c₀) * (n : ℝ) ^ (1 / 3 : ℝ) := by
      by_contra hle; push Not at hle
      have : ((I.card : ℝ) / 2) * ((c - c₀) * (n : ℝ) ^ (1 / 3 : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hhalf_pos.le hle
      linarith
    exact pos_of_mul_pos_left hprod_pos' (Real.rpow_nonneg hn_pos.le _)
  have hI_le2 : (I.card : ℝ) ≤ (1 + δ) * K_coeff * (n : ℝ) ^ (1 / 6 : ℝ) := by
    have h1 : 3 / (δ * K_coeff) ≤ (n : ℝ) ^ (1 / 6 : ℝ) := le_trans (le_max_left _ _) hsixth
    have h2 : 3 ≤ δ * K_coeff * (n : ℝ) ^ (1 / 6 : ℝ) := by
      have := (div_le_iff₀ (mul_pos hδ hK)).mp h1; linarith
    linarith
  have htot : (1 - 3 * δ) * x ≤
      ((1 + δ) * K_coeff / 2) * (c - c₀) * x := by
    have h1 := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hI_le2 (by norm_num : (0 : ℝ) ≤ 2))
      (mul_nonneg hcm_pos.le (Real.rpow_nonneg hn_pos.le (1 / 3 : ℝ)))
    have hx_split : x = (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
      dsimp only [x]; rw [← Real.rpow_add hn_pos]; norm_num
    have h2 : ((1 + δ) * K_coeff * (n : ℝ) ^ (1 / 6 : ℝ)) / 2 * ((c - c₀) * (n : ℝ) ^ (1 / 3 : ℝ)) =
        ((1 + δ) * K_coeff / 2) * (c - c₀) * x := by rw [hx_split]; ring
    rw [h2] at h1
    linarith
  have hcoeff : 1 - 3 * δ ≤ ((1 + δ) * K_coeff / 2) * (c - c₀) :=
    le_of_mul_le_mul_right htot hx_pos
  have hcm_eq : c - c₀ = 2 / K_coeff - gap := by dsimp only [gap]; ring
  rw [hcm_eq] at hcoeff
  have hmulK : ((1 + δ) * K_coeff / 2) * (2 / K_coeff - gap) =
      (1 + δ) - (1 + δ) * K_coeff * gap / 2 := by field_simp [hK.ne']
  rw [hmulK] at hcoeff
  nlinarith

/-- **Theorem B-3 (Generalized Two-Sided Parabolic Height Barrier, Arbitrary `u : ℤ → ℤ`):**
Any two-sided factor family `f(i, j) = g * u(i) * u(j)` indexed by `I ⊆ ℤ` with product span
at most `C₂ * n^(1/3)`, `log g ≥ c₀ n^(1/3)`, and pairwise height `≤ exp(c n^(1/3))` covering
primes `p ≤ n^(1/2)` forces `c ≥ c₀ + √(2 / C₂)`. -/
theorem parabolic_height_barrier_twoSided_general {C₂ c₀ c : ℝ} (hC₂ : 0 < C₂)
    (hwit : ∀ N : ℕ, ∃ n ≥ N, ∃ (g : ℕ) (I : Finset ℤ) (u : ℤ → ℤ),
      1 ≤ g ∧ c₀ * (n : ℝ) ^ (1 / 3 : ℝ) ≤ Real.log (g : ℝ) ∧
      (∀ a ∈ I, ∀ b ∈ I, ∀ x ∈ I, ∀ y ∈ I, a ≠ b → x ≠ y →
        ((a * b - x * y : ℤ) : ℝ) ≤ C₂ * (n : ℝ) ^ (1 / 3 : ℝ)) ∧
      (∀ i ∈ I, 0 < u i ∧ ((u i : ℤ) : ℝ) ≤ Real.exp (c * (n : ℝ) ^ (1 / 3 : ℝ))) ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
        (g : ℝ) * ((u i : ℤ) : ℝ) * ((u j : ℤ) : ℝ) ≤
          Real.exp (c * (n : ℝ) ^ (1 / 3 : ℝ))) ∧
      (∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) →
        ∃ i ∈ I, (p : ℤ) ∣ u i)) :
    c₀ + Real.sqrt (2 / C₂) ≤ c := by
  have hK_pos : 0 < Real.sqrt (2 * C₂) := Real.sqrt_pos.mpr (by positivity)
  have hcore := parabolic_barrier_core (c₀ := c₀) (c := c)
    (K_coeff := Real.sqrt (2 * C₂)) hK_pos fun N ↦ by
      obtain ⟨n, hn, g, I, u, hg1, hlogg, hspan, hpos_hi, hpair_H, hcovP⟩ := hwit N
      refine ⟨n, hn, g, I, u, hg1, hlogg, ?_, hpos_hi, hpair_H, hcovP⟩
      have hcard := one_separated_finset_card_le (by positivity) hspan
      refine hcard.trans_eq ?_
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hrt : Real.sqrt (2 * (C₂ * (n : ℝ) ^ (1 / 3 : ℝ))) =
          Real.sqrt (2 * C₂) * (n : ℝ) ^ (1 / 6 : ℝ) := by
        rw [← mul_assoc, Real.sqrt_mul (by positivity),
          Real.sqrt_eq_rpow ((n : ℝ) ^ (1 / 3 : ℝ)), ← Real.rpow_mul hn_nn]; norm_num
      rw [hrt]
  have heq : 2 / Real.sqrt (2 * C₂) = Real.sqrt (2 / C₂) := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt (by norm_num)).symm
    have hrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hrtC : Real.sqrt C₂ ≠ 0 := (Real.sqrt_pos.mpr hC₂).ne'
    calc 2 / (Real.sqrt 2 * Real.sqrt C₂)
        = (Real.sqrt 2 * Real.sqrt 2) / (Real.sqrt 2 * Real.sqrt C₂) := by rw [← h2]
      _ = Real.sqrt 2 / Real.sqrt C₂ := by field_simp [hrt2, hrtC]
  rwa [heq] at hcore

/-- **Theorem B-3 (Two-Sided Parabolic Height Barrier, Arbitrary `I ⊆ ℤ`):**
Any two-sided parabolic family `f(i, j) = g * (t + i s)(t + j s)` (`|B| ~ C₂ n^(1/3)` product
span, `log g ≥ c₀ n^(1/3)`, height `exp(c n^(1/3))`) covering primes `p ≤ n^(1/2)` forces
`c ≥ c₀ + √(2 / C₂)`. -/
theorem parabolic_height_barrier_twoSided {C₂ c₀ c : ℝ} (hC₂ : 0 < C₂)
    (hwit : ∀ N : ℕ, ∃ n ≥ N, ∃ (g : ℕ) (I : Finset ℤ) (t s : ℤ),
      1 ≤ g ∧ c₀ * (n : ℝ) ^ (1 / 3 : ℝ) ≤ Real.log (g : ℝ) ∧
      (∀ a ∈ I, ∀ b ∈ I, ∀ u ∈ I, ∀ v ∈ I, a ≠ b → u ≠ v →
        ((a * b - u * v : ℤ) : ℝ) ≤ C₂ * (n : ℝ) ^ (1 / 3 : ℝ)) ∧
      (∀ i ∈ I, 0 < t + i * s ∧ ((t + i * s : ℤ) : ℝ) ≤ Real.exp (c * (n : ℝ) ^ (1 / 3 : ℝ))) ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
        (g : ℝ) * ((t + i * s : ℤ) : ℝ) * ((t + j * s : ℤ) : ℝ) ≤
          Real.exp (c * (n : ℝ) ^ (1 / 3 : ℝ))) ∧
      (∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) →
        ∃ i ∈ I, (p : ℤ) ∣ t + i * s)) :
    c₀ + Real.sqrt (2 / C₂) ≤ c :=
  parabolic_height_barrier_twoSided_general hC₂ fun N ↦ by
    obtain ⟨n, hn, g, I, t, s, h⟩ := hwit N
    exact ⟨n, hn, g, I, fun i ↦ t + i * s, h⟩

/-- **Theorem B-3 (Generalized One-Sided Parabolic Height Barrier, `I ⊆ ℤ≥0`, Arbitrary `u`):**
Any nonnegative one-sided factor family `f(i, j) = g * u(i) * u(j)` (`I ⊆ ℤ≥0`) covering primes
`p ≤ n^(1/2)` forces `c ≥ c₀ + 2 / √C₂`. -/
theorem parabolic_height_barrier_oneSided_general {C₂ c₀ c : ℝ} (hC₂ : 0 < C₂)
    (hwit : ∀ N : ℕ, ∃ n ≥ N, ∃ (g : ℕ) (I : Finset ℤ) (u : ℤ → ℤ),
      1 ≤ g ∧ c₀ * (n : ℝ) ^ (1 / 3 : ℝ) ≤ Real.log (g : ℝ) ∧
      (∀ i ∈ I, 0 ≤ i) ∧
      (∀ a ∈ I, ∀ b ∈ I, ∀ x ∈ I, ∀ y ∈ I, a ≠ b → x ≠ y →
        ((a * b - x * y : ℤ) : ℝ) ≤ C₂ * (n : ℝ) ^ (1 / 3 : ℝ)) ∧
      (∀ i ∈ I, 0 < u i ∧ ((u i : ℤ) : ℝ) ≤ Real.exp (c * (n : ℝ) ^ (1 / 3 : ℝ))) ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
        (g : ℝ) * ((u i : ℤ) : ℝ) * ((u j : ℤ) : ℝ) ≤
          Real.exp (c * (n : ℝ) ^ (1 / 3 : ℝ))) ∧
      (∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) →
        ∃ i ∈ I, (p : ℤ) ∣ u i)) :
    c₀ + 2 / Real.sqrt C₂ ≤ c := by
  have hK_pos : 0 < Real.sqrt C₂ := Real.sqrt_pos.mpr hC₂
  exact parabolic_barrier_core (c₀ := c₀) (c := c) (K_coeff := Real.sqrt C₂) hK_pos
    fun N ↦ by
      obtain ⟨n, hn, g, I, u, hg1, hlogg, hnn, hspan, hpos_hi, hpair_H, hcovP⟩ := hwit N
      refine ⟨n, hn, g, I, u, hg1, hlogg, ?_, hpos_hi, hpair_H, hcovP⟩
      have hcard := parabolic_nonneg_product_span_card_le (by positivity) hnn hspan
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hrt : Real.sqrt (C₂ * (n : ℝ) ^ (1 / 3 : ℝ)) =
          Real.sqrt C₂ * (n : ℝ) ^ (1 / 6 : ℝ) := by
        rw [Real.sqrt_mul hC₂.le, Real.sqrt_eq_rpow ((n : ℝ) ^ (1 / 3 : ℝ)),
          ← Real.rpow_mul hn_nn]; norm_num
      rw [hrt] at hcard; linarith

/-- **Theorem B-3 (One-Sided Parabolic Height Barrier, `I ⊆ ℤ≥0`):**
Any nonnegative one-sided parabolic family (`I ⊆ ℤ≥0`) covering primes `p ≤ n^(1/2)` forces
`c ≥ c₀ + 2 / √C₂`. -/
theorem parabolic_height_barrier_oneSided {C₂ c₀ c : ℝ} (hC₂ : 0 < C₂)
    (hwit : ∀ N : ℕ, ∃ n ≥ N, ∃ (g : ℕ) (I : Finset ℤ) (t s : ℤ),
      1 ≤ g ∧ c₀ * (n : ℝ) ^ (1 / 3 : ℝ) ≤ Real.log (g : ℝ) ∧
      (∀ i ∈ I, 0 ≤ i) ∧
      (∀ a ∈ I, ∀ b ∈ I, ∀ u ∈ I, ∀ v ∈ I, a ≠ b → u ≠ v →
        ((a * b - u * v : ℤ) : ℝ) ≤ C₂ * (n : ℝ) ^ (1 / 3 : ℝ)) ∧
      (∀ i ∈ I, 0 < t + i * s ∧ ((t + i * s : ℤ) : ℝ) ≤ Real.exp (c * (n : ℝ) ^ (1 / 3 : ℝ))) ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
        (g : ℝ) * ((t + i * s : ℤ) : ℝ) * ((t + j * s : ℤ) : ℝ) ≤
          Real.exp (c * (n : ℝ) ^ (1 / 3 : ℝ))) ∧
      (∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) →
        ∃ i ∈ I, (p : ℤ) ∣ t + i * s)) :
    c₀ + 2 / Real.sqrt C₂ ≤ c :=
  parabolic_height_barrier_oneSided_general hC₂ fun N ↦ by
    obtain ⟨n, hn, g, I, t, s, h⟩ := hwit N
    exact ⟨n, hn, g, I, fun i ↦ t + i * s, h⟩

end Papers.rank2_umans_wang_refutation

end
