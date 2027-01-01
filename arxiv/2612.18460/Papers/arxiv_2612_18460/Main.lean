/-
Copyright (c) 2026 WEIWENLAN. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WEIWENLAN
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodong Zhuang, "On the Upper Bounds of
   Lehmer Number's Prime Factors", arXiv:2612.18460 (v1), https://arxiv.org/abs/2612.18460.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2612_18460.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2612_18460.Basic
import Papers.arxiv_2612_18460.Analytic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Upper bounds for the smallest prime factors of a Lehmer number

Sections 2–4 of arXiv:2612.18460v1 (X. Zhuang, *On the Upper Bounds of Lehmer Number's Prime
Factors*). Let `n = p₁ p₂ ⋯ p_k` be a Lehmer number (`p₁ < ⋯ < p_k` prime), `u = (n - 1) / φ(n)`
and `r = ∏ pᵢ / ∏ (pᵢ - 1)`.

The arguments of Sections 2–4 only use the following consequences of Section 2, collected in
`RatioBound k p u`: `k ≥ 2`, `p₁ ≥ 3`, `pᵢ₊₁ ≥ pᵢ + 2`, `u ≥ 2` and `u < r`
(Equation (2)). We prove every estimate under `RatioBound` and then specialise it to Lehmer
numbers (`IsLehmerNumber.ratioBound`).

* Section 2: Equations (3), (4), (5), (7) and the Lemma (6) (`log_two_div_lt_two_rpow_sub_one`).
* Section 3: Equations (8), (9), (10) and the Remark comparing (10) with (7).
* Section 4: Equations (11)–(14) for `p₂` and `p₃`.

Indices are `0`-based: the paper's `p₁, p₂, p₃` are `p 0, p 1, p 2`.
-/

public section

namespace Papers.arxiv_2612_18460

open Finset

/-- The hypotheses used in Sections 2–4 for `k`, the primes `p₁ < ⋯ < p_k` (as `p 0, …`) and
`u`. Every Lehmer number satisfies them with `u = (n - 1) / φ(n)`
(`IsLehmerNumber.ratioBound`). -/
structure RatioBound (k : ℕ) (p : ℕ → ℕ) (u : ℝ) : Prop where
  /-- There are at least two prime factors (the paper cites `k ≥ 7`). -/
  two_le_k : 2 ≤ k
  /-- `p₁ ≥ 3`. -/
  three_le : 3 ≤ p 0
  /-- `pᵢ₊₁ ≥ pᵢ + 2` (the prime factors are odd and increasing). -/
  add_two_le : ∀ i, i + 1 < k → p i + 2 ≤ p (i + 1)
  /-- `u ≥ 2` (Section 2). -/
  two_le_u : 2 ≤ u
  /-- Equation (2): `u < r`. -/
  lt_ratio : u < ratio k p

/-- From `u < c r'` with `0 < c ≤ C` and `r' > 0` deduce `u / C < r'` (Section 4). -/
theorem div_lt_of_lt_mul {u c C r : ℝ} (hC : 0 < C) (hc : c ≤ C) (hr : 0 < r)
    (h : u < c * r) : u / C < r := by
  rw [div_lt_iff₀ hC]
  nlinarith [mul_le_mul_of_nonneg_right hc hr.le]

/-- Remark after Equation (10): the bound (10) is stronger than (7). The paper states this for
`k ≥ 7`; it already holds for `k ≥ 3`. -/
theorem two_mul_div_three_add_three_lt {k : ℕ} (hk : 3 ≤ k) :
    2 * (k : ℝ) / 3 + 3 < 1 + k / Real.log 2 := by
  have hl := Real.log_two_lt_d9
  have hl0 := Real.log_pos one_lt_two
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h : 2 * (k : ℝ) / 3 + 2 < k / Real.log 2 := by
    rw [lt_div_iff₀ hl0]
    nlinarith
  linarith

namespace RatioBound

variable {k : ℕ} {p : ℕ → ℕ} {u : ℝ}

/-- Section 3: `pᵢ ≥ p₁ + 2(i - 1)`, i.e. `p i ≥ p 0 + 2i` with `0`-based indices. -/
theorem add_two_mul_le (h : RatioBound k p u) {i : ℕ} (hi : i < k) : p 0 + 2 * i ≤ p i :=
  Papers.arxiv_2612_18460.add_two_mul_le h.add_two_le i hi

theorem p0_le (h : RatioBound k p u) {i : ℕ} (hi : i < k) : p 0 ≤ p i := by
  have := h.add_two_mul_le hi
  omega

theorem one_lt_cast (h : RatioBound k p u) : ∀ i ∈ range k, (1 : ℝ) < p i := by
  intro i hi
  have h1 := h.p0_le (mem_range.mp hi)
  have h2 := h.three_le
  have h3 : 1 < p i := by omega
  exact_mod_cast h3

theorem zero_mem (h : RatioBound k p u) : 0 ∈ range k :=
  mem_range.mpr (by have := h.two_le_k; omega)

theorem u_pos (h : RatioBound k p u) : 0 < u := by
  have := h.two_le_u
  linarith

theorem k_pos (h : RatioBound k p u) : (0 : ℝ) < k :=
  Nat.cast_pos.mpr (by have := h.two_le_k; omega)

/-- Equation (3): `r = ∏ (1 + 1 / (pᵢ - 1)) < (1 + 1 / (p₁ - 1))^k`. -/
theorem ratio_lt_pow (h : RatioBound k p u) :
    ratio k p < (1 + 1 / ((p 0 : ℝ) - 1)) ^ k := by
  have hq := h.one_lt_cast
  have hp0 := sub_pos.mpr (hq 0 h.zero_mem)
  have hk1 : 1 ∈ range k := mem_range.mpr (by have := h.two_le_k; omega)
  rw [ratio_eq_prod hq]
  calc ∏ i ∈ range k, (1 + 1 / ((p i : ℝ) - 1))
      < ∏ _i ∈ range k, (1 + 1 / ((p 0 : ℝ) - 1)) := by
        refine prod_lt_prod₀ (fun i hi => one_add_one_div_pos (hq i hi)) (fun i hi => ?_)
          ⟨1, hk1, ?_⟩
        · have hle : (p 0 : ℝ) ≤ p i := by exact_mod_cast h.p0_le (mem_range.mp hi)
          have := one_div_le_one_div_of_le hp0 (sub_le_sub_right hle 1)
          linarith
        · have h01 : p 0 + 2 ≤ p 1 := h.add_two_le 0 (mem_range.mp hk1)
          have hlt : (p 0 : ℝ) < p 1 := by exact_mod_cast (by omega : p 0 < p 1)
          have := one_div_lt_one_div_of_lt hp0 (sub_lt_sub_right hlt 1)
          linarith
    _ = (1 + 1 / ((p 0 : ℝ) - 1)) ^ k := by rw [prod_const, card_range]

/-- Section 2, combining (2) and (3): `(1 + 1 / (p₁ - 1))^k > u`. -/
theorem lt_pow (h : RatioBound k p u) : u < (1 + 1 / ((p 0 : ℝ) - 1)) ^ k :=
  h.lt_ratio.trans h.ratio_lt_pow

/-- Section 2: `u^{1/k} < 1 + 1 / (p₁ - 1)`, from `u < (1 + 1 / (p₁ - 1))^k`. -/
theorem rpow_lt (h : RatioBound k p u) : u ^ ((1 : ℝ) / k) < 1 + 1 / ((p 0 : ℝ) - 1) := by
  have hc := one_add_one_div_pos (h.one_lt_cast 0 h.zero_mem)
  have h1 := h.lt_pow
  have h2 := Real.rpow_lt_rpow h.u_pos.le h1 (inv_pos.mpr h.k_pos)
  rw [Real.pow_rpow_inv_natCast hc.le (by have := h.two_le_k; omega), ← one_div] at h2
  exact h2

/-- Equation (4): `p₁ < 1 + 1 / (u^{1/k} - 1)`. -/
theorem lt_one_add_one_div_rpow (h : RatioBound k p u) :
    (p 0 : ℝ) < 1 + 1 / (u ^ ((1 : ℝ) / k) - 1) := by
  have h2 : 0 < u ^ ((1 : ℝ) / k) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow (by linarith [h.two_le_u]) (one_div_pos.mpr h.k_pos))
  have h3 : (0 : ℝ) < p 0 - 1 := sub_pos.mpr (h.one_lt_cast 0 h.zero_mem)
  have h4 : (p 0 : ℝ) - 1 < 1 / (u ^ ((1 : ℝ) / k) - 1) :=
    (lt_one_div h3 h2).mpr (by linarith [h.rpow_lt])
  linarith

/-- Equation (5): `p₁ < 1 + 1 / (2^{1/k} - 1)`, using `u ≥ 2`. -/
theorem lt_one_add_one_div_two_rpow (h : RatioBound k p u) :
    (p 0 : ℝ) < 1 + 1 / ((2 : ℝ) ^ ((1 : ℝ) / k) - 1) := by
  have hk := one_div_pos.mpr h.k_pos
  have h1 : 0 < (2 : ℝ) ^ ((1 : ℝ) / k) - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hk)
  have h2 : (2 : ℝ) ^ ((1 : ℝ) / k) ≤ u ^ ((1 : ℝ) / k) :=
    Real.rpow_le_rpow zero_le_two h.two_le_u hk.le
  have h3 := one_div_le_one_div_of_le h1 (sub_le_sub_right h2 1)
  linarith [h.lt_one_add_one_div_rpow]

/-- Equation (7): `p₁ < 1 + k / log 2`, from (5) and the Lemma (6). -/
theorem lt_one_add_div_log_two (h : RatioBound k p u) :
    (p 0 : ℝ) < 1 + k / Real.log 2 := by
  have h0 : 0 < Real.log 2 / k := div_pos (Real.log_pos one_lt_two) h.k_pos
  have h1 := one_div_lt_one_div_of_lt h0
    (log_two_div_lt_two_rpow_sub_one (Nat.cast_pos.mp h.k_pos))
  rw [one_div_div] at h1
  linarith [h.lt_one_add_one_div_two_rpow]

/-- Equation (8): `∑_{i=1}^{k} 1 / (p₁ + 2i - 3) > ln u` (with `j = i - 1`). -/
theorem log_lt_sum (h : RatioBound k p u) :
    Real.log u < ∑ j ∈ range k, 1 / ((p 0 : ℝ) + 2 * j - 1) := by
  have h1 := Real.log_lt_log h.u_pos h.lt_ratio
  have h2 := log_ratio_le_sum (q := p) rfl (by have := h.three_le; omega) h.add_two_le
  linarith

/-- Equation (9): `p₁ < 2k / (u² - 1) + 3`. -/
theorem lt_two_mul_div_sq_sub_one_add_three (h : RatioBound k p u) :
    (p 0 : ℝ) < 2 * k / (u ^ 2 - 1) + 3 := by
  have hu := h.two_le_u
  have hu1 : 1 < u ^ 2 := by nlinarith
  rcases Nat.lt_or_ge 3 (p 0) with h3 | h3
  · exact lt_of_lt_ratio rfl (Nat.cast_pos.mp h.k_pos) h3 h.add_two_le h.u_pos hu1 h.lt_ratio
  · have hp : (p 0 : ℝ) = 3 := by exact_mod_cast (by have := h.three_le; omega : p 0 = 3)
    have hpos : 0 < 2 * (k : ℝ) / (u ^ 2 - 1) := div_pos (by linarith [h.k_pos]) (by linarith)
    linarith

/-- Equation (10): `p₁ < 2k / 3 + 3`, from (9) and `u ≥ 2`. -/
theorem lt_two_mul_div_three_add_three (h : RatioBound k p u) :
    (p 0 : ℝ) < 2 * k / 3 + 3 := by
  have hu := h.two_le_u
  have h1 := div_le_div_of_nonneg_left (by linarith [h.k_pos] : (0 : ℝ) ≤ 2 * k)
    (by norm_num : (0 : ℝ) < 3) (by nlinarith : (3 : ℝ) ≤ u ^ 2 - 1)
  linarith [h.lt_two_mul_div_sq_sub_one_add_three]

/-- Section 4: `1 + 1 / (p₁ - 1) ≤ 3 / 2`, since `p₁ ≥ 3`. -/
theorem first_factor_le (h : RatioBound k p u) : 1 + 1 / ((p 0 : ℝ) - 1) ≤ 3 / 2 := by
  have h3 : (3 : ℝ) ≤ p 0 := by exact_mod_cast h.three_le
  have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ p 0 - 1)
  linarith

/-- Section 4: `1 + 1 / (p₂ - 1) ≤ 5 / 4`, since `p₂ ≥ 5`. -/
theorem second_factor_le (h : RatioBound k p u) : 1 + 1 / ((p 1 : ℝ) - 1) ≤ 5 / 4 := by
  have h01 : p 0 + 2 ≤ p 1 := h.add_two_le 0 (by have := h.two_le_k; omega)
  have h3 := h.three_le
  have h5 : (5 : ℝ) ≤ p 1 := by exact_mod_cast (by omega : 5 ≤ p 1)
  have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) (by linarith : (4 : ℝ) ≤ p 1 - 1)
  linarith

/-- Equation (11): `p₂ < (2k - 2) / ((4/9) u² - 1) + 3`. -/
theorem p1_lt (h : RatioBound k p u) :
    (p 1 : ℝ) < (2 * k - 2) / (4 / 9 * u ^ 2 - 1) + 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = 1 + m := ⟨k - 1, by have := h.two_le_k; omega⟩
  have hq := h.one_lt_cast
  have hsplit := ratio_add 1 m p hq
  rw [prod_range_one] at hsplit
  have hq' : ∀ i ∈ range m, (1 : ℝ) < p (1 + i) := fun i hi =>
    hq (1 + i) (mem_range.mpr (by have := mem_range.mp hi; omega))
  have hlt := h.lt_ratio
  rw [hsplit] at hlt
  have hv := div_lt_of_lt_mul (by norm_num) h.first_factor_le (ratio_pos hq') hlt
  have hu := h.two_le_u
  have e1 : (u / (3 / 2)) ^ 2 - 1 = 4 / 9 * u ^ 2 - 1 := by ring
  have hv1 : 1 < (u / (3 / 2)) ^ 2 := by nlinarith
  have h01 : p 0 + 2 ≤ p 1 := h.add_two_le 0 (by have := h.two_le_k; omega)
  have h3 := h.three_le
  have key := lt_of_lt_ratio (q := fun i => p (1 + i)) (a := p 1) rfl
    (by have := h.two_le_k; omega) (by omega)
    (fun i hi => by
      have := h.add_two_le (1 + i) (by omega)
      rwa [Nat.add_assoc 1 i 1] at this)
    (div_pos h.u_pos (by norm_num)) hv1 hv
  have e2 : 2 * ((1 + m : ℕ) : ℝ) - 2 = 2 * m := by push_cast; ring
  rw [e1] at key
  rw [e2]
  exact key

/-- Equation (12): `p₂ < 18k / 7 + 3 / 7`, from (11) and `u ≥ 2`. -/
theorem p1_lt_linear (h : RatioBound k p u) : (p 1 : ℝ) < 18 * k / 7 + 3 / 7 := by
  have hu := h.two_le_u
  have hk : (2 : ℝ) ≤ k := by exact_mod_cast h.two_le_k
  have h1 := div_le_div_of_nonneg_left (by linarith : (0 : ℝ) ≤ 2 * k - 2)
    (by norm_num : (0 : ℝ) < 7 / 9) (by nlinarith : (7 / 9 : ℝ) ≤ 4 / 9 * u ^ 2 - 1)
  have e : (2 * (k : ℝ) - 2) / (7 / 9) = 18 * k / 7 - 18 / 7 := by ring
  linarith [h.p1_lt]

/-- Equation (13), corrected: `p₃ < (2k - 4) / ((64/225) u² - 1) + 3` for `k ≥ 3`. (The paper
prints the coefficient `8/15`; the argument gives `(8/15)² = 64/225`, which is also the value
that yields (14).) -/
theorem p2_lt (h : RatioBound k p u) (hk : 3 ≤ k) :
    (p 2 : ℝ) < (2 * k - 4) / (64 / 225 * u ^ 2 - 1) + 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 + m := ⟨k - 2, by omega⟩
  have hq := h.one_lt_cast
  have hsplit := ratio_add 2 m p hq
  rw [prod_range_succ, prod_range_one] at hsplit
  have hq' : ∀ i ∈ range m, (1 : ℝ) < p (2 + i) := fun i hi =>
    hq (2 + i) (mem_range.mpr (by have := mem_range.mp hi; omega))
  have hlt := h.lt_ratio
  rw [hsplit] at hlt
  have hc0 := one_add_one_div_pos (hq 0 h.zero_mem)
  have hc := mul_le_mul h.first_factor_le h.second_factor_le
    (one_add_one_div_pos (hq 1 (mem_range.mpr (by omega)))).le (by norm_num)
  have hv := div_lt_of_lt_mul (by norm_num) hc (ratio_pos hq') hlt
  have hu := h.two_le_u
  have e1 : (u / (3 / 2 * (5 / 4))) ^ 2 - 1 = 64 / 225 * u ^ 2 - 1 := by ring
  have hv1 : 1 < (u / (3 / 2 * (5 / 4))) ^ 2 := by nlinarith
  have h01 : p 0 + 2 ≤ p 1 := h.add_two_le 0 (by omega)
  have h12 : p 1 + 2 ≤ p 2 := h.add_two_le 1 (by omega)
  have h3 := h.three_le
  have key := lt_of_lt_ratio (q := fun i => p (2 + i)) (a := p 2) rfl (by omega) (by omega)
    (fun i hi => by
      have := h.add_two_le (2 + i) (by omega)
      rwa [Nat.add_assoc 2 i 1] at this)
    (div_pos h.u_pos (by norm_num)) hv1 hv
  have e2 : 2 * ((2 + m : ℕ) : ℝ) - 4 = 2 * m := by push_cast; ring
  rw [e1] at key
  rw [e2]
  exact key

/-- Equation (14): `p₃ < 450k / 31 - 807 / 31` for `k ≥ 3`, from (13) and `u ≥ 2`. -/
theorem p2_lt_linear (h : RatioBound k p u) (hk : 3 ≤ k) :
    (p 2 : ℝ) < 450 * k / 31 - 807 / 31 := by
  have hu := h.two_le_u
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 := div_le_div_of_nonneg_left (by linarith : (0 : ℝ) ≤ 2 * k - 4)
    (by norm_num : (0 : ℝ) < 31 / 225) (by nlinarith : (31 / 225 : ℝ) ≤ 64 / 225 * u ^ 2 - 1)
  have e : (2 * (k : ℝ) - 4) / (31 / 225) = 450 * k / 31 - 900 / 31 := by ring
  linarith [h.p2_lt hk]

end RatioBound

/-- Non-vacuity of `RatioBound`: `k = 3`, `p = (3, 5, 7)`, `u = 2`, where
`r = 105 / 48 > 2`. (No Lehmer number is known, so the Lehmer corollaries below cannot be
instantiated.) -/
theorem ratioBound_witness : RatioBound 3 (fun i => 2 * i + 3) 2 where
  two_le_k := by norm_num
  three_le := by norm_num
  add_two_le := fun i _ => by omega
  two_le_u := le_rfl
  lt_ratio := by norm_num [ratio, prod_range_succ]

namespace IsLehmerNumber

variable {n k : ℕ} {p : ℕ → ℕ}

/-- A Lehmer number `n = p₁ ⋯ p_k` satisfies the hypotheses of Sections 2–4 with
`u = (n - 1) / φ(n)`. -/
theorem ratioBound (hn : IsLehmerNumber n) (hp : IsSortedPrimeFactorization n k p) :
    RatioBound k p (lehmerQuotient n) where
  two_le_k := hn.two_le_card hp
  three_le := hn.three_le hp (by have := hn.two_le_card hp; omega)
  add_two_le := hn.add_two_le hp
  two_le_u := by exact_mod_cast hn.two_le_lehmerQuotient
  lt_ratio := hn.lehmerQuotient_lt_ratio hp

/-- Equation (3) for a Lehmer number. -/
theorem ratio_lt_pow (hn : IsLehmerNumber n) (hp : IsSortedPrimeFactorization n k p) :
    ratio k p < (1 + 1 / ((p 0 : ℝ) - 1)) ^ k :=
  (hn.ratioBound hp).ratio_lt_pow

/-- Equation (4) for a Lehmer number: `p₁ < 1 + 1 / (u^{1/k} - 1)`. -/
theorem eq4 (hn : IsLehmerNumber n) (hp : IsSortedPrimeFactorization n k p) :
    (p 0 : ℝ) < 1 + 1 / ((lehmerQuotient n : ℝ) ^ ((1 : ℝ) / k) - 1) :=
  (hn.ratioBound hp).lt_one_add_one_div_rpow

/-- Equation (5) for a Lehmer number: `p₁ < 1 + 1 / (2^{1/k} - 1)`. -/
theorem eq5 (hn : IsLehmerNumber n) (hp : IsSortedPrimeFactorization n k p) :
    (p 0 : ℝ) < 1 + 1 / ((2 : ℝ) ^ ((1 : ℝ) / k) - 1) :=
  (hn.ratioBound hp).lt_one_add_one_div_two_rpow

/-- Equation (7) for a Lehmer number: `p₁ < 1 + k / log 2`. -/
theorem eq7 (hn : IsLehmerNumber n) (hp : IsSortedPrimeFactorization n k p) :
    (p 0 : ℝ) < 1 + k / Real.log 2 :=
  (hn.ratioBound hp).lt_one_add_div_log_two

/-- Section 3 for a Lehmer number: `pᵢ ≥ p₁ + 2(i - 1)`. -/
theorem add_two_mul_le (hn : IsLehmerNumber n) (hp : IsSortedPrimeFactorization n k p)
    {i : ℕ} (hi : i < k) : p 0 + 2 * i ≤ p i :=
  (hn.ratioBound hp).add_two_mul_le hi

/-- Equation (8) for a Lehmer number: `∑_{i=1}^{k} 1 / (p₁ + 2i - 3) > ln u`. -/
theorem eq8 (hn : IsLehmerNumber n) (hp : IsSortedPrimeFactorization n k p) :
    Real.log (lehmerQuotient n) < ∑ j ∈ range k, 1 / ((p 0 : ℝ) + 2 * j - 1) :=
  (hn.ratioBound hp).log_lt_sum

/-- Equation (9) for a Lehmer number: `p₁ < 2k / (u² - 1) + 3`. -/
theorem eq9 (hn : IsLehmerNumber n) (hp : IsSortedPrimeFactorization n k p) :
    (p 0 : ℝ) < 2 * k / ((lehmerQuotient n : ℝ) ^ 2 - 1) + 3 :=
  (hn.ratioBound hp).lt_two_mul_div_sq_sub_one_add_three

/-- Equation (10) for a Lehmer number: `p₁ < 2k / 3 + 3`. -/
theorem eq10 (hn : IsLehmerNumber n) (hp : IsSortedPrimeFactorization n k p) :
    (p 0 : ℝ) < 2 * k / 3 + 3 :=
  (hn.ratioBound hp).lt_two_mul_div_three_add_three

/-- Equation (11) for a Lehmer number: `p₂ < (2k - 2) / ((4/9) u² - 1) + 3`. -/
theorem eq11 (hn : IsLehmerNumber n) (hp : IsSortedPrimeFactorization n k p) :
    (p 1 : ℝ) < (2 * k - 2) / (4 / 9 * (lehmerQuotient n : ℝ) ^ 2 - 1) + 3 :=
  (hn.ratioBound hp).p1_lt

/-- Equation (12) for a Lehmer number: `p₂ < 18k / 7 + 3 / 7`. -/
theorem eq12 (hn : IsLehmerNumber n) (hp : IsSortedPrimeFactorization n k p) :
    (p 1 : ℝ) < 18 * k / 7 + 3 / 7 :=
  (hn.ratioBound hp).p1_lt_linear

/-- Equation (13) (with the corrected coefficient `64/225`) for a Lehmer number with `k ≥ 3`. -/
theorem eq13 (hn : IsLehmerNumber n) (hp : IsSortedPrimeFactorization n k p) (hk : 3 ≤ k) :
    (p 2 : ℝ) < (2 * k - 4) / (64 / 225 * (lehmerQuotient n : ℝ) ^ 2 - 1) + 3 :=
  (hn.ratioBound hp).p2_lt hk

/-- Equation (14) for a Lehmer number with `k ≥ 3`: `p₃ < 450k / 31 - 807 / 31`. -/
theorem eq14 (hn : IsLehmerNumber n) (hp : IsSortedPrimeFactorization n k p) (hk : 3 ≤ k) :
    (p 2 : ℝ) < 450 * k / 31 - 807 / 31 :=
  (hn.ratioBound hp).p2_lt_linear hk

end IsLehmerNumber

end Papers.arxiv_2612_18460
