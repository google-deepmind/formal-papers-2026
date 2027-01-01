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
public import Mathlib.Analysis.Real.Sqrt
import Papers.arxiv_2612_18460.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Upper bounds for the largest prime factor of a Lehmer number

Sections 5 and 6 of arXiv:2612.18460v1 (X. Zhuang, *On the Upper Bounds of Lehmer Number's
Prime Factors*). Let `n = p₁ ⋯ p_k` be a Lehmer number, `u = (n - 1) / φ(n)`,
`Q = p₁ ⋯ p_{k-1}` (`headProd`) and `D = (p₁ - 1) ⋯ (p_{k-1} - 1)` (`headTotient`).

* Section 5, Lemma: `(q - 1) ∣ (n / q - 1)` for every prime factor `q` of `n`
  (`IsLehmerNumber.sub_one_dvd_div_sub_one`), and `rᵢ = (n / pᵢ - 1) / (pᵢ - 1) ≥ 2`.
* Section 5: `2pᵢ² - pᵢ - n ≤ 0`, `pᵢ ≤ (1 + √(1 + 8n)) / 4 = 1/4 + √(1/16 + n/2)` and
  `p_k < √(n/2) + 1`.
* Section 6: `Q p_k - 1 = uD(p_k - 1)`, `(uD - Q) p_k = uD - 1`, Equation (16)
  `p_k = 1 + (Q - 1) / m` with `m = uD - Q`, `m > 1`, `m` odd, `m ≥ 3`, and Equation (17)
  `p_k ≤ (Q + 2) / 3`.
* Equation (15), `p_k < Q / 2`, and `p_k < √(n/2)`. The paper's derivation of these in
  Section 5 contains a gap (it asserts `√(n/2) + 1 ≤ √(n/2)`); we derive both from (17).

Indices are `0`-based: the paper's `p₁` and `p_k` are `p 0` and `p (k - 1)`.
-/

public section

namespace Papers.arxiv_2612_18460

open Finset

/-- Section 5: `(1 + √(1 + 8x)) / 4 = 1/4 + √(1/16 + x/2)`. -/
theorem one_add_sqrt_div_four_eq (x : ℝ) :
    (1 + √(1 + 8 * x)) / 4 = 1 / 4 + √(1 / 16 + x / 2) := by
  have e : 1 + 8 * x = 4 ^ 2 * (1 / 16 + x / 2) := by ring
  rw [e, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

/-- Section 5 ("easy to verify"): `1/4 + √(1/16 + x/2) < √(x/2) + 1` for `x ≥ 0`. -/
theorem quarter_add_sqrt_lt {x : ℝ} (hx : 0 ≤ x) :
    1 / 4 + √(1 / 16 + x / 2) < √(x / 2) + 1 := by
  have hs := Real.sqrt_nonneg (x / 2)
  have hsq := Real.sq_sqrt (by linarith : 0 ≤ x / 2)
  have h : √(1 / 16 + x / 2) < √(x / 2) + 3 / 4 := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  linarith

namespace IsLehmerNumber

variable {n k : ℕ} {p : ℕ → ℕ}

/-- Lemma of Section 5: if `q` is a prime factor of a Lehmer number `n`, then
`(q - 1) ∣ (n / q - 1)`. -/
theorem sub_one_dvd_div_sub_one (hn : IsLehmerNumber n) {q : ℕ} (hq : q.Prime) (hqn : q ∣ n) :
    q - 1 ∣ n / q - 1 := by
  obtain ⟨m, rfl⟩ := hqn
  rw [Nat.mul_div_cancel_left m hq.pos]
  have hcop : Nat.Coprime q m := (Nat.Prime.coprime_iff_not_dvd hq).mpr fun ⟨c, hc⟩ =>
    hq.ne_one (Nat.isUnit_iff.mp (hn.squarefree q ⟨c, by rw [hc, mul_assoc]⟩))
  have h1 : q - 1 ∣ q * m - 1 := by
    have h := hn.totient_dvd
    rw [Nat.totient_mul hcop, Nat.totient_prime hq] at h
    exact (dvd_mul_right _ _).trans h
  have h2 : q - 1 ∣ q * m - m := ⟨m, by rw [Nat.sub_mul, one_mul]⟩
  have h3 := Nat.dvd_sub h1 h2
  have hm : m ≠ 0 := by
    rintro rfl
    have := hn.one_lt
    omega
  have hle : m ≤ q * m := Nat.le_mul_of_pos_left m hq.pos
  have e : q * m - 1 - (q * m - m) = m - 1 := by omega
  rwa [e] at h3

/-- Section 5: `rᵢ = (n / pᵢ - 1) / (pᵢ - 1) ≥ 2`. (`rᵢ = 0` would make `n` prime and `rᵢ = 1`
would give `n = pᵢ²`, contradicting squarefreeness.) -/
theorem two_le_div_sub_one (hn : IsLehmerNumber n) {q : ℕ} (hq : q.Prime) (hqn : q ∣ n) :
    2 ≤ (n / q - 1) / (q - 1) := by
  obtain ⟨r, hr⟩ := hn.sub_one_dvd_div_sub_one hq hqn
  have hq1 : 0 < q - 1 := by have := hq.two_le; omega
  rw [hr, Nat.mul_div_cancel_left r hq1]
  obtain ⟨m, rfl⟩ := hqn
  rw [Nat.mul_div_cancel_left m hq.pos] at hr
  by_contra hlt
  obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
  · rw [mul_zero] at hr
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · have := hn.one_lt
      omega
    · exact hn.not_prime (by rwa [mul_one])
  · rw [mul_one] at hr
    obtain rfl : m = q := by have := hq.two_le; omega
    exact hq.ne_one (Nat.isUnit_iff.mp (hn.squarefree _ dvd_rfl))

/-- Section 5: `n / pᵢ - 1 = rᵢ (pᵢ - 1) ≥ 2 (pᵢ - 1)`. -/
theorem two_mul_sub_one_le (hn : IsLehmerNumber n) {q : ℕ} (hq : q.Prime) (hqn : q ∣ n) :
    2 * (q - 1) ≤ n / q - 1 :=
  calc 2 * (q - 1) ≤ (n / q - 1) / (q - 1) * (q - 1) :=
        Nat.mul_le_mul_right _ (hn.two_le_div_sub_one hq hqn)
    _ = n / q - 1 := Nat.div_mul_cancel (hn.sub_one_dvd_div_sub_one hq hqn)

/-- Section 5: `2pᵢ² - pᵢ - n ≤ 0`. -/
theorem two_mul_sq_sub_sub_nonpos (hn : IsLehmerNumber n) {q : ℕ} (hq : q.Prime)
    (hqn : q ∣ n) : 2 * (q : ℝ) ^ 2 - q - n ≤ 0 := by
  have h := hn.two_mul_sub_one_le hq hqn
  have h' : 2 * q ≤ n / q + 1 := by have := hq.two_le; omega
  have h2 := Nat.mul_le_mul_left q h'
  rw [Nat.mul_add, mul_one, Nat.mul_div_cancel' hqn] at h2
  have h3 : (q : ℝ) * (2 * q) ≤ n + q := by exact_mod_cast h2
  nlinarith

/-- Section 5: `pᵢ ≤ (1 + √(1 + 8n)) / 4` for every prime factor `pᵢ`. -/
theorem le_one_add_sqrt_div_four (hn : IsLehmerNumber n) {q : ℕ} (hq : q.Prime)
    (hqn : q ∣ n) : (q : ℝ) ≤ (1 + √(1 + 8 * (n : ℝ))) / 4 := by
  have h := hn.two_mul_sq_sub_sub_nonpos hq hqn
  have h1 : |4 * (q : ℝ) - 1| ≤ √(1 + 8 * (n : ℝ)) := Real.abs_le_sqrt (by nlinarith)
  have h2 := le_abs_self (4 * (q : ℝ) - 1)
  linarith

/-- Section 5, for the greatest prime factor: `p_k ≤ (1 + √(1 + 8n)) / 4 = 1/4 + √(1/16 + n/2)`.
-/
theorem le_quarter_add_sqrt (hn : IsLehmerNumber n) (hp : IsSortedPrimeFactorization n k p) :
    (p (k - 1) : ℝ) ≤ (1 + √(1 + 8 * (n : ℝ))) / 4 ∧
      (1 + √(1 + 8 * (n : ℝ))) / 4 = 1 / 4 + √(1 / 16 + (n : ℝ) / 2) := by
  have hk := hn.two_le_card hp
  exact ⟨hn.le_one_add_sqrt_div_four (hp.prime _ (by omega)) (hp.dvd (by omega)),
    one_add_sqrt_div_four_eq _⟩

/-- Section 5: `p_k < √(n/2) + 1`. -/
theorem lt_sqrt_half_add_one (hn : IsLehmerNumber n) (hp : IsSortedPrimeFactorization n k p) :
    (p (k - 1) : ℝ) < √((n : ℝ) / 2) + 1 := by
  obtain ⟨h1, h2⟩ := hn.le_quarter_add_sqrt hp
  have h3 := quarter_add_sqrt_lt (Nat.cast_nonneg n)
  linarith

/-! ### Section 6 -/

/-- Section 6: `n = Q p_k`. -/
theorem headProd_mul (hn : IsLehmerNumber n) (hp : IsSortedPrimeFactorization n k p) :
    headProd k p * p (k - 1) = n := by
  have hk := hn.two_le_card hp
  rw [headProd, ← prod_range_succ, Nat.sub_add_cancel (by omega : 1 ≤ k), hp.prod_eq]

/-- Section 6: `φ(n) = D (p_k - 1)`. -/
theorem totient_eq_headTotient_mul (hn : IsLehmerNumber n)
    (hp : IsSortedPrimeFactorization n k p) :
    n.totient = headTotient k p * (p (k - 1) - 1) := by
  have hk := hn.two_le_card hp
  rw [headTotient, ← prod_range_succ (fun i => p i - 1), Nat.sub_add_cancel (by omega : 1 ≤ k),
    hp.totient_eq]

/-- Section 6: the divisibility condition rewritten as `Q p_k - 1 = uD(p_k - 1)` (in `ℕ`). -/
theorem headProd_mul_sub_one_eq (hn : IsLehmerNumber n) (hp : IsSortedPrimeFactorization n k p) :
    headProd k p * p (k - 1) - 1 = lehmerQuotient n * headTotient k p * (p (k - 1) - 1) := by
  rw [hn.headProd_mul hp, mul_assoc, ← hn.totient_eq_headTotient_mul hp,
    hn.lehmerQuotient_mul_totient]

/-- Section 6: `Q p_k - 1 = uD(p_k - 1)`, cast to a commutative ring. -/
theorem cast_headProd_mul_sub_one_eq {R : Type*} [CommRing R] (hn : IsLehmerNumber n)
    (hp : IsSortedPrimeFactorization n k p) :
    (headProd k p : R) * p (k - 1) - 1 =
      lehmerQuotient n * headTotient k p * ((p (k - 1) : R) - 1) := by
  have hk := hn.two_le_card hp
  have hP := (hp.prime (k - 1) (by omega)).one_le
  have hQP : 1 ≤ headProd k p * p (k - 1) := by
    rw [hn.headProd_mul hp]
    exact hn.one_lt.le
  rw [← Nat.cast_one (R := R), ← Nat.cast_mul, ← Nat.cast_sub hQP,
    hn.headProd_mul_sub_one_eq hp, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hP]

/-- Section 6: `(uD - Q) p_k = uD - 1`. -/
theorem sub_mul_eq (hn : IsLehmerNumber n) (hp : IsSortedPrimeFactorization n k p) :
    ((lehmerQuotient n : ℝ) * headTotient k p - headProd k p) * p (k - 1) =
      lehmerQuotient n * headTotient k p - 1 := by
  linear_combination -(hn.cast_headProd_mul_sub_one_eq (R := ℝ) hp)

/-- `(uD - Q)(p_k - 1) = Q - 1` in `ℤ`. -/
theorem sub_mul_sub_one_eq (hn : IsLehmerNumber n) (hp : IsSortedPrimeFactorization n k p) :
    ((lehmerQuotient n : ℤ) * headTotient k p - headProd k p) * ((p (k - 1) : ℤ) - 1) =
      headProd k p - 1 := by
  linear_combination -(hn.cast_headProd_mul_sub_one_eq (R := ℤ) hp)

theorem prime_dvd_headProd (hn : IsLehmerNumber n) (hp : IsSortedPrimeFactorization n k p) :
    p 0 ∣ headProd k p := by
  have hk := hn.two_le_card hp
  rw [headProd]
  exact dvd_prod_of_mem p (mem_range.mpr (by omega))

/-- `Q` is odd, since it divides the odd number `n`. -/
theorem odd_headProd (hn : IsLehmerNumber n) (hp : IsSortedPrimeFactorization n k p) :
    Odd (headProd k p) :=
  hn.odd.of_dvd_nat ⟨p (k - 1), (hn.headProd_mul hp).symm⟩

/-- `D` is even, since `p₁ - 1` is even. -/
theorem two_dvd_headTotient (hn : IsLehmerNumber n) (hp : IsSortedPrimeFactorization n k p) :
    2 ∣ headTotient k p := by
  have hk := hn.two_le_card hp
  have ho := Nat.odd_iff.mp (hn.odd_factor hp (i := 0) (by omega))
  have h2 : 2 ∣ p 0 - 1 := ⟨(p 0 - 1) / 2, by omega⟩
  rw [headTotient]
  exact h2.trans (dvd_prod_of_mem (fun i => p i - 1) (mem_range.mpr (by omega)))

/-- `p_k ≥ 5` and `Q ≥ 3`. -/
theorem five_le_and_three_le (hn : IsLehmerNumber n) (hp : IsSortedPrimeFactorization n k p) :
    5 ≤ p (k - 1) ∧ 3 ≤ headProd k p := by
  have hk := hn.two_le_card hp
  have h3 := hn.three_le hp (by omega)
  have hlt := hp.lt_of_lt (i := 0) (j := k - 1) (by omega) (by omega)
  have ho := Nat.odd_iff.mp (hn.odd_factor hp (i := k - 1) (by omega))
  have hQ := Nat.le_of_dvd (hn.odd_headProd hp).pos (hn.prime_dvd_headProd hp)
  omega

/-- Section 6: `m = uD - Q > 1`. (The paper argues that `m = 1` would give `p_k = Q`; here
`p_k = Q` is impossible because `p₁ ∣ Q` and `p₁ < p_k`.) -/
theorem one_lt_sub (hn : IsLehmerNumber n) (hp : IsSortedPrimeFactorization n k p) :
    1 < (lehmerQuotient n : ℤ) * headTotient k p - headProd k p := by
  have hk := hn.two_le_card hp
  have hR := hn.sub_mul_sub_one_eq hp
  obtain ⟨h5, h3⟩ := hn.five_le_and_three_le hp
  have h5' : (5 : ℤ) ≤ p (k - 1) := by exact_mod_cast h5
  have h3' : (3 : ℤ) ≤ headProd k p := by exact_mod_cast h3
  have hpos : 0 < (lehmerQuotient n : ℤ) * headTotient k p - headProd k p := by nlinarith
  by_contra hle
  have h1 : (lehmerQuotient n : ℤ) * headTotient k p - headProd k p = 1 := by omega
  rw [h1, one_mul] at hR
  have hPQ : p (k - 1) = headProd k p := by omega
  have hdvd : p 0 ∣ p (k - 1) := hPQ ▸ hn.prime_dvd_headProd hp
  rcases (hp.prime (k - 1) (by omega)).eq_one_or_self_of_dvd _ hdvd with h | h
  · exact (hp.prime 0 (by omega)).ne_one h
  · exact absurd h (hp.lt_of_lt (by omega : 0 < k - 1) (by omega)).ne

/-- Section 6: `m = uD - Q` is odd (`D` is even and `Q` is odd), hence `m ≥ 3`. -/
theorem odd_sub_and_three_le (hn : IsLehmerNumber n) (hp : IsSortedPrimeFactorization n k p) :
    Odd ((lehmerQuotient n : ℤ) * headTotient k p - headProd k p) ∧
      3 ≤ (lehmerQuotient n : ℤ) * headTotient k p - headProd k p := by
  obtain ⟨t, ht⟩ := hn.two_dvd_headTotient hp
  obtain ⟨s, hs⟩ := hn.odd_headProd hp
  obtain ⟨w, hw⟩ : ∃ w : ℤ,
      (lehmerQuotient n : ℤ) * headTotient k p - headProd k p = 2 * w - 1 :=
    ⟨lehmerQuotient n * t - s, by rw [ht, hs]; push_cast; ring⟩
  have h1 := hn.one_lt_sub hp
  rw [hw] at h1 ⊢
  exact ⟨⟨w - 1, by ring⟩, by omega⟩

/-- Equation (16): `p_k = 1 + (Q - 1) / m` with `m = uD - Q`. -/
theorem eq16 (hn : IsLehmerNumber n) (hp : IsSortedPrimeFactorization n k p) :
    (p (k - 1) : ℝ) = 1 + ((headProd k p : ℝ) - 1) /
      ((lehmerQuotient n : ℝ) * headTotient k p - headProd k p) := by
  obtain ⟨-, h3⟩ := hn.odd_sub_and_three_le hp
  have h3' : (3 : ℝ) ≤ (lehmerQuotient n : ℝ) * headTotient k p - headProd k p := by
    exact_mod_cast h3
  have hR := hn.cast_headProd_mul_sub_one_eq (R := ℝ) hp
  rw [one_add_div (by linarith), eq_div_iff (by linarith)]
  linear_combination -hR

/-- `3 p_k ≤ Q + 2` in `ℕ`, from `m (p_k - 1) = Q - 1` and `m ≥ 3`. -/
theorem three_mul_le (hn : IsLehmerNumber n) (hp : IsSortedPrimeFactorization n k p) :
    3 * p (k - 1) ≤ headProd k p + 2 := by
  have hR := hn.sub_mul_sub_one_eq hp
  obtain ⟨-, h3⟩ := hn.odd_sub_and_three_le hp
  obtain ⟨h5, -⟩ := hn.five_le_and_three_le hp
  have h5' : (5 : ℤ) ≤ p (k - 1) := by exact_mod_cast h5
  have h : 3 * (p (k - 1) : ℤ) ≤ headProd k p + 2 := by nlinarith
  exact_mod_cast h

/-- Equation (17): `p_k = 1 + (Q - 1) / m ≤ 1 + (Q - 1) / 3 = (Q + 2) / 3`. -/
theorem eq17 (hn : IsLehmerNumber n) (hp : IsSortedPrimeFactorization n k p) :
    (p (k - 1) : ℝ) ≤ 1 + ((headProd k p : ℝ) - 1) / 3 ∧
      1 + ((headProd k p : ℝ) - 1) / 3 = ((headProd k p : ℝ) + 2) / 3 := by
  have h : (3 * p (k - 1) : ℝ) ≤ headProd k p + 2 := by exact_mod_cast hn.three_mul_le hp
  constructor
  · linarith
  · ring

/-- Equation (15): `p_k < Q / 2`, i.e. the greatest prime factor is less than half of the
product of all the other prime factors. (Derived here from (17) and `p_k ≥ 5`.) -/
theorem eq15 (hn : IsLehmerNumber n) (hp : IsSortedPrimeFactorization n k p) :
    (p (k - 1) : ℝ) < (headProd k p : ℝ) / 2 := by
  have h := hn.three_mul_le hp
  obtain ⟨h5, -⟩ := hn.five_le_and_three_le hp
  have h' : 2 * p (k - 1) < headProd k p := by omega
  have h'' : (2 * p (k - 1) : ℝ) < headProd k p := by exact_mod_cast h'
  linarith

/-- Section 5: `p_k < √(n/2)`, equivalently `p_k² < p_k Q / 2`. -/
theorem lt_sqrt_half (hn : IsLehmerNumber n) (hp : IsSortedPrimeFactorization n k p) :
    (p (k - 1) : ℝ) < √((n : ℝ) / 2) := by
  have h := hn.eq15 hp
  have hn' : (n : ℝ) = headProd k p * p (k - 1) := by exact_mod_cast (hn.headProd_mul hp).symm
  obtain ⟨h5, -⟩ := hn.five_le_and_three_le hp
  have h5' : (5 : ℝ) ≤ p (k - 1) := by exact_mod_cast h5
  rw [Real.lt_sqrt (by linarith), hn']
  nlinarith

end IsLehmerNumber

end Papers.arxiv_2612_18460
