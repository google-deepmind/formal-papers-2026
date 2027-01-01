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
public import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Basic facts about Lehmer numbers

Section 2 of arXiv:2612.18460v1 starts from the following facts.

* A Lehmer number is squarefree (cited from Lehmer [1] in the paper; proved here as
  `IsLehmerNumber.squarefree`), so it has a sorted prime factorization `n = p₁ ⋯ p_k`
  (`exists_isSortedPrimeFactorization`).
* `φ(n) = (p₁ - 1) ⋯ (p_k - 1)` (`IsSortedPrimeFactorization.totient_eq`).
* Equation (1): `∏ pᵢ - 1 = u ∏ (pᵢ - 1)` (`IsLehmerNumber.prod_sub_one_eq`).
* `u ≥ 2` (`IsLehmerNumber.two_le_lehmerQuotient`).
* Equation (2): `r > u` (`IsLehmerNumber.lehmerQuotient_lt_ratio`).

We also record that a Lehmer number is odd and has at least two prime factors, so that every
prime factor is at least `3` and consecutive prime factors differ by at least `2`. (The paper
cites the stronger fact `k ≥ 7` from Lehmer [1]; none of the formalized results needs it.)
-/

public section

namespace Papers.arxiv_2612_18460

open Finset

namespace IsSortedPrimeFactorization

variable {n k : ℕ} {p : ℕ → ℕ}

/-- The primes of a sorted factorization are strictly increasing. -/
theorem lt_of_lt (hp : IsSortedPrimeFactorization n k p) {i j : ℕ} (hij : i < j) (hj : j < k) :
    p i < p j := by
  induction j with
  | zero => omega
  | succ j ih =>
    obtain hlt | rfl : i < j ∨ i = j := by omega
    · exact (ih hlt (by omega)).trans (hp.lt_succ j hj)
    · exact hp.lt_succ i hj

/-- Each `pᵢ` divides `n`. -/
theorem dvd (hp : IsSortedPrimeFactorization n k p) {i : ℕ} (hi : i < k) : p i ∣ n := by
  rw [← hp.prod_eq]
  exact dvd_prod_of_mem p (mem_range.mpr hi)

/-- The totient of a product of distinct primes. -/
theorem totient_prod_range (k : ℕ) (p : ℕ → ℕ) (hpr : ∀ i < k, (p i).Prime)
    (hinj : ∀ i j, i < k → j < k → p i = p j → i = j) :
    (∏ i ∈ range k, p i).totient = ∏ i ∈ range k, (p i - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, prod_range_succ, Nat.totient_mul,
      ih (fun i hi => hpr i (by omega)) (fun i j hi hj => hinj i j (by omega) (by omega)),
      Nat.totient_prime (hpr k (by omega))]
    refine Nat.coprime_prod_left_iff.mpr fun i hi => ?_
    have hik : i < k := mem_range.mp hi
    rw [Nat.coprime_primes (hpr i (by omega)) (hpr k (by omega))]
    intro h
    have := hinj i k (by omega) (by omega) h
    omega

/-- `φ(n) = (p₁ - 1)(p₂ - 1) ⋯ (p_k - 1)` (Section 2). -/
theorem totient_eq (hp : IsSortedPrimeFactorization n k p) :
    n.totient = ∏ i ∈ range k, (p i - 1) := by
  rw [← hp.prod_eq]
  refine totient_prod_range k p hp.prime fun i j hi hj h => ?_
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact absurd h (hp.lt_of_lt hij hj).ne
  · rfl
  · exact absurd h (hp.lt_of_lt hij hi).ne'

/-- Casting `∏ (pᵢ - 1)` to `ℝ`. -/
theorem cast_prod_sub_one (hp : IsSortedPrimeFactorization n k p) :
    ((∏ i ∈ range k, (p i - 1) : ℕ) : ℝ) = ∏ i ∈ range k, ((p i : ℝ) - 1) := by
  rw [Nat.cast_prod]
  refine prod_congr rfl fun i hi => ?_
  rw [Nat.cast_sub (hp.prime i (mem_range.mp hi)).one_le, Nat.cast_one]

/-- `r = n / φ(n)`. -/
theorem ratio_eq (hp : IsSortedPrimeFactorization n k p) :
    ratio k p = (n : ℝ) / n.totient := by
  rw [ratio, hp.totient_eq, hp.cast_prod_sub_one, ← hp.prod_eq, Nat.cast_prod]

end IsSortedPrimeFactorization

/-- Every squarefree `n` has a sorted prime factorization `n = p₁ p₂ ⋯ p_k` with
`k = ω(n)`. -/
theorem exists_isSortedPrimeFactorization {n : ℕ} (hn : Squarefree n) :
    ∃ p : ℕ → ℕ, IsSortedPrimeFactorization n n.primeFactors.card p := by
  refine ⟨fun i => if h : i < n.primeFactors.card then
    n.primeFactors.orderEmbOfFin rfl ⟨i, h⟩ else 0, ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩⟩
  · rw [dite_eq_left hi]
    exact Nat.prime_of_mem_primeFactors (orderEmbOfFin_mem _ _ _)
  · rw [dite_eq_left hi, dite_eq_left (by omega)]
    exact (n.primeFactors.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))
  · calc ∏ i ∈ range n.primeFactors.card, (if h : i < n.primeFactors.card then
            n.primeFactors.orderEmbOfFin rfl ⟨i, h⟩ else 0)
        = ∏ i : Fin n.primeFactors.card, n.primeFactors.orderEmbOfFin rfl i := by
          rw [← Fin.prod_univ_eq_prod_range]
          exact Fintype.prod_congr _ _ fun i => dite_eq_left i.isLt
      _ = ∏ x ∈ univ.map (n.primeFactors.orderEmbOfFin rfl).toEmbedding, x :=
          (prod_map univ (n.primeFactors.orderEmbOfFin rfl).toEmbedding fun x => x).symm
      _ = ∏ x ∈ n.primeFactors, x := by rw [map_orderEmbOfFin_univ]
      _ = n := Nat.prod_primeFactors_of_squarefree hn

namespace IsLehmerNumber

variable {n k : ℕ} {p : ℕ → ℕ}

/-- A Lehmer number is greater than `2`. -/
theorem two_lt (hn : IsLehmerNumber n) : 2 < n := by
  have h2 : n ≠ 2 := fun h => hn.not_prime (h ▸ Nat.prime_two)
  have := hn.one_lt
  omega

/-- A Lehmer number is odd: `φ(n)` is even and divides `n - 1`. -/
theorem odd (hn : IsLehmerNumber n) : Odd n := by
  obtain ⟨t, ht⟩ := (Nat.totient_even hn.two_lt).two_dvd.trans hn.totient_dvd
  have := hn.one_lt
  exact Nat.odd_iff.mpr (by omega)

/-- `φ(n) < n - 1` for a Lehmer number, since `n` is not prime. -/
theorem totient_lt_sub_one (hn : IsLehmerNumber n) : n.totient < n - 1 := by
  have h1 := Nat.totient_lt n hn.one_lt
  have h2 : n.totient ≠ n - 1 := fun h =>
    hn.not_prime ((Nat.totient_eq_iff_prime (zero_lt_one.trans hn.one_lt)).mp h)
  omega

/-- A Lehmer number is squarefree (Section 2, cited from Lehmer [1]): if `q² ∣ n` then
`q ∣ φ(n) ∣ n - 1`, and `q ∣ n`, so `q ∣ 1`. -/
theorem squarefree (hn : IsLehmerNumber n) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hdvd
  obtain ⟨m, hm⟩ := hdvd
  have hqt : q ∣ n.totient := by
    rw [hm, mul_assoc, Nat.totient_mul_of_dvd (dvd_mul_right q m)]
    exact dvd_mul_right _ _
  have hqn : q ∣ n := ⟨q * m, by rw [hm, mul_assoc]⟩
  have h1 : q ∣ n - (n - 1) := Nat.dvd_sub hqn (hqt.trans hn.totient_dvd)
  have h2 : n - (n - 1) = 1 := by have := hn.one_lt; omega
  rw [h2, Nat.dvd_one] at h1
  exact hq.ne_one h1

/-- Equation (1): `(∏ pᵢ) - 1 = u ∏ (pᵢ - 1)` with `u = (n - 1) / φ(n)`. -/
theorem prod_sub_one_eq (hn : IsLehmerNumber n) (hp : IsSortedPrimeFactorization n k p) :
    ∏ i ∈ range k, p i - 1 = lehmerQuotient n * ∏ i ∈ range k, (p i - 1) := by
  rw [hp.prod_eq, ← hp.totient_eq, lehmerQuotient, Nat.div_mul_cancel hn.totient_dvd]

/-- `u * φ(n) = n - 1`. -/
theorem lehmerQuotient_mul_totient (hn : IsLehmerNumber n) :
    lehmerQuotient n * n.totient = n - 1 :=
  Nat.div_mul_cancel hn.totient_dvd

/-- Section 2: `u ≥ 2`. (The paper derives `u > 1` from `k ≥ 7`; here it follows from
`φ(n) < n - 1`.) -/
theorem two_le_lehmerQuotient (hn : IsLehmerNumber n) : 2 ≤ lehmerQuotient n := by
  have hmul := hn.lehmerQuotient_mul_totient
  have hlt := hn.totient_lt_sub_one
  by_contra h
  have : lehmerQuotient n * n.totient ≤ 1 * n.totient := Nat.mul_le_mul_right _ (by omega)
  omega

/-- `u = (n - 1) / φ(n)` holds in `ℝ`. -/
theorem cast_lehmerQuotient_eq (hn : IsLehmerNumber n) :
    (lehmerQuotient n : ℝ) = ((n : ℝ) - 1) / n.totient := by
  have hpos : (0 : ℝ) < n.totient := by
    exact_mod_cast Nat.totient_pos.mpr (zero_lt_one.trans hn.one_lt)
  rw [eq_div_iff hpos.ne', ← Nat.cast_mul, hn.lehmerQuotient_mul_totient,
    Nat.cast_sub hn.one_lt.le, Nat.cast_one]

/-- Equation (2): `r = ∏ pᵢ / ∏ (pᵢ - 1) > (∏ pᵢ - 1) / ∏ (pᵢ - 1) = u`. -/
theorem lehmerQuotient_lt_ratio (hn : IsLehmerNumber n) (hp : IsSortedPrimeFactorization n k p) :
    (lehmerQuotient n : ℝ) < ratio k p := by
  have hpos : (0 : ℝ) < n.totient := by
    exact_mod_cast Nat.totient_pos.mpr (zero_lt_one.trans hn.one_lt)
  rw [hp.ratio_eq, hn.cast_lehmerQuotient_eq]
  exact div_lt_div_of_pos_right (by linarith) hpos

/-- A Lehmer number has at least two prime factors (the paper cites `k ≥ 7` from [1]). -/
theorem two_le_card (hn : IsLehmerNumber n) (hp : IsSortedPrimeFactorization n k p) :
    2 ≤ k := by
  by_contra h
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · have h1 := hp.prod_eq
    rw [prod_range_zero] at h1
    have := hn.one_lt
    omega
  · have h1 := hp.prod_eq
    rw [prod_range_one] at h1
    exact hn.not_prime (by rw [← h1]; exact hp.prime 0 Nat.one_pos)

/-- Every prime factor of a Lehmer number is odd. -/
theorem odd_factor (hn : IsLehmerNumber n) (hp : IsSortedPrimeFactorization n k p) {i : ℕ}
    (hi : i < k) : Odd (p i) :=
  hn.odd.of_dvd_nat (hp.dvd hi)

/-- The least prime factor satisfies `p₁ ≥ 3`. -/
theorem three_le (hn : IsLehmerNumber n) (hp : IsSortedPrimeFactorization n k p) (hk : 0 < k) :
    3 ≤ p 0 := by
  have h2 := (hp.prime 0 hk).two_le
  have ho := Nat.odd_iff.mp (hn.odd_factor hp hk)
  omega

/-- Section 3: consecutive prime factors satisfy `pᵢ₊₁ ≥ pᵢ + 2` (both are odd). -/
theorem add_two_le (hn : IsLehmerNumber n) (hp : IsSortedPrimeFactorization n k p) (i : ℕ)
    (hi : i + 1 < k) : p i + 2 ≤ p (i + 1) := by
  have hlt := hp.lt_succ i hi
  have h1 := Nat.odd_iff.mp (hn.odd_factor hp (i := i) (by omega))
  have h2 := Nat.odd_iff.mp (hn.odd_factor hp hi)
  omega

end IsLehmerNumber

end Papers.arxiv_2612_18460
