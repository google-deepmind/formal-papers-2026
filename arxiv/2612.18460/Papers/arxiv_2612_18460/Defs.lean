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
public import Mathlib.Data.Nat.Totient
public import Mathlib.Basic.Real.Basic

/-!
# Lehmer numbers and their sorted prime factorizations

Definitions from Sections 1 and 2 of arXiv:2612.18460v1 (X. Zhuang,
*On the Upper Bounds of Lehmer Number's Prime Factors*).

* `IsLehmerNumber`: a composite `n` with `φ(n) ∣ n - 1` (Section 1).
* `IsSortedPrimeFactorization`: `n = p₁ p₂ ⋯ p_k` with primes `p₁ < p₂ < ⋯ < p_k`
  (Section 1). The primes are stored as `p : ℕ → ℕ` and indexed from `0`, so the paper's
  `p₁, p₂, p₃, p_k` are `p 0, p 1, p 2, p (k - 1)`.
* `lehmerQuotient`: the integer `u = (n - 1) / φ(n)` (Section 2).
* `ratio`: the real number `r = ∏ pᵢ / ∏ (pᵢ - 1)` (Section 2).
* `headProd`, `headTotient`: `Q = p₁ ⋯ p_{k-1}` and `D = (p₁ - 1) ⋯ (p_{k-1} - 1)`
  (Section 6).
-/

public section

namespace Papers.arxiv_2612_18460

open Finset

/-- Section 1: a *Lehmer number* is a composite natural number `n` such that `φ(n)` divides
`n - 1`. -/
structure IsLehmerNumber (n : ℕ) : Prop where
  /-- `n > 1`. -/
  one_lt : 1 < n
  /-- `n` is not prime (so, together with `1 < n`, `n` is composite). -/
  not_prime : ¬ n.Prime
  /-- Lehmer's divisibility condition `φ(n) ∣ n - 1`. -/
  totient_dvd : n.totient ∣ n - 1

/-- Section 1: `n = p₁ p₂ ⋯ p_k` where `p₁ < p₂ < ⋯ < p_k` are primes. The paper's `pᵢ`
(`1 ≤ i ≤ k`) is `p (i - 1)` here. -/
structure IsSortedPrimeFactorization (n k : ℕ) (p : ℕ → ℕ) : Prop where
  /-- Every `pᵢ` is prime. -/
  prime : ∀ i < k, (p i).Prime
  /-- `p₁ < p₂ < ⋯ < p_k`. -/
  lt_succ : ∀ i, i + 1 < k → p i < p (i + 1)
  /-- `n = p₁ p₂ ⋯ p_k`. -/
  prod_eq : ∏ i ∈ range k, p i = n

/-- Section 2: the quotient `u = (n - 1) / φ(n)`. For a Lehmer number the division is exact
(`IsLehmerNumber.totient_dvd`). -/
@[expose] def lehmerQuotient (n : ℕ) : ℕ := (n - 1) / n.totient

/-- Section 2: `r = (p₁ p₂ ⋯ p_k) / ((p₁ - 1)(p₂ - 1) ⋯ (p_k - 1))`, computed in `ℝ`.
All results using `ratio` assume `pᵢ ≥ 2`, so the denominator is nonzero. -/
@[expose] noncomputable def ratio (k : ℕ) (p : ℕ → ℕ) : ℝ :=
  (∏ i ∈ range k, (p i : ℝ)) / ∏ i ∈ range k, ((p i : ℝ) - 1)

/-- Section 6: `Q = p₁ p₂ ⋯ p_{k-1}`, the product of all prime factors except the largest. -/
@[expose] def headProd (k : ℕ) (p : ℕ → ℕ) : ℕ := ∏ i ∈ range (k - 1), p i

/-- Section 6: `D = (p₁ - 1)(p₂ - 1) ⋯ (p_{k-1} - 1)`. -/
@[expose] def headTotient (k : ℕ) (p : ℕ → ℕ) : ℕ := ∏ i ∈ range (k - 1), (p i - 1)

end Papers.arxiv_2612_18460
