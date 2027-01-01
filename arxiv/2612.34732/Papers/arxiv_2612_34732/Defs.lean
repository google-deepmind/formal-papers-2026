/-
Copyright (c) 2026 WEIWENLAN. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WEIWENLAN
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgii Khaziev, "A Sharp Bound on the
   Palindromic Length of Factors and Binary Extremal Words", arXiv:2612.34732 (v1),
   https://arxiv.org/abs/2612.34732.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.List.Palindrome

/-!
# Definitions (Section 1 of the paper)

Words over an alphabet `α` are lists `List α`; letters are indexed from zero. Right-infinite
words are functions `ℕ → α`. Palindromes are Mathlib's `List.Palindrome` (`p = p^R`).

* `IsPalFactorization w ps`: `w = p₁ ⋯ p_k` with nonempty palindromes `p_s` (`ps = [p₁, …, p_k]`);
* `PL w`: the palindromic length, the least `k` admitting such a factorization (`PL(ε) = 0`);
* `slice w i j`: the factor `w[i:j]` (positions `i, …, j - 1`);
* `P w`, `F w`: the maxima of `PL` over the prefixes `w[0:j]` and over the factors `w[i:j]`
  of a finite word;
* `Pminus v`: the paper's `P⁻(v) = max_{0 ≤ j < |v|} PL(v[0:j])` (used for nonempty `v`);
* `pre u j`, `fac u i j`: the prefix `u[0:j]` and the factor `u[i:j]` of an infinite word;
* `Pinf u`, `Finf u`: the suprema (in `ℕ∞`) of `PL` over the prefixes and factors of `u`;
* `Mq q n`, `M n`: the extremal functions `M_q(n)` and `M(n) = sup_{q ≥ 1} M_q(n)`.
-/

public section

namespace Papers.arxiv_2612_34732

variable {α : Type*}

/-- `ps` is a palindromic factorization of `w`: `w = p₁ ⋯ p_k` where `ps = [p₁, …, p_k]` and
every `p_s` is a nonempty palindrome. -/
@[expose, reducible] def IsPalFactorization (w : List α) (ps : List (List α)) : Prop :=
  ps.flatten = w ∧ ∀ p ∈ ps, p ≠ [] ∧ p.Palindrome

/-- The palindromic length `PL(w)`: the minimum number of nonempty palindromes whose
concatenation is `w` (so `PL(ε) = 0`, via the empty factorization). The set is nonempty
(`isPalFactorization_singletons`), so the infimum is a minimum. -/
@[expose] noncomputable def PL (w : List α) : ℕ :=
  sInf {k | ∃ ps, IsPalFactorization w ps ∧ ps.length = k}

/-- The factor `w[i:j]` of a finite word, of length `j - i`, at positions `i, …, j - 1`
(for `i ≤ j ≤ |w|`). -/
@[expose] def slice (w : List α) (i j : ℕ) : List α :=
  (w.take j).drop i

/-- `P(w) = max_{v ∈ Pref(w)} PL(v)` for a finite word `w`; the prefixes of `w` are the words
`w[0:j]`, `0 ≤ j ≤ |w|` (see `PL_le_P_of_isPrefix`). -/
@[expose] noncomputable def P (w : List α) : ℕ :=
  (Finset.range (w.length + 1)).sup fun j => PL (w.take j)

/-- `F(w) = max_{v ∈ Fact(w)} PL(v)` for a finite word `w`; the factors of `w` are the words
`w[i:j]`, `0 ≤ i ≤ j ≤ |w|` (pairs with `i > j` give the empty word; see
`PL_le_F_of_isInfix`). -/
@[expose] noncomputable def F (w : List α) : ℕ :=
  ((Finset.range (w.length + 1)) ×ˢ (Finset.range (w.length + 1))).sup fun ij =>
    PL (slice w ij.fst ij.snd)

/-- `P⁻(v) = max_{0 ≤ j < |v|} PL(v[0:j])`. The paper defines it for nonempty `v` only (for
`v = ε` this is `0`); every use below assumes `v ≠ ε`. -/
@[expose] noncomputable def Pminus (v : List α) : ℕ :=
  (Finset.range v.length).sup fun j => PL (v.take j)

/-- The prefix `u[0:j]` of a right-infinite word `u`. -/
@[expose] def pre (u : ℕ → α) (j : ℕ) : List α :=
  (List.range j).map u

/-- The factor `u[i:j]` of a right-infinite word `u`, of length `j - i` (for `i ≤ j`). -/
@[expose] def fac (u : ℕ → α) (i j : ℕ) : List α :=
  (List.range (j - i)).map fun k => u (i + k)

/-- `P(u)`, the supremum of the palindromic lengths of the finite prefixes of an infinite
word `u`. -/
@[expose] noncomputable def Pinf (u : ℕ → α) : ℕ∞ :=
  ⨆ j, (PL (pre u j) : ℕ∞)

/-- `F(u)`, the supremum of the palindromic lengths of the finite factors of an infinite
word `u`. -/
@[expose] noncomputable def Finf (u : ℕ → α) : ℕ∞ :=
  ⨆ i, ⨆ j, (PL (fac u i j) : ℕ∞)

/-- `M_q(n)`: the supremum of `F(w)` over the finite and right-infinite words `w` over the
`q`-letter alphabet `Fin q` with `P(w) ≤ n`. -/
@[expose] noncomputable def Mq (q n : ℕ) : ℕ∞ :=
  sSup ({x | ∃ w : List (Fin q), P w ≤ n ∧ x = (F w : ℕ∞)} ∪
    {x | ∃ u : ℕ → Fin q, Pinf u ≤ n ∧ x = Finf u})

/-- `M(n) = sup_{q ≥ 1} M_q(n)`. -/
@[expose] noncomputable def M (n : ℕ) : ℕ∞ :=
  ⨆ (q : ℕ) (_ : 1 ≤ q), Mq q n

end Papers.arxiv_2612_34732
