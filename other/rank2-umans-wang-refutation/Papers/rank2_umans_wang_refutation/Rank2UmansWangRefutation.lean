module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import PaperLib.Combinatorics.Additive.GeneralizedArithmeticProgression
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Canonical Umans-Wang (`arXiv:2511.10851`) Strong Divisor Conjecture Definitions

This module exports the canonical Umans-Wang divisor predicates built directly on
`PaperLib.Nat.GeneralizedAP` to match `google-deepmind/formal-papers-2025/arxiv/2511.10851`
(`DivisorConjectures.lean`) verbatim:

* `Papers.rank2_umans_wang_refutation.HasDivisorProperty`: Definition 3.1 of Umans and Wang
  (`arXiv:2511.10851`).
* `Papers.rank2_umans_wang_refutation.IsStrongDivisorPair`: faithfully replicated
  `(n, α, β, δ)`-strong divisor pair predicate from `Papers.arxiv_2511_10851.IsStrongDivisorPair`.
* `Papers.rank2_umans_wang_refutation.BoundedRankStrongDivisorConjecture`: bounded-rank
  specialization where the combined GAP rank `S.dim + T.dim` is bounded by a fixed constant `r`.

All super-Chebyshev refutation theorems proving results strictly beyond `arXiv:2511.10851` live in
the companion modules `SuperChebyshevRank2Refutation`, `HigherRankAndAsymmetricRefutation`, and
`SupercriticalNonHeavyRefutation`.
-/

public section

namespace Papers.rank2_umans_wang_refutation

open PaperLib.Nat

/-! ### Replicated Umans-Wang (`arXiv:2511.10851`) Predicates -/

/-- Definition 3.1 of Umans and Wang (`arXiv:2511.10851`): a subset `A ⊆ ℤ` satisfies the
`n`-divisor property if all elements of `A` are strictly positive and every integer `i` with
`1 ≤ i ≤ n` divides at least one element of `A`. -/
@[expose] def HasDivisorProperty (n : ℕ) (A : Set ℤ) : Prop :=
  (∀ a ∈ A, (0 : ℤ) < a) ∧ ∀ i : ℕ, 1 ≤ i → i ≤ n → ∃ a ∈ A, (i : ℤ) ∣ a

/-- Faithfully replicated `(n, α, β, δ)`-strong divisor pair predicate from
`Papers.arxiv_2511_10851.IsStrongDivisorPair`. -/
@[expose] def IsStrongDivisorPair (n : ℕ) (α β δ : ℝ) (S T : GeneralizedAP) : Prop :=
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
@[expose] def BoundedRankStrongDivisorConjecture (r : ℕ) (α β : ℝ) : Prop :=
  ∃ o : ℕ → ℝ, (∀ n, 0 ≤ o n) ∧ Filter.Tendsto o Filter.atTop (nhds 0) ∧
    ∀ N : ℕ, ∃ n ≥ N, ∃ S T : GeneralizedAP,
      S.dim + T.dim ≤ r ∧ IsStrongDivisorPair n α β (o n) S T

end Papers.rank2_umans_wang_refutation

end
