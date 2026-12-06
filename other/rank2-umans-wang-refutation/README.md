# Unconditional Zero-Bounded-Scale Rank-2 Refutation of the Umans-Wang Divisor Conjecture

This package contains a complete, end-to-end Lean 4 (`v4.36.0`) proof, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero black-box analytic inputs, refuting the rank-2 specialization of Umans and Wang's Strong Divisor Conjecture (`google-deepmind/formal-papers-2025/arxiv/2511.10851`) across `0 < alpha < 1 / 2` and `2 * beta < if alpha <= 1 / 4 then 1 - alpha else 3 / 2 - 3 * alpha`.

## Source & Attribution

- **Title**: *Unconditional Zero-Bounded-Scale Rank-2 Refutation of the Umans-Wang Divisor Conjecture*
- **Author**: Jonas Hertner
- **Copyright**: Copyright (c) 2026 Jonas Hertner.
- **License**: Apache-2.0 (https://www.apache.org/licenses/LICENSE-2.0). Original mathematical proof and Lean 4 formalization contributed directly by the sole author.

## Novel and Useful Contribution

1. **Direct rank-2 extension of He-Sahai (`arXiv:2608.06681`) with zero bounded-scale assumption:** He and Sahai explicitly remark that their theorem covers only the 1D arithmetic-progression version and does not address higher-rank Strong Divisor Conjecture difference sets `S - T`. Using `PaperLib.Nat.GeneralizedAP` verbatim, we prove the finite zero-bounded-scale rank-2 GAP semiprime-cover lower bound (`rank2_gap_semiprime_cover_lower_bound`) via a discrete `Z^2` lattice-packing basis argument combined with a collinear cube law, with no upper bound assumed on `|c|`, `|a_1|`, or `|a_2|`.
2. **Exact asymptotic refutation directly from Mathlib `Chebyshev`:** Proves `not_boundedRankStrongDivisorConjecture_two` for all `0 < alpha < 1 / 2` and `2 * beta < min(1 - alpha, 3 / 2 - 3 * alpha)`, refuting the entire sharp semiprime-cover region (for instance every `beta < (1 - alpha) / 2` on `0 < alpha <= 1 / 4`, and every `beta < 1 / 4` at `alpha = 1 / 3`, strictly beating trivial pair counting `beta < 1 / 6`).
3. **Direct type-level compatibility with `formal-papers-2025/arxiv/2511.10851`:** Reuses `PaperLib.Combinatorics.Additive.GeneralizedArithmeticProgression` directly with zero carrier duplication and exports only the 3 predicates and 2 headline theorems.

## Declaration Map (`Papers.rank2_umans_wang_refutation`)

| Role | Lean Declaration (`Papers/rank2_umans_wang_refutation/Rank2UmansWangRefutation.lean`) |
| :--- | :--- |
| Replicated `2511.10851` predicates on `PaperLib.Nat.GeneralizedAP` | `HasDivisorProperty`, `IsStrongDivisorPair`, `BoundedRankStrongDivisorConjecture` |
| Finite zero-bounded-scale rank-2 GAP lower bound | `rank2_gap_semiprime_cover_lower_bound` |
| Unconditional asymptotic rank-2 refutation | `not_boundedRankStrongDivisorConjecture_two` |

## Formalization Notes

- **Exact scope caveat:** At Umans and Wang's flagship point `(alpha, beta) = (1 / 3, 1 / 3)`, our bound gives `2 * beta >= 3 / 2 - 3 * (1 / 3) = 1 / 2` (`beta >= 1 / 4`), which refutes all `beta < 1 / 4` (strictly improving trivial pair counting `beta < 1 / 6`) but leaves `(1 / 3, 1 / 3)` itself open.
