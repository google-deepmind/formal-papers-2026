# Formalization of *A resolution of Erdős Problem #190 via Erdős–Lovász, BCT, and Baker–Harman–Pintz* (`arXiv:2604.20588v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A resolution of Erdős Problem #190 via Erdős–Lovász, BCT, and Baker–Harman–Pintz*
- **Author(s)**: Ji Ho Bae
- **Copyright**: Copyright © 2026 Ji Ho Bae (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.20588v1 (`arXiv:2604.20588v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes every definition, lemma, theorem, corollary, and quantitative remark from Ji Ho Bae's preprint `arXiv:2604.20588v1` (`erdos_190_proof.tex`) in Lean 4 inside `namespace Papers.arxiv_2604_20588`. The open problems listed in Section 4.3 of the paper — matching upper bounds on $H(k)$ and a conditional Hunter-style lower bound — are posed as open questions rather than proved claims, while the method's optimization limit $1/(e \log k)$ and its uniqueness are proved in `rZeroRate_le_opt`, `rZeroRate_opt`, and `rZeroRate_eq_opt_iff`.

## Formalization Notes

1. **Proof route of Corollary 1.2**: the source derives Corollary 1.2 from the explicit rate of Theorem 1.1. The formalization proves the same statement (`resolution_erdos_problem_190`, unchanged) directly: a prime $p$ with $(k - 1)/2 < p \le k - 1$ from Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`) and $r = \lfloor k / \log k \rfloor$, fed into `canonicalVanDerWaerden_chain_lower`, give $H(k)^{1/k}/k \ge C k^{0.1}$ for $k \ge 10^4$. Corollary 1.2 therefore uses only standard Lean axioms; Theorem 1.1 and its explicit rate still use Baker–Harman–Pintz.

## Axioms

All combinatorial, probabilistic (symmetric Lovász Local Lemma and Erdős–Lovász), BCT blow-up, monotonicity, and asymptotic arguments are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Matching the source paper, the sole external analytic input is the Baker–Harman–Pintz short-interval prime theorem (Baker–Harman–Pintz 2001, Theorem 1), imported from `PaperLib` as the axiomatized theorem `PaperLib.Nat.baker_harman_pintz_short_interval_primes` (used via `PaperLib.Nat.exists_prime_Ioc_sub_rpow`). It is used for Theorem 1.1 and the results built on it; Corollary 1.2 does not use it (Formalization Note 1).

## Module Map

- [PaperLib/Combinatorics/Ramsey/CanonicalArithProg.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Ramsey/CanonicalArithProg.lean) — Shared canonical van der Waerden (`Nat.canonicalVanDerWaerden`, existence via Szemerédi's theorem under standard Lean axioms) and anti-van der Waerden (`Nat.antiVanDerWaerden`) theory.
- [PaperLib/NumberTheory/Sieve/ShortIntervalPrimes.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Sieve/ShortIntervalPrimes.lean) — Shared short-interval prime theory providing the axiomatized Baker–Harman–Pintz theorem (`PaperLib.Nat.baker_harman_pintz_short_interval_primes`) and its prime-existence corollary (`PaperLib.Nat.exists_prime_Ioc_sub_rpow`).
- [LovaszLowerBound.lean](Papers/arxiv_2604_20588/LovaszLowerBound.lean) — Pigeonhole reductions (`H(k) ≥ W(k - 1, k)`, `aw([n], k) ≥ k`), symmetric Lovász Local Lemma, and the uniform Erdős–Lovász lower bound `W(r, k) - 1 ≥ r^(k - 1) / (16 * k)` (`k ≥ 7` and `k₁ = 10`).
- [BctRecurrence.lean](Papers/arxiv_2604_20588/BctRecurrence.lean) — Restricted Blankenship–Cummings–Taranchuk (BCT) blow-up coloring and recurrence `W(r, k) > p * (W(r - 1, k) - 1)`, color-count monotonicity `W(r', k) ≥ W(r, k)`, iterated BCT chain, and Baker–Harman–Pintz short-interval prime existence.
- [MainTheorem.lean](Papers/arxiv_2604_20588/MainTheorem.lean) — Separation inequality (`k ≥ 10^4`), combined EL + BCT + BHP chain, explicit error rate `ε(k) = O(k^(-0.475) log k) → 0`, main lower bound (`main_theorem`), resolution of Erdős Problem #190 (`resolution_erdos_problem_190`, proved from Bertrand's postulate), and Section 4 remarks.

## Result Correspondence

| Paper result / section | Lean declaration(s) | Axioms |
|:--- |:--- |:--- |
| Section 2.1 | `Nat.canonicalVanDerWaerden`, `Nat.antiVanDerWaerden` | Standard Lean axioms |
| Section 2.2 (pigeonhole remark) | `antiVanDerWaerden_ge_self` | Standard Lean axioms |
| Corollary 2.1 | `canonicalVanDerWaerden_ge_vanDerWaerden` | Standard Lean axioms |
| Lemma 2.2 | `symmetric_lovasz_local_lemma`, `symmetric_lovasz_local_lemma_fin` | Standard Lean axioms |
| Theorem 2.4, Remark 2.5 | `erdos_lovasz_vanDerWaerden_lower`, `erdos_lovasz_vanDerWaerden_lower_of_seven_le`, `exists_erdos_lovasz_threshold` | Standard Lean axioms |
| Theorem 2.7 | `bctBlowupColoring`, `bct_vanDerWaerden_recurrence`, `bct_vanDerWaerden_sub_one_ge` | Standard Lean axioms |
| Theorem 2.9, Corollary 2.10 | `xBHP`, `two_le_xBHP`, `bhp_prime_gap_exists`, `kBHP`, `three_le_kBHP`, `exists_prime_sub_one_rpow_of_kBHP_le` | Standard + Baker–Harman–Pintz axiom |
| Theorem 2.11 | `vanDerWaerden_mono_of_two_le` | Standard Lean axioms |
| Section 3.1 | `separation_ineq`, `kZero`, `rZero`, `two_le_rZero`, `exists_prime_above_rZero` | Standard + Baker–Harman–Pintz axiom (`kZero`, `exists_prime_above_rZero`) |
| Section 3.2, Equations (3.1)–(3.2) | `bct_chain_iter`, `canonicalVanDerWaerden_chain_lower` | Standard Lean axioms |
| Sections 3.3–3.4 | `mainError`, `mainError_nonneg`, `mainError_isBigO`, `tendsto_mainError` | Standard Lean axioms |
| Theorem 1.1, Equation (1.1) | `main_theorem_explicit`, `main_theorem` | Standard + Baker–Harman–Pintz axiom |
| Corollary 1.2 | `resolution_erdos_problem_190` | Standard Lean axioms (via Bertrand's postulate; Formalization Note 1) |
| Section 4.1 | `fixed_r_erdos_lovasz_ratio_tendsto` | Standard Lean axioms |
| Section 4.2, Equation (4.1) | `rZeroRate`, `rZeroRate_le_opt`, `rZeroRate_opt`, `rZeroRate_eq_opt_iff` | Standard Lean axioms |
| Section 4.4 | `effective_main_theorem` | Standard + Baker–Harman–Pintz axiom |

## Related formalizations

- [https://github.com/jbaelaw/erdos190-lean](https://github.com/jbaelaw/erdos190-lean) — Independent Lean 4 formalization (Erdős Problem 190: every canonical N exceeds (Ck)^k for large k, and H(k)^{1/k}/k → ∞ under the existence hypothesis — a Lean 4 formalization of the qualitative statement of arXiv:2604.20588) of arXiv:2604.20588.
