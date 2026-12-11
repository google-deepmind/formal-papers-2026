# Stability Dichotomies for Boolean Constraint Satisfaction Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Paper** — Chunyang Wang and Yuichi Yoshida, *Stability Dichotomies for Boolean
  Constraint Satisfaction Problems*, [arXiv:2609.32357v1](https://arxiv.org/abs/2609.32357v1).
- **Licensing** — The manuscript uses the [arXiv nonexclusive distribution license](https://arxiv.org/licenses/nonexclusive-distrib/1.0/).
  Chunyang Wang contributes the Lean formalization under the Google CLA and [Apache-2.0](LICENSE).

## Main Results

Theorem 3.1, the stable-solvability dichotomy, is proved in
[`Main.lean`](Papers/arxiv_2609_32357/Main.lean) as
`Papers.arxiv_2609_32357.stableSolvabilityDichotomy`.
The finite-duality branch gives a deterministic solver with sensitivity at most the
language's maximum arity. The other branch gives a uniform linear lower bound for
all randomized exact solvers on satisfiable instances of unbounded sizes.

The Horn and dual-Horn upper bound is proved as `hornRetention_guarantees`
in [`HornStability.lean`](Papers/arxiv_2609_32357/HornStability.lean).
It verifies the paper's randomized retention algorithm, including an explicit
sensitivity bound of the maximum relation arity divided by the error tolerance.
The parity lower bound `parity_approximability_lower_bound` is proved using an explicit
hypothesis supplying the systematic locally testable code family.
[`ParityLower.lean`](Papers/arxiv_2609_32357/ParityLower.lean)

## Source correspondence

| Source | Lean modules and coverage |
| --- | --- |
| §2.1, Boolean CSPs | `CSP`, `Sensitivity`: relations, repeated scope variables, multiset instances, satisfaction, violation counts, and exact and approximate algorithms. |
| §2.2.1, finite duality | `CSP`, `ExactUpper`, `Links`: Definitions 2.4–2.5 and the Boolean finite-duality criterion. |
| §2.2.2, local consistency | `LocalConsistency`, `HornWidth`, `BijunctiveWidth`: local strategies and bounded width for finite-duality, Horn, dual-Horn, and bijunctive languages. |
| §2.2.3, pp definitions | `PrimitivePositive`: pp semantics, equality elimination for irredundant relations, and replacement constraint semantics. |
| §2.3, average sensitivity | `Sensitivity`: unnormalized Hamming transportation cost, attained optimal couplings, support separation, and averaging over all occurrences. |
| §3.1, solving upper bound | `ExactUpper`, `StableUpper`, `ExactExamples`: constant and pin assignments, one-deletion Hamming bounds, and examples for both structural cases. |
| §3.2, solving lower bound | `Incidence`, `Links`, `LayerSeparation`, `Averaging`, `Main`: disagreement paths, products of links and squares, and the linear lower bound. |
| §4.1, Horn and dual-Horn | `Horn`, `Retention`, `HornStability`: extremal solutions, integrated retention influences, and the randomized algorithm with its approximation and sensitivity guarantees. |
| §4.1, finite-duality special case | `Approximation`, `FiniteDualityApproximation`: the stable-approximability upper bound for languages with finite duality. |
| §4.2.2, implication graph | `Implication`: parallel implication arcs, truth preservation along paths, and infeasibility of reaching both signs. |
| §4.3.1, transfer ingredients | `PrimitivePositive`, `LawTransfer`: replacement constraints, Hamming contraction under restriction, and convexity of Wasserstein distance for finite mixtures. |
| §4.3.2, parity lower bound | `Parity`, `ParitySensitivity`, `ParityDecoding`, `ParityLower`: parity tests and gadgets, common deletions for neighboring messages, nearest-codeword bounds, and the resulting lower bound conditional on the code family. |

All module names in the table are under `Papers.arxiv_2609_32357`.

## Formalization Notes

- An instance's variable type is finite. The induced subinstance used for finite duality
  keeps the original ambient type and filters the constraints to the indicated variables.
  Satisfiability is unchanged because assignments on the induced variables extend to the
  remaining variables.
- Output laws use TauCeti's Wasserstein space over Mathlib's Hamming metric. Occurrence
  multiplicities count in the sensitivity denominator and in the sum over deletions.
  The empty-instance case has sensitivity zero.
- The Horn algorithm integrates the conditional probability of each retained subset
  over the uniform threshold interval. A multiset powerset keeps distinct choices of
  retained occurrences even when the resulting subinstances coincide.
- The exact lower bound counts disagreements by cutting between layers in a minimal
  unsatisfiable subinstance of the link construction. Using three equal blocks of links
  yields hard sizes divisible by twelve, which suffices for the unbounded-set conclusion.
  The incidence-path lemma is also proved independently.
- The stable-approximability dichotomy (Theorem 4.1) remains open in this package.
  The full randomized bijunctive upper bound, the stochastic pp transfer, and the
  converse in the bounded-width criterion remain to be formalized. The parity lower
  bound takes the cited code-family existence as a hypothesis.
- The proofs use classical choice for finite witnesses, extremal assignments, and
  optimizers.

## Build

```sh
lake exe cache get
lake build --no-ansi -q
```
