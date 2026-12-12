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

Theorem 4.1(i) proves the logarithmic sensitivity bound for approximating every
bounded-width language. Theorem 4.1(ii) is checked assuming Lemma 4.14, the
existence of the systematic, bounded-degree locally testable codes used in the
paper. The statement `stableApproximabilityDichotomy` combines the two directions
with this hypothesis explicit. [`StableApproximability.lean`](Papers/arxiv_2609_32357/StableApproximability.lean)

Theorem 4.3 verifies the Horn and dual-Horn retention algorithm with sensitivity
at most the maximum relation arity divided by the error tolerance.
Theorem 4.9 verifies the two-threshold bijunctive algorithm with an explicit
logarithmic sensitivity bound. [`HornStability.lean`](Papers/arxiv_2609_32357/HornStability.lean),
[`BijunctiveSensitivity.lean`](Papers/arxiv_2609_32357/BijunctiveSensitivity.lean)

## Source correspondence

| Source | Lean modules and coverage |
| --- | --- |
| §§2.1–2.2, Boolean CSPs and their relation classes | `CSP`, `Sensitivity`, `Approximation`, `RelationClasses`, `Schaefer`: satisfaction, approximation, syntactic relation classes, and the decision-problem dichotomy. |
| §2.2.1, finite duality | `CSP`, `ExactUpper`, `Links`: finite duality, essential polarity, and the Boolean finite-duality criterion. |
| §2.2.2, local consistency | `LocalConsistency`, `HornWidth`, `BijunctiveWidth`, `ParityWidth`, `PPWidthTransfer`, `StableApproximabilityLower`: local strategies and both directions of the Boolean bounded-width criterion. |
| §2.2.3, pp definitions | `PrimitivePositive`, `AffineExpressibility`: pp semantics, affine expressibility outside bounded width, and equality elimination. |
| §2.3, average sensitivity | `Sensitivity`: unnormalized Hamming transportation cost, attained optimal couplings, support separation, and averaging over all occurrences. |
| §3.1, solving upper bound | `ExactUpper`, `StableUpper`, `ExactExamples`: constant and pin assignments, one-deletion Hamming bounds, and examples for both structural cases. |
| §3.2, solving lower bound | `Incidence`, `Links`, `HardInstance`, `LayerSeparation`, `Averaging`, `Main`: disagreement paths, products of links and squares, minimal instances with large diameter, and the linear lower bound. |
| §4.1, Horn and dual-Horn | `Horn`, `Retention`, `HornStability`: extremal solutions, integrated retention influences, and the randomized algorithm with its approximation and sensitivity guarantees. |
| §4.1, finite-duality special case | `Approximation`, `FiniteDualityApproximation`: the stable-approximability upper bound for languages with finite duality. |
| §4.2.1 and Figure 1, exponential shifts for 2-coloring | `ExponentialShifts`, `TwoColoringGeometry`, `TwoColoringStability`, `TwoColoringDeletion`: gap estimate, clustered assignment, and both guarantees. |
| §4.2.2 and Figure 2, bijunctive approximation | `Implication`, `BijunctiveScores`, `BijunctiveApproximation`, `BijunctiveSensitivity`, `NestedRetentionLaw`, `NestedRetentionAveraging`: implication arcs, feasible roots, the sampling law, and both guarantees. |
| §4.3.1, stochastic pp transfer | `PPTransferGadget`, `PPTransferIndex`, `PPTransferSampling`, `PPTransfer`, `PPTransferLower`, `ParityTransfer`: random auxiliary blocks, independent retention of gadget constraints, and the lower-bound transfer. |
| §4.3.2, parity lower bound | `LocallyTestableCode`, `LTCNeighborDistance`, `Parity`, `ParitySensitivity`, `ParityDecoding`, `ParityLower`: testing and induced instances, Wasserstein distance for neighboring messages, and the parity lower bound conditional on the code family. |
| §4.3.2, construction of the code family | `SystematicCoordinates`, `LinearTestNormalization`, `TernaryLTCConversion`, `LTCFamily`: a checked reduction from a bounded-degree binary linear code family to the systematic ternary family in Lemma 4.14. |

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
- The bijunctive proof bounds changes in the feasible roots by telescoping the
  expected harmonic number of the positive-score roots. The resulting sensitivity
  bound is uniform in the error tolerance and instance size.
- `HasSystematicParityLTCFamily` states the existence claim of Lemma 4.14. The
  parity lower bound and Theorem 4.1(ii) take it as a hypothesis. The codeword set
  is linear because positive soundness makes it exactly the kernel of the
  homogeneous parity checks.
- The proofs use classical choice for finite witnesses, extremal assignments, and
  optimizers.

## Build

```sh
lake exe cache get
lake build --no-ansi -q
```
