# Finite parity precision and a fixed-residue quotient obstruction for shortcut Collatz

> [!NOTE]
> This formalization is of version 1 of the December 16, 2026 SciLayer preprint.
> The source revision and package metadata are recorded in [formalization.yaml](formalization.yaml).

## Source & Attribution

Ilakkuvaselvi Manoharan, Independent Researcher, Naperville, Illinois, USA,
[ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416).
The source is licensed [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
OpenAI Codex assisted with the Lean port and verification. [SciLayer paper](https://sci-layer.vercel.app/articles/collatz-finite-parity-precision-quotient-obstruction) · [Pinned source manuscript](https://github.com/ilakkmanoharan/SciLayer/blob/4c6ca97a28369c08eda15646b12806f78b29553b/content/articles/collatz-finite-parity-precision-quotient-obstruction/manuscript.md) · [Earlier Lean evidence](https://github.com/lefttosolve2/open-math-agents/pull/303804)

The source credits Terras and Lagarias for the classical parity-residue coding.
The strict-descent implication uses the strong induction argument from the source.
[Terras](https://doi.org/10.4064/aa-30-3-241-252) · [Lagarias](https://doi.org/10.2307/2322189) · [Related finite parity-word formalization](https://github.com/google-deepmind/formal-papers-2026/pull/57)

| Source | Lean declarations |
| --- | --- |
| §1, Theorem 1 | `finiteParityPrecision` |
| §2, Theorem 2 | `fixedPowerTwoObstruction`, `noFixedPowerTwoFactor` |
| §3, Theorem 3 and Collatz specialization | `reachesTargetOfStrictDescent`, `shortcutReachesOneOfStrictDescent` |

## Formalization Notes

For Theorem 1 the port proves the forward one-step parity and residue implication
directly by writing both starts as a common residue plus even multiples. Iteration
gives the stated prefix bound. The source obtains the same result from the earlier
parity-residue equivalence. The fixed-modulus witness uses positive starts as in
the source. For Theorem 3, strict descent from every positive start outside the
target remains an explicit premise. Universal Collatz convergence remains open.
The Lean witness and quotient obstruction use `Classical.choice`, as recorded in
the [kernel report](AXIOMS.txt).

Run `lake build` in the standalone package to check its declarations and examples.
