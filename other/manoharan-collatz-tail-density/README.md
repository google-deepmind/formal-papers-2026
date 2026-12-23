# An Odd-Density Criterion for Collatz Convergence

> This formalization is of the [version 1 preprint](https://sci-layer.vercel.app/articles/collatz-tail-density-equivalence); see [formalization.yaml](formalization.yaml).

Ilakkuvaselvi Manoharan, Independent Researcher. ORCID: 0009-0008-8073-5416.

## Source and attribution
[Source paper](https://sci-layer.vercel.app/articles/collatz-tail-density-equivalence) · [Pinned original Lean development](https://github.com/ilakkmanoharan/SciLayer/tree/4f5ebb26a080268e36b6db9452ce1a11902c4c11/content/articles/collatz-tail-density-equivalence) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
OpenAI Codex assisted the manuscript, original Lean development and this port.

## Results
- Section 1: `DensitySlack` and `densitySlack_iff_hits_one` state that a positive integer reaches 1 if and only if its shortcut-odd prefix counts satisfy the fixed positive rational-margin condition below 17/27.
- Section 2: `product_above_cutoff`, `densitySlack_hits_cutoff`, and `small_seed_hits_one` establish the two pieces of the proof, including a finite exact table for 1 through 255.
- Section 3: `shortcut_prefix`, `densitySlack_pays`, and `residue27_residual` translate the criterion to an ordinary-step parity-debt witness; `residue27_q9_densitySlack` checks a concrete tail.

## Formalization Notes
This formalizes the integer rational-margin predicate, not a separate Real-valued liminf translation. The equivalence is not a proof that every positive seed reaches 1; the universal density assertion and universal residue-27 debt assertion remain open. The Lean 4.36.0 build, linter, module-system, source-option and axiom audits passed for this port; see [AXIOMS.txt](AXIOMS.txt).

