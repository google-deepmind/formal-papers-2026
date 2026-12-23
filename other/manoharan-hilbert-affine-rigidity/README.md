# Affine Rigidity and Survivor Exclusions for the Hilbert Collatz-Type Map

> This partial formalization is of the [SciLayer preprint](https://sci-layer.vercel.app/articles/hilbert-affine-rigidity); see [formalization.yaml](formalization.yaml).

Ilakkuvaselvi Manoharan. ORCID: 0009-0008-8073-5416.

## Source and attribution
[Preprint](https://sci-layer.vercel.app/articles/hilbert-affine-rigidity) · [Pinned original Lean source](https://github.com/ilakkmanoharan/open-math-agents/blob/91fb95b061ebf385d38da18c8a995c7cffe616c1/research/hilbert-cycle-residue-evidence/hilbert-density-arithmetic.lean) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
OpenAI Codex assisted the manuscript, proof development and this port.

## Formalization Notes
Section 1: the Hilbert step and normalized fixed-seven return arithmetic.
Section 2: finite constant-digit divisibility and the two-distinct-digit affine-rigidity lemma.
Section 3: finite midpoint propagation, nonzero three-shift coefficient and four-start gap divisibility.
Section 4: exact finite seven-transition certificate, original seed lower bound, pair-gap and filter lemmas.
Section 5: the previous Lean 4.33.1 audit records 33 checked dependencies.

This package intentionally does **not** assert that the paper-level infinite-orbit asymptotic and exponential subset-sum deductions are fully formalized. It does not establish existence/nonexistence of an individual infinite fixed-seven survivor or universal cycle entry. The Lean 4.36.0 build, linter, module-system, source-option and axiom audits passed for this port; see [AXIOMS.txt](AXIOMS.txt).
