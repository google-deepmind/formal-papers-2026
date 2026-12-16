# Finite Parity Words and Exact Descent Tests for Shortcut Collatz

> [!NOTE]
> This formalization is of version 1 of the December 15, 2026 preprint archived as
> [DOI 10.5281/zenodo.25266004](https://doi.org/10.5281/zenodo.25266004).
> The package metadata is in [formalization.yaml](formalization.yaml).

## Source & Attribution

Ilakkuvaselvi Manoharan, Independent Researcher, Naperville, Illinois, USA,
[ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416).
The source is licensed [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
OpenAI Codex assisted with adapting the author's pinned Lean companion to the
Formal Papers package and writing the residue-interval corollary in Lean.
[SciLayer paper](https://sci-layer.vercel.app/articles/finite-parity-words-collatz-descent) · [alphaXiv AI Track](https://www.alphaxiv.org/abs/2612.finite-parity-words-collatz-descent) · [Pinned companion and axiom report](https://github.com/ilakkmanoharan/open-math-agents/tree/2fe4a90855e8cc1564063cd1638a77f70adcaa50/research/tensor-geometry-finite-parity-words)

The classical finite parity encoding is due to Terras and Everett. [Terras](https://doi.org/10.4064/aa-30-3-241-252) · [Everett](https://doi.org/10.1016/0001-8708(77)90087-1)

| Source section | Declarations in `Papers.manoharan_finite_parity_words_collatz` |
| --- | --- |
| 1. Parity words and affine arithmetic | `shortcutCollatz`, `iterate_pos`, `parityWord_append`, `parityWord_prefix`, `AffineBlock.comp_assoc`, `toAffineBlock_append`, `affineCorrection_append_bit`, `iterate_eq_affine_word` |
| 2. Residue classes and the next parity | `parityWord_lift`, `iterate_lift`, `next_parity_flip`, `parity_eq_iff_modEq`, `unique_parity_residue`, `parityResidueEquiv` |
| 3. Descent and finite survival | `descent_iff_affine_inequality`, `descent_threshold`, `noncontracting_word_no_descent`, `survivorSet_nested`, `survives_iff_all_prefix_inequalities`, `survives_iff_contracting_thresholds` |
| 3. Survivor interval corollary and example | `survivalUpper`, `survivalUpper_eq_top_of_no_contracting`, `survives_in_residue_interval`, and the two-step examples at seeds 5 and 3 |

## Formalization Notes

The endpoint equation uses cleared denominators, and the strict descent test
uses an integer margin to preserve the negative case. The finite interval uses
the infimum in `WithTop ℤ` of the prefix bounds. A noncontracting prefix contributes
`⊤`, so it imposes no bound. The source's word `10` produces a descent from 5 in
two steps. Seed 3 realizes `11` and survives its first two steps.

The original companion uses `Equiv.ofBijective` for the noncomputable packaging
of a constructive canonical residue. The scope is finite. Universal survivor
exhaustion and the positive-integer Collatz conjecture remain open.

## Verification

Run `lake build` with the pinned Lean toolchain and dependency manifest. The
[declaration-level axiom report](AXIOMS.txt) covers the affine and residue
claims, the descent and survival tests, and the residue-interval corollary.
