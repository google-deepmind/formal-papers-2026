# Imitating Randomness with Pseudorandomness: A Restricted Analogue of P versus NP

> This formalization corresponds to the specific version recorded in [`formalization.yaml`](formalization.yaml). Any remarks here refer to this formalized version.

## Source & Attribution

- **Title:** *Imitating Randomness with Pseudorandomness: A Restricted Analogue of P versus NP*
- **Author:** Brian Mingus (Cognatory, LLC)
- **Canonical DOI / Zenodo:** <https://doi.org/10.83249/r092-9a92> · <https://zenodo.org/records/25637765>
- **PDF:** <https://brianmingus.com/papers/imitating-randomness.pdf>
- **alphaXiv:** <https://www.alphaxiv.org/abs/2612.pseudorandomness-adaptive-branching-programs>
- **Hexagon:** <https://hexagonmath.org/2612.07634v1>
- **Upstream Lean source:** <https://github.com/mingusb/imitating-randomness>
- **Source License:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/)
- **Package License:** [Apache License, Version 2.0](LICENSE)

## Main Results

All declarations live under `Papers.imitating_randomness` in [BinaryStretch.lean](Papers/imitating_randomness/BinaryStretch.lean).

| Paper section | Description | Lean declaration |
| --- | --- | --- |
| §1–§2 | Elementary prelude specification (`BinaryStretch`) | `Challenge.BinaryStretch` |
| §2, §6 | `PaperLib.DecisionBranchingProgram` formulation (`PaperStretch`) | `Standard.PaperStretch` |
| §3–§4 | Finite block-length distinguishing bound | `Standard.at_length` |
| §5, Theorem 1 | All sufficiently large seed lengths (`PaperStretch`) | `Standard.paper_stretch` |
| §2, §6 | Equivalence between elementary and `PaperLib` formulations | `Standard.equivalence` |
| §2, Theorem 1 | Elementary prelude theorem (`BinaryStretch`) | `Extension.binary_stretch` |

## Formalization Notes

- `Challenge` defines the bit-level branching program and polynomial-product generator (`Challenge.extend`) using only Lean prelude types (`BitVec`, `Nat`, `Int`, `List`). A local instance priority selects standard `Nat` power and zero instances matching the standalone formulation.
- `Standard` gives an independent formulation using `PaperLib.DecisionBranchingProgram` and proves two-way simulation (`Standard.original_test`, `Standard.library_test`, `Standard.equivalence`), so `Extension.binary_stretch` follows from `Standard.paper_stretch`.
- Written applications and reductions in Sections 7–13 (including the affine blocking-set proposition in Section 8.2) are not included in this package; the formalization covers Theorem 1 (Sections 1–5) and the equivalence between the two test models.
