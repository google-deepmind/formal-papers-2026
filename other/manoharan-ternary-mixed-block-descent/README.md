# Exact Descent for Short Mixed Blocks of a Ternary Collatz-Type Map

> [!NOTE]
> This formalization is of the December 14, 2026 preprint archived as
> [DOI 10.5281/zenodo.25213506](https://doi.org/10.5281/zenodo.25213506).
> The package metadata is in [formalization.yaml](formalization.yaml).

## Source & Attribution

Ilakkuvaselvi Manoharan, Independent Researcher, Naperville, Illinois, USA,
[ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416).
The source preprint is licensed [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The Lean formalization is contributed under Apache 2.0. OpenAI Codex assisted with
adapting and extending the paper's [pinned Lean companion](https://github.com/ilakkmanoharan/open-math-agents/tree/fad0eccc952f774cc26771a02fefdf80b4068ceb/research/tensor-geometry-ternary-eeed).

| Source section | Lean declarations in `Papers.manoharan_ternary_mixed_block_descent` |
| --- | --- |
| 1. The map and its expansion blocks | `step`, `prefix_affine`, `affine_of_realizes`, `endpoint_of_realizes`, `realizes_iff_dvd`, `existsUnique_residue`, `eq_of_common_residue` |
| 2. Sharp descent for three expansions | `three_expansion_rows_verified`, `three_expansion_rows_cover`, `three_expansion_endpoint_lift`, `three_expansions_descend_of_eighteen`, `three_expansions_descend_iff`, `three_expansions_exception` |
| 3. Other block lengths | `shorter_block_descends`, `longer_block_increases` |

## Formalization Notes

The expanding residues `1` and `2` are represented by `true` and `false`. The trailing contracting step is represented by the final residue test in `Realizes`. The power-scaled natural-number equations express the exact divisions as identities. The residue class theorem permits zero as the canonical representative, so the class has its usual representative even when the least positive seed is the modulus.

The congruence characterization, labeled residue uniqueness, table entries, and shorter and longer block comparisons extend the Lean coverage of the paper's original companion. For sharp descent the formal proof first gives the bound at seeds at least 18, then checks each seed below 18 by exact decidability. The paper verifies the same statement by lifting the eight rows. The seed 4 provides the exceptional case, and seed 46 provides a strictly descending case with the same number of expansion steps.

The package covers the finite arithmetic. The logarithmic leading-slope discussion and the separate rational-base termination question remain in the paper. Universal entry to the seven-cycle and occurrence of a descending block along an arbitrary orbit remain open. [SciLayer article](https://sci-layer.vercel.app/articles/ternary-mixed-block-descent) · [Left to Solve proposal](https://github.com/lefttosolve2/open-math-agents/pull/241198)
