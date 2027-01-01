# Formalization of `hec-ladder-facets`

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml) (`hexagon:2612.05294v1`). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Source paper:** Samuil Petkov, *Two Ladder Families of Facets of the Holographic Entropy Cone*, Hexagon `2612.05294v1` (21 December 2026), <https://hexagonmath.org/2612.05294v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Originating inequalities:** The two `K_{2,4}` ladder families are due to Kanishka Dayawansa (<https://hexagonmath.org/2612.01909v1>).
- **Companion repository:** <https://github.com/SamPetkov/hec-ladder-facets/tree/f0c88645a68632d08205919476f2792d7a343a85> (author-contributed Lean 4 formalization licensed under [Apache-2.0](LICENSE) in this Formal Papers package).
- **Changes made in this port:** Upgraded from Lean 4 `v4.36.0` to Lean 4 `v4.37.0` and the `PaperLib` module layout under `Papers.hec_ladder_facets`, split `MinCut`, `StarBasis`, `Family2Ladder`, and `Family3Ladder` into files of at most 1,500 lines, camelCased underscored definition names, added docstrings for `runLinter`, and excluded raw manuscripts and audit wrappers. All kernel checks use `decide` (zero `native_decide`).

## Main Results & Section Map

All declaration names below are relative to `Papers.hec_ladder_facets.HECK24`.

| Paper section / result | Formalized declarations | Module |
| --- | --- | --- |
| §2, Contraction maps, ordered weight monoids (`Nat`, `Int`, `RatWeight`), minimum-cut entropy, and transducer soundness | `OrderedWeightMonoid`, `RatWeight`, `minCutEntropy`, `transducer_minCut_ineq` | [Contraction](Papers/hec_ladder_facets/Contraction.lean), [MinCut1](Papers/hec_ladder_facets/MinCut1.lean), [MinCut](Papers/hec_ladder_facets/MinCut.lean) |
| §3, Weighted star graphs, Walsh–Hadamard even-parity basis, flower expansions, base `G₁` reduction, `K_{2,4}` metric steps, and common ladder lemmas | `StarGraph`, `evalPhys`, `l1_composition_splits`, `stepK24Of2`, `stepK24Of3` | [StarBasis1](Papers/hec_ladder_facets/StarBasis1.lean), [StarBasis2](Papers/hec_ladder_facets/StarBasis2.lean), [StarBasis](Papers/hec_ladder_facets/StarBasis.lean), [BaseG1](Papers/hec_ladder_facets/BaseG1.lean), [K24Metric](Papers/hec_ladder_facets/K24Metric.lean), [LadderCommon](Papers/hec_ladder_facets/LadderCommon.lean) |
| §2–3 & §5, Two-ladder family: rational validity, primitivity, hyperplane uniqueness on saturating stars, indecomposability, and tripartite identity | `family2_valid_rat`, `family2_hyperplane_unique`, `family2_tripartite_form` | [Family2Ladder1](Papers/hec_ladder_facets/Family2Ladder1.lean)–[Family2Ladder](Papers/hec_ladder_facets/Family2Ladder.lean) |
| §2–3, Three-ladder family: rational validity, primitivity, hyperplane uniqueness on saturating stars, and indecomposability | `family3_valid_rat`, `family3_hyperplane_unique` | [Family3Ladder1](Papers/hec_ladder_facets/Family3Ladder1.lean)–[Family3Ladder](Papers/hec_ladder_facets/Family3Ladder.lean) |
| §4 & Theorem 1–2, Coincidence for `N ≤ 8`, separation for all `N ≥ 9`, and unified all-`N` facet theorem | `k24_2ladder_ne_3ladder`, `k24_both_families_all_n_facets` | [Separation](Papers/hec_ladder_facets/Separation.lean), [Main](Papers/hec_ladder_facets/Main.lean) |

## Formalization Notes

- **Weight domain (Theorem 1, §2.1):** Lean verifies inequality validity over arbitrary `OrderedWeightMonoid W`, specialized in `family2_valid_rat` and `family3_valid_rat` to nonnegative rational edge weights (`RatWeight`); continuity to real edge weights is given in the paper.
- **Hyperplane uniqueness vs. real rank (Theorem 1 & Proposition 3, §3.4):** `family2_hyperplane_unique` and `family3_hyperplane_unique` prove uniqueness up to integer scaling for integer functionals vanishing on the empty set and on saturating weighted stars (allowing zero-weight arms); passage to real rank by clearing denominators is in the paper.
- **Positive integer vs. real multipliers (Theorem 2, §4):** `k24_2ladder_ne_3ladder` excludes symmetry equivalence under all label permutations and positive integer rescalings; rationality of a positive real proportionality factor between nonzero integer vectors is noted in the paper.
