# Formalization of `circle-search`

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml) (`hexagon:2612.05288v1`). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Source paper:** Samuil Petkov, *Why Thirds Cost More Than Quarters in Search on a Circle*, Hexagon `2612.05288v1` (21 December 2026), <https://hexagonmath.org/2612.05288v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/circle-search/tree/c328901d24a212e05a3e06dbf5cebd93ecfb167e> (author-contributed Lean 4 formalization licensed under [Apache-2.0](LICENSE) in this Formal Papers package).
- **Changes made in this port:** Upgraded from Lean 4 `v4.31.0` to Lean 4 `v4.37.0` and the `PaperLib` module layout under `Papers.circle_search`, removed all `set_option` directives (`autoImplicit`, `relaxedAutoImplicit`, `maxHeartbeats`), split files exceeding 1,500 lines (`CircleSearch`, `CircleMultiRound`, `CircleMultiWidth`, `RotationRanks`, `RotationSearch`, `RotationCrossover`), formatted long lines and docstrings for `mathlibStandardSet` and `runLinter`, and excluded raw manuscripts and replay logs.

## Main Results & Section Map

All declaration names below are relative to `Papers.circle_search`.

| Paper section / result | Formalized declarations | Modules |
| --- | --- | --- |
| §2, Paired-cover incidence inequality & exact two-round polygon bounds (216-gon: cost 20 for width 54 vs. 23 for width 72) | `PairedCover.*`, `CircleSearch.two_round_exact_polygon_lb`, `CircleSearch.lower_bound_216_54`, `CircleSearch.lower_bound_216_72`, `CircleSearch.buildTwoRound_injective` | [PairedCover](Papers/circle_search/PairedCover.lean), [CircleSearch1](Papers/circle_search/CircleSearch1.lean), [CircleSearch](Papers/circle_search/CircleSearch.lean) |
| §2–3, Multi-round ordered batch capacity, `r`-round polygon bounds, and multi-width rational-arc asymptotics | `BatchCapacity.*`, `CircleMultiRound.multi_round_exact_polygon_lb`, `CircleMultiRound.multi_round_exact_polygon_ub`, `CircleMultiRound.polygon_asymptotic_poly`, `CircleMultiWidth.multi_width_asymptotic` | [BatchCapacity](Papers/circle_search/BatchCapacity.lean), [CircleMultiRound1](Papers/circle_search/CircleMultiRound1.lean), [CircleMultiRound](Papers/circle_search/CircleMultiRound.lean), [CircleMultiWidth1](Papers/circle_search/CircleMultiWidth1.lean), [CircleMultiWidth](Papers/circle_search/CircleMultiWidth.lean) |
| §4, Irrational rotation cells, cyclic rank arcs, word-recovery and transcript-separation cost models, finite projected lower bounds, and rounded-grid upper bounds | `RotationRanks.*`, `RotationCost.*`, `RotationProjectedBounds.*`, `RotationGrid.*`, `RotationEstimates.*`, `RotationSearch.*` | [RotationRanks1](Papers/circle_search/RotationRanks1.lean), [RotationRanks](Papers/circle_search/RotationRanks.lean), [RotationCost](Papers/circle_search/RotationCost.lean), [RotationProjectedBounds](Papers/circle_search/RotationProjectedBounds.lean), [RotationGrid](Papers/circle_search/RotationGrid.lean), [RotationEstimates](Papers/circle_search/RotationEstimates.lean), [RotationSearch1](Papers/circle_search/RotationSearch1.lean), [RotationSearch](Papers/circle_search/RotationSearch.lean) |
| §4.1–4.2, Fixed-slope limit (3), near-rational limit (4), and detuning crossover transition law (10) in both models | `RotationLimit.*`, `RotationRationalLimit.*`, `RotationLimits.tendsto_rotationCost_div_rpow_fixed`, `RotationLimits.tendsto_rotationCost_div_rpow_rational`, `RotationLimits.tendsto_rotationCost_div_rpow_detuning`, `RotationLimits.detuningMin_two_small`, `RotationLimits.detuningMin_two_mid`, `RotationCrossover.rotCost_crossover_limit_sInf` | [RotationLimit](Papers/circle_search/RotationLimit.lean), [RotationRationalLimit](Papers/circle_search/RotationRationalLimit.lean), [RotationLimits](Papers/circle_search/RotationLimits.lean), [RotationCrossover1](Papers/circle_search/RotationCrossover1.lean), [RotationCrossover](Papers/circle_search/RotationCrossover.lean) |

## Formalization Notes

- **Two-round second batch size:** The two-round lower bound models a fixed second-batch size; shorter branches can be padded with repeated tests without changing correctness or worst-case cost.
- **Word-recovery vs. transcript-separation models:** Both the leaf-labeling model (`RotationCost` / `RotationLimits`) and the transcript-separation model (`RotationSearch` / `RotationCrossover`) are formalized end-to-end through the crossover law; the equivalence between the two tree representations is explained in the paper rather than formalized as a separate translation theorem.
- **Finite numerical checks:** The 110 Farey-chamber checks and large polygon sweeps in the companion repository are Python computations outside Lean and do not enter any Lean theorem hypotheses.
