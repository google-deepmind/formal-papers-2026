# Enormous Finite Numbers in Lean

> This formalization corresponds to the specific version recorded in [`formalization.yaml`](formalization.yaml). Any remarks here refer to this formalized version.

## Source & Attribution

- **Title:** *Enormous Finite Numbers in Lean*
- **Author:** Brian Mingus
- **Canonical DOI / Zenodo:** <https://doi.org/10.83249/s0ay-7c70> · <https://zenodo.org/records/25637764>
- **PDF:** <https://brianmingus.com/papers/enormous-finite-numbers.pdf>
- **alphaXiv:** <https://www.alphaxiv.org/abs/2612.enormous-finite-numbers-lean>
- **Hexagon:** <https://hexagonmath.org/2612.07388v1>
- **Prove2Me:** <https://prove2.me/missions/Enormous_Finite_Numbers_in_Lean>
- **Upstream Lean source:** <https://github.com/mingusb/enormous-numbers>
- **Source License:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/)
- **Package License:** [Apache License, Version 2.0](LICENSE)

## Main Results

All declarations live under `Papers.enormous_finite_numbers_lean` (nested by record namespace `Record104`–`Record107`):

| Module | Topic | Key Lean declarations |
| --- | --- | --- |
| [Number104.lean](Papers/enormous_finite_numbers_lean/Number104.lean) | Record 104: Canopy tree construction | `Record104.TreeColors.hundredFourthEntry` |
| [Examples104.lean](Papers/enormous_finite_numbers_lean/Examples104.lean) | Worked examples for Record 104 | `Record104.Canopy.Examples.finalForm`, `Record104.Canopy.Examples.orderMatters` |
| [Number105.lean](Papers/enormous_finite_numbers_lean/Number105.lean) | Record 105: Coagulation medium | `Record105.TreeColors.hundredFifthEntry` |
| [Number106.lean](Papers/enormous_finite_numbers_lean/Number106.lean) | Record 106: Finite universal dovetailer | `Record106.TreeColors.hundredSixthEntry` |
| [Watch106.lean](Papers/enormous_finite_numbers_lean/Watch106.lean) | Single-job first-halt scanner for Record 106 | `Record106.Dovetail.Watch.agrees`, `Record106.Dovetail.Watch.firstSpec` |
| [Number107.lean](Papers/enormous_finite_numbers_lean/Number107.lean) | Record 107: Return-law network definition | `Record107.TreeColors.hundredSeventhEntry` |
| [WalkProof107.lean](Papers/enormous_finite_numbers_lean/WalkProof107.lean) | Record 107 deck minimality and clock wire count | `Record107.ReturnLaw.optimum`, `Record107.ReturnLaw.oneQuestion`, `Record107.ReturnLaw.exactSupport`, `Record107.ReturnLaw.Clock.oneLayer`, `Record107.TreeColors.hundredSeventhMinimum` |
| [CoinTrees107.lean](Papers/enormous_finite_numbers_lean/CoinTrees107.lean) | Fair-coin decision-tree worst-case and mean optimality | `Record107.ReturnLaw.Fair.meanMinimum`, `Record107.ReturnLaw.Fair.identifies107`, `Record107.ReturnLaw.Fair.bestDepth` |
| [Examples107.lean](Papers/enormous_finite_numbers_lean/Examples107.lean) | Small fair-walk kernel verification examples | `Record107.ReturnLaw.Examples.empty`, `Record107.ReturnLaw.Examples.twoSteps`, `Record107.ReturnLaw.Examples.observations` |

## Formalization Notes

- Every module in this package uses only Lean core prelude (`Init`) semantics inside `module` files with zero Mathlib imports (`PaperLib` is referenced in `lakefile.toml` solely for repository CI linters and axiom auditing).
- In `Number107.lean`, universe-polymorphic network definitions (`prodGate`, `fnGate`, `feedGate`, `trio`, `row`, `unaryBasis`, `binaryBasis`, `group`) carry explicit `PUnit` universe-witness arguments instead of suppressing `linter.checkUnivs`, leaving every ground network value (`palette`, `first`, `hundredSeventhEntry`) definitionally unchanged.
- `WalkProof107.lean` and `CoinTrees107.lean` correspond to the standalone Record 107 `WalkProof107.lean` development split cleanly at `CoinTrees107` to keep every file well under the 1,500-line ceiling, and run cleanly within Lean's default heartbeat and recursion-depth limits without `set_option` overrides.
