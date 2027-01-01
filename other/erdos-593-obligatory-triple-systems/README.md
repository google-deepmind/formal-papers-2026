# Formalization of `erdos-593-obligatory-triple-systems`

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml) (`hexagon:2611.00563v1`). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Source paper:** Samuil Petkov, *Obligatory Triple Systems: An Alternative Proof and Lean Verification*, Hexagon `2611.00563v1` (2026), <https://hexagonmath.org/2611.00563v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Scholarly attribution:** Eric Li's preprint *A Resolution of Erdős Problems 593 and 1177: Obligatory Triple Systems and Exact Spectra* (<https://arxiv.org/abs/2606.24882>) gave the first publicly posted complete proof of Erdős Problem 593 and introduced the complete-rank one-apex sequence lift and exact bridge-trace framework. This formalization verifies the alternative implementation in Petkov's repository while crediting Li for the shared architecture.
- **Companion repository:** <https://github.com/SamPetkov/Erdos593-formalization/tree/f4b4f91128d1ba8d65daf3f92fc3a03e5355cad5> (author-contributed Lean 4 formalization licensed under [Apache-2.0](LICENSE) in this Formal Papers package).
- **Changes made in this port:** Upgraded from Lean 4 `v4.35.0` to Lean 4 `v4.37.0` and the `PaperLib` module layout under `Papers.erdos_593_obligatory_triple_systems`, removed the two `set_option linter.unusedSectionVars` directives and umbrella/comparator wrapper files (`Erdos593.lean`, `Challenge.lean`, `Solution.lean`), camelCased underscored definition names, and wrapped long lines for `mathlibStandardSet` and `runLinter`.

## Main Results & Section Map

All declaration names below are relative to `Papers.erdos_593_obligatory_triple_systems.Erdos593`.

| Component / proof layer | Key declarations | Modules |
| --- | --- | --- |
| Graph bridges, components, quotient forest, and bipartiteness via even cycles | `bridgeQuotient`, `bridgeQuotient_isAcyclic`, `two_colorable_iff_every_cycle_even` | `Graph/*.lean` |
| Triple systems, isolated-vertex reduction, Levi graph, linearity, private-vertex expansion, and constructive class | `TripleSystem`, `isolatedReduction`, `Intrinsic`, `Constructible`, `Constructible.intrinsic` | `TripleSystem/Basic.lean`, `TripleSystem/IsolatedReduction.lean`, `TripleSystem/Constructible*.lean` |
| Bridge-block decomposition, running-intersection reconstruction, and positive obligatoriness closure | `BridgeBlock.*`, `RunningEdgeAssembly`, `ConstructiblePositiveObligatory` | `TripleSystem/BridgeBlock*.lean`, `TripleSystem/ObligatoryOnePointAmalgamation.lean`, `TripleSystem/ConstructiblePositiveObligatory.lean` |
| Nonlinear obstruction via Erdős–Rado triangle host | `TriangleHostRamseyUnconditional` | `TripleSystem/ErdosRado/*.lean`, `TripleSystem/TriangleHostRamseyUnconditional.lean` |
| Missing-bridge obstruction via complete-rank one-apex sequence lift and trace forest decomposition | `SequenceLift*`, `SequenceLiftMissingBridgeUnconditional` | `TripleSystem/SequenceLift*.lean` |
| Odd-Berge-cycle obstruction via explicit shift-graph high-odd-girth host | `ShiftGraphBergeObstruction` | `TripleSystem/ShiftGraph*.lean` |
| Complete intrinsic & constructive finite classification theorems | `TripleSystem.isObligatory_iff_isolatedReduction_intrinsic`, `TripleSystem.isObligatory_iff_constructible_isolatedReduction` | [ObligatoryClassification](Papers/erdos_593_obligatory_triple_systems/TripleSystem/ObligatoryClassification.lean) |

## Formalization Notes

- **Explicit shift-graph host:** While the written manuscript cites the classical Erdős–Hajnal high-odd-girth theorem directly, the Lean development formalizes an explicit shift-graph realization (`ShiftGraphBergeObstruction`) so no external axiom is required.
- **Comparator stubs omitted:** `Challenge.lean` (a Mathlib-only template containing `sorry` stubs for external Comparator checks) and `Solution.lean` are omitted from this package; all 170 library modules under `Papers/erdos_593_obligatory_triple_systems/` compile with zero `sorry` and standard Lean axioms only.
