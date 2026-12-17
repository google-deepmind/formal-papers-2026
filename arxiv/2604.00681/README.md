# Weak-Strong Uniqueness for Second-Order Mean-Field Games

Lean 4 formalization of *Weak-Strong Uniqueness for Second-Order Mean-Field Games* by Rita Ferreira, Diogo A. Gomes, and Bashayer H. Majrashi ([`arXiv:2604.00681v2`](https://arxiv.org/abs/2604.00681)).

## Main Results

### Stationary and Evolutionary Weak-Strong Uniqueness (Sections 1–4)

| Source Item | Lean Declaration | Module |
| --- | --- | --- |
| Problem 1 | `StationaryProblem` | [`StationaryAssumptions.lean`](Papers/arxiv_2604_00681/StationaryAssumptions.lean#L346) |
| Definition 1.3 | `IsStationaryStrongSol` | [`StationaryAssumptions.lean`](Papers/arxiv_2604_00681/StationaryAssumptions.lean#L484) |
| Definition 1.4 | `IsStationaryWeakSol` | [`StationaryAssumptions.lean`](Papers/arxiv_2604_00681/StationaryAssumptions.lean#L500) |
| Problem 2 | `EvolutionaryProblem` | [`EvolutionaryAssumptions.lean`](Papers/arxiv_2604_00681/EvolutionaryAssumptions.lean#L49) |
| Definition 1.7 | `IsEvolutionaryStrongSol` | [`EvolutionaryAssumptions.lean`](Papers/arxiv_2604_00681/EvolutionaryAssumptions.lean#L81) |
| Definition 1.8 | `IsEvolutionaryWeakSol` | [`EvolutionaryAssumptions.lean`](Papers/arxiv_2604_00681/EvolutionaryAssumptions.lean#L103) |
| Assumptions 1–7 (`2.1`, `2.2`, `2.4`, `2.10`, `2.9`, `2.12`, `2.13`) | `Assump2_1`, `Assump2_2`, `StatAssump24`, `StatAssump210`, `StatAssump210V2`, `Assump29`, `StatAssump212`, `StatAssump213` | [`StationaryAssumptions.lean`](Papers/arxiv_2604_00681/StationaryAssumptions.lean#L644-L806) |
| Evolutionary Assumptions (`2.2`, `2.4`, `2.10`, `2.12`, `2.13`) | `EvolAssump2_2`, `EvolAssump24`, `EvolAssump210`, `EvolAssump210V2`, `EvolAssump212`, `EvolAssump213` | [`EvolutionaryAssumptions.lean`](Papers/arxiv_2604_00681/EvolutionaryAssumptions.lean#L122-L307) |
| Assumption 4 equivalence (`v2`) | `statAssump210_iff_v2`, `evolAssump210_iff_v2` | [`StationaryAssumptions.lean`](Papers/arxiv_2604_00681/StationaryAssumptions.lean#L744), [`EvolutionaryAssumptions.lean`](Papers/arxiv_2604_00681/EvolutionaryAssumptions.lean#L258) |
| Lemma 2.6 | `lemma_2_6_adapted_mollification_cancel` | [`AdaptedMollifiers.lean`](Papers/arxiv_2604_00681/AdaptedMollifiers.lean#L623) |
| Theorem 1.9 | `theorem_1_9_stationary_weak_strong_uniqueness` | [`StationaryUniqueness.lean`](Papers/arxiv_2604_00681/StationaryUniqueness.lean#L60) |
| Theorem 1.9 (`v2` formulation) | `theorem_1_9_stationary_weak_strong_uniqueness_v2` | [`StationaryUniqueness.lean`](Papers/arxiv_2604_00681/StationaryUniqueness.lean#L510) |
| Theorem 1.10 | `theorem_1_10_evolutionary_weak_strong_uniqueness` | [`EvolutionaryUniqueness.lean`](Papers/arxiv_2604_00681/EvolutionaryUniqueness.lean#L94) |
| Theorem 1.10 (`v2` formulation) | `theorem_1_10_evolutionary_weak_strong_uniqueness_v2` | [`EvolutionaryUniqueness.lean`](Papers/arxiv_2604_00681/EvolutionaryUniqueness.lean#L645) |

### Quadratic & Logarithmic Stationary Models (Section 5)

| Source Item | Lean Declaration | Module |
| --- | --- | --- |
| Problem 3 & Problem 4 | `QuadraticProblem`, `LogQuadraticProblem` | [`QuadraticRegularization.lean`](Papers/arxiv_2604_00681/QuadraticRegularization.lean#L73-L170) |
| Remark 5.1 | `remark_5_1_quadratic_to_stationary` | [`QuadraticUniqueness.lean`](Papers/arxiv_2604_00681/QuadraticUniqueness.lean#L495) |
| Remark 5.2 | `entropy_inequality` | [`QuadraticRegularization.lean`](Papers/arxiv_2604_00681/QuadraticRegularization.lean#L359) |
| Lemma 5.3 | `lemma_5_3_first_order_estimates` | [`QuadraticRegularization.lean`](Papers/arxiv_2604_00681/QuadraticRegularization.lean#L1054) |
| Lemma 5.4 | `lemma_5_4_second_order_estimates` | [`QuadraticEstimates.lean`](Papers/arxiv_2604_00681/QuadraticEstimates.lean#L600) |
| Corollary 5.6 | `corollary_5_6_uniform_W12_bounds` | [`QuadraticEstimates.lean`](Papers/arxiv_2604_00681/QuadraticEstimates.lean#L1131) |
| Theorem 5.7 | `theorem_5_7_improved_regularity` | [`QuadraticImprovedRegularity.lean`](Papers/arxiv_2604_00681/QuadraticImprovedRegularity.lean#L685) |
| Remark 5.8 (`d ≤ 4`) | `theorem_5_7_memLp_two_of_le_four` | [`QuadraticImprovedRegularity.lean`](Papers/arxiv_2604_00681/QuadraticImprovedRegularity.lean#L1167) |
| Theorem 5.9 | `theorem_5_9_quadratic_uniqueness` | [`QuadraticUniqueness.lean`](Papers/arxiv_2604_00681/QuadraticUniqueness.lean#L272) |
| Theorem 5.12 | `theorem_5_12_strong_convergence`, `theorem_5_12_strong_convergence_tendsto` | [`QuadraticStrongConv.lean`](Papers/arxiv_2604_00681/QuadraticStrongConv.lean#L705-L883) |

### Unconditional Non-Degenerate Joint-Hypothesis Witnesses

| Theorem | Witness Declaration | Module |
| --- | --- | --- |
| Theorem 1.9 | `witness_theorem_1_9_stationary` | [`StationaryWitness.lean`](Papers/arxiv_2604_00681/StationaryWitness.lean#L99) |
| Theorem 1.10 | `witness_theorem_1_10_evolutionary` | [`EvolutionaryUniqueness.lean`](Papers/arxiv_2604_00681/EvolutionaryUniqueness.lean#L916) |
| Theorem 5.7 | `witness_theorem_5_7_improved_regularity` | [`QuadraticImprovedRegularity.lean`](Papers/arxiv_2604_00681/QuadraticImprovedRegularity.lean#L1268) |
| Theorem 5.9 | `witness_theorem_5_9_quadratic_uniqueness` | [`QuadraticUniqueness.lean`](Papers/arxiv_2604_00681/QuadraticUniqueness.lean#L590) |
| Theorem 5.12 | `witness_theorem_5_12_strong_convergence` | [`QuadraticStrongConv.lean`](Papers/arxiv_2604_00681/QuadraticStrongConv.lean#L945) |

## Package Structure

All Lean modules live in `Papers/arxiv_2604_00681/` inside `namespace Papers.arxiv_2604_00681` and are organized in four layers:

- **Torus & Evolutionary Functional Analysis**: `TorusSpaces.lean`, `TorusFourier.lean`, `TorusEllipticFourier.lean`, `TorusEmbeddings.lean`, `TorusRegularity.lean`, `Mollifiers.lean`, `AdaptedMollifiers.lean`, `TimeMollifiers.lean`, `EvolutionarySpaces.lean`, `EvolutionaryTraces.lean`, `EvolutionaryTraceApprox.lean`, `EvolutionaryRegularity.lean`, `EvolutionaryDensity.lean`, `EvolutionaryMollifiers.lean`, `EvolutionaryMollifierConvergence.lean`, `EvolutionaryMollifierWeakGrad.lean`.
- **Stationary Weak-Strong Uniqueness (Theorems 1.9 & 2.6)**: `StationaryAssumptions.lean`, `StationaryComparison.lean`, `StationaryStep2.lean`, `StationaryUniqueness.lean`, `StationaryWitness.lean`.
- **Evolutionary Weak-Strong Uniqueness (Theorem 1.10)**: `EvolutionaryAssumptions.lean`, `EvolutionaryComparison.lean`, `EvolutionaryCancellations.lean`, `EvolutionaryIdentities.lean`, `EvolutionaryStep1.lean`, `EvolutionaryStep2.lean`, `EvolutionaryWitness.lean`, `EvolutionaryUniqueness.lean`.
- **Quadratic & Logarithmic Stationary MFGs (Section 5)**: `QuadraticRegularization.lean`, `QuadraticEstimates.lean`, `QuadraticBootstrap.lean`, `QuadraticExistence.lean`, `QuadraticFixedPoint.lean`, `QuadraticImprovedRegularity.lean`, `QuadraticComparison.lean`, `QuadraticWeakComparison.lean`, `QuadraticUniqueness.lean`, `QuadraticStrongConvEstimate.lean`, `QuadraticStrongConv.lean`.

## Formalization Notes

- **Alignment with `arXiv:2604.00681v2`**:
  - `Definition 1.8` (`IsEvolutionaryWeakSol`) requires test densities `η` to stay in `P.E.set` across the closed time slab `𝕋^d × [0, T]` (`q.2 ∈ Set.Icc 0 P.T`), matching the compiled v2 paper.
  - `StatAssump210V2` and `EvolAssump210V2` express Assumption 4 (`\label{2.10}`) with explicit `ε₀ > 0` and `c₀ / 2 ≤ m + ε ηbar` lower bounds; `statAssump210_iff_v2` and `evolAssump210_iff_v2` prove equivalence with `StatAssump210`/`EvolAssump210`, and `theorem_1_9_stationary_weak_strong_uniqueness_v2` and `theorem_1_10_evolutionary_weak_strong_uniqueness_v2` expose the corresponding uniqueness statements.
  - `Remark 5.1` (`remark_5_1_quadratic_to_stationary`) proves both pointwise PDE equivalences relating Problem 3 (`\eqref{QMFG}`) and Problem 1 (`\eqref{SMFG2}`).
- **Verification**: Every module compiles `sorry`-free with zero warnings under standard Lean axioms.

## Source & Attribution

- **Title**: *Weak-Strong Uniqueness for Second-Order Mean-Field Games*
- **Author(s)**: Rita Ferreira, Diogo A. Gomes, Bashayer H. Majrashi
- **Copyright**: Copyright © 2026 Rita Ferreira, Diogo A. Gomes, Bashayer H. Majrashi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.00681 (`arXiv:2604.00681v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
