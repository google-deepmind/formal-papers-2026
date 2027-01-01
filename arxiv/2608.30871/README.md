# Formalization of *On the relaxation problem in statistical mechanics* (`arXiv:2608.30871v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 (`v4.36.0`, `module` system) formalization of Giuseppe Del Vecchio Del Vecchio, *On the relaxation problem in statistical mechanics* (`arXiv:2608.30871v2`, Main Text, End Matter §§1–3, and Supplementary Material §§1–5), checked strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or `sorry`s.

## Source & Attribution

- **Title**: *On the relaxation problem in statistical mechanics*
- **Author(s)**: Giuseppe Del Vecchio Del Vecchio
- **Copyright**: Copyright © 2026 Giuseppe Del Vecchio Del Vecchio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.30871 (`arXiv:2608.30871v2`); arXiv cond-mat.stat-mech (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2608_30871` and are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero open-conjecture hypotheses.

## Module Map

| File | Paper Coverage | Main Declarations |
|:--- |:--- |:--- |
| [OccupationDynamics.lean](Papers/arxiv_2608_30871/OccupationDynamics.lean) | Main Text Eqs. (1)–(5), End Matter §1 Eqs. (11)–(12), SM §5 Eqs. (33)–(40) | `IsAutonomousFlow`, `IsTimeReversal`, `bob_time_shift`, `empiricalMeasure`, `empiricalMeasure_uniform_mean`, `empiricalMeasure_uniform_variance`, `forwardOccupationMeasure`, `backwardOccupationMeasure`, `ergodicMixtureMeasure`, `backwardOccupationMeasure_apply_eq`, `stationary_time_reversal_eq`, `exists_heteroclinic_asymmetry` |
| [InformationAndRelaxation.lean](Papers/arxiv_2608_30871/InformationAndRelaxation.lean) | Main Text Eqs. (8)–(9), End Matter §3, SM §§3–5 | `MeasurablePartition`, `binnedProb`, `binOf`, `discreteShannonEntropy`, `discreteLogLoss`, `discreteLogLoss_eq_entropy_add_klDiv`, `discreteLogLoss_eq_entropy_iff`, `discreteLogLossEffectiveDomain`, `discreteLogLossEReal`, `discreteShannonEntropy_le_discreteLogLossEReal`, `discreteLogLossEReal_eq_entropy_iff`, `mutualInfoRV_binOf_flow_eq_ofReal_discreteShannonEntropy`, `discreteShannonEntropy_backwardOccupationMeasure_eq`, `exists_asymmetric_partition_entropy_ne`, `tendsto_l1_of_pointwise`, `abs_sum_mul_sub_sum_mul_le_sup`, `tendsto_expectation_of_pointwise`, `tendsto_marginal_of_pointwise`, `tendsto_entropy_of_pointwise` |
| [RingOccupation.lean](Papers/arxiv_2608_30871/RingOccupation.lean) | End Matter §2, SM §1 Eqs. (13)–(20), SM §3 Eq. (24), SM §5 ("The ring") | `RingAngle`, `RingState`, `ringFlow`, `ringTimeRev`, `ringEnergy`, `ringPeriod`, `ringLaps`, `ringFract`, `ringForwardArc`, `ringBackwardArc`, `ringAngularDensity`, `forwardOccupationMeasure_ringFlow_eq`, `tendsto_ringAngularDensity_uniform`, `ringBackwardAngularDensity_reflect`, `backwardOccupationMeasure_ringFlow_eq`, `ringBackwardAngularDensity_ne_forward` |
| [RingUnknownIC.lean](Papers/arxiv_2608_30871/RingUnknownIC.lean) | End Matter §2, SM §2 Eqs. (25)–(29) | `mem_ringForwardArc_iff_mem_ringBackwardArc`, `inter_ringForwardArc_ringBackwardArc_subset`, `haarAddCircle_bind_forwardOccupationMeasure_ringFlow`, `haarAddCircle_bind_ringAngularMeasure`, `ringStationaryMeasure`, `ringMicrocanonicalMeasure`, `ringUnknownICMeasure_eq_microcanonical`, `integral_ringStationary_eq_microcanonical_of_abs`, `klDiv_ringStationary_ringMicrocanonical`, `ringUnknownSignAngularDensity`, `tendsto_ringUnknownSignAngularDensity_uniform`, `ringUnknownSignAngularDensity_eq_of_fract_lt_half` |
| [RingLogLoss.lean](Papers/arxiv_2608_30871/RingLogLoss.lean) | Main Text Eq. (10), End Matter §2, SM §3 Eqs. (16)–(24) & (26)–(28), SM §5 | `ringRegEntropy`, `ringKnownEntropyFormula`, `ringRegEntropy_eq`, `ringBackwardRegEntropy_eq`, `ringAnglePartition`, `tendsto_ringBinnedEntropy_add_log_binWidth`, `tendsto_ringBackwardBinnedEntropy_add_log_binWidth`, `discreteShannonEntropy_ringUnknownSignBinnedProb`, `tendsto_ringUnknownSignBinnedEntropy_add_log_binWidth`, `ringStationaryKL`, `ringStationaryKL_eq_weights`, `ringStationaryKL_nonneg`, `ringStationaryKL_eq_zero_iff`, `ringStationaryKL_asymptotic`, `tendsto_ringStationaryKL_zero`, `tendsto_ringRegEntropy` |
| [../arxiv-2608.30871.lean](Papers/arxiv_2608_30871/) | Public umbrella | Re-exports all five modules above |

## Formalization Notes

1. **Real-valued `Real.log 0 = 0` convention in `discreteLogLoss` and extended-real carrier (`InformationAndRelaxation.lean`)**:
   Because `Real.log 0 = 0` in Lean, the real-valued definition `discreteLogLoss p q` assigns `0` to terms with $p_i \neq 0$ and $q_i = 0$. The existing real-valued decomposition and Gibbs theorems (`discreteLogLoss_eq_entropy_add_klDiv`, `discreteShannonEntropy_le_discreteLogLoss`, `discreteLogLoss_eq_entropy_iff`) therefore carry the support condition `hsupp : ∀ i, q i = 0 → p i = 0`. For an unconditional statement over the entire probability simplex, `discreteLogLossEReal` returns `(discreteLogLoss p q : EReal)` on `discreteLogLossEffectiveDomain p q` (`∀ i, p i ≠ 0 → 0 < q i`) and `⊤` outside it, restoring Gibbs' inequality (`discreteShannonEntropy_le_discreteLogLossEReal`) and unique optimality (`discreteLogLossEReal_eq_entropy_iff`) with no `hsupp` hypothesis.
