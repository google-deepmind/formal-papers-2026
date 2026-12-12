# Single-Variable Connectivity in Random $k$-SAT

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Partial formalization of [arXiv:2611.05981v1](https://arxiv.org/abs/2611.05981v1).**
Theorem 1.1 is proved here in a sparse regime for its connectivity conclusion.
For $32\le k\le n$ and $4m\le n$, with probability at least $1-1/(2n^4)$,
the formula is satisfiable and every pair of solutions can be joined in at most
$2n$ flips. The proof gives one common target for all pairs. For the full density
range, Lean proves the overlap and regularity estimates and reduces the success
and component claims to local update data and a repair guarantee.
For $m/n\le 2^k\ln(k)/(2k^3)$, the walk estimates are proved unconditionally
for sufficiently large $k$ and $n$, leaving the repair guarantee for the
success and component conclusions. All four main theorems remain open in full.

## Source & Attribution

- **Title**: *Single-Variable Connectivity in Random $k$-SAT*
- **Author(s)**: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao Zhang
- **Copyright**: Copyright © 2026 Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2611.05981 (`arXiv:2611.05981v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

The Lean code is distributed under the [Apache License 2.0](LICENSE).

## Main results

| Paper | What the package establishes | What is still needed |
| --- | --- | --- |
| Theorem 1.1, connectivity | [SparseConnectivity](Papers/arxiv_2611_05981/SparseConnectivity.lean) proves `sparse_connectivity` and `sparse_connectivity_witness`. [ConnectivityFlow](Papers/arxiv_2611_05981/ConnectivityFlow.lean) proves `Connectivity.eventual_run_of_flow` for Algorithm 2 under the hypotheses below. | Construct and analyze the local updates and repairs, identify the critical constant, and prove the total runtime bound. |
| Theorem 1.2, reconstruction | [Gibbs](Papers/arxiv_2611_05981/Gibbs.lean) proves finite posterior identities and comparison under conditioning. [TreeUpdate](Papers/arxiv_2611_05981/TreeUpdate.lean) computes the acceptance and degree laws. | Establish the soft-field threshold, local convergence, contraction and prediction bounds, and the ordered limits. |
| Theorem 1.3, looseness and rigidity | [ForcingTree](Papers/arxiv_2611_05981/ForcingTree.lean) gives legal flips in complete trees. [Rigidity](Papers/arxiv_2611_05981/Rigidity.lean) proves `rigid_of_gap`, including a component size bound. | Obtain enough small forcing trees and prove the core-size and flippable-set estimates for a typical formula and solution. |
| Theorem 1.4, shattering | [Geometry](Papers/arxiv_2611_05981/Geometry.lean) proves `shattered_of_region_bound`. [Shattering](Papers/arxiv_2611_05981/Shattering.lean) proves `shattered_of_expansion` given a good prefix and explicit bounds on exceptional mass and ball volume. | Rule out witnesses with high probability, prove planted expansion, and compare the exceptional mass and volume with the full solution count. |

### What remains for Theorem 1.1

[ConnectivityReduction](Papers/arxiv_2611_05981/ConnectivityReduction.lean) and [ConnectivityRun](Papers/arxiv_2611_05981/ConnectivityRun.lean) reduce success to escape and
repair. [ConnectivityFlow](Papers/arxiv_2611_05981/ConnectivityFlow.lean) goes further. For positive clause counts,
`Connectivity.FlowAndRepair` requires the following two inputs.

1. **Local updates and expected flow.** Supply symmetric substochastic
   kernels supported on satisfying paths inside each truncated neighborhood.
   At roots passing the tree test, the flow must dominate a score in $[0,1]$
   that reads the marked ball of clauses with one or two true literals.
   The radius must be at most $\lceil(\ln k)^6\rceil$. The expected sum of
   scores on the retained formula must be at least $4\eta n$ for every
   starting assignment. Here $\eta=(\ln k)^{10}/(64k)$. This is the
   remaining use of the planted-tree analysis and the construction in Section 4.
2. **Repair.** Implement Algorithm 3 and bound the Poisson probability of a
   failed repair under the regularity and exceptional-clause tests by
   $e^{-\rho^8n}$ (Lemma 7.4). The rule must work simultaneously for every
   allowed initial set on the same draw.

[ConnectivityIsolated](Papers/arxiv_2611_05981/ConnectivityIsolated.lean) proves `Connectivity.eventual_run_of_repair` in the
smaller density range above. The proof uses an explicit radius-one score.
[ConnectivityExample](Papers/arxiv_2611_05981/ConnectivityExample.lean) proves `Connectivity.flow_repair_witness` with one
clause on three variables, for every degree cutoff and walk multiplier and
every $\gamma\ge1/2$. This example checks joint satisfiability of the two inputs.
At that size the repair scale forces the allowed initial set to be empty.

The full density endpoint still takes a parameter $\gamma\le1$. The proof chooses
the degree cutoff $D$ before the walk multiplier $T$, then the block count
$b$, all independently of $n$ and $m$. With the two inputs, the probability
over formulas is at least $1-1/n$ that the success probability over a uniform
solution pair and the algorithm's randomness is at least $1-1/n$. Returned
paths have length at most $(2T+2b)n$ for positive clause counts. The zero-clause
case uses a direct path of length at most $n$ without the inputs.
[GiantComponent](Papers/arxiv_2611_05981/GiantComponent.lean) and [TypicalConnectivity](Papers/arxiv_2611_05981/TypicalConnectivity.lean) give a connected ball of relative
size at least $1-1/n$ and intrinsic diameter at most twice the path budget.

## Section map

Declaration names below are relative to `Papers.arxiv_2611_05981`.

### Sections 1–3 and Appendix A

| Source | Lean correspondence |
| --- | --- |
| Model and Definition 2.1 | [Basic](Papers/arxiv_2611_05981/Basic.lean) defines `Clause`, `Formula`, `Satisfies`, `solutions` and `delta`. [RandomFormula](Papers/arxiv_2611_05981/RandomFormula.lean) gives the uniform indexed draw `FormulaDraw`, `sum_drawMass` and `firstMoment`. [ForcingTree](Papers/arxiv_2611_05981/ForcingTree.lean) defines `restrictedFactorGraph`. |
| Definition 2.2 | [PoissonSupport](Papers/arxiv_2611_05981/PoissonSupport.lean) defines `PoissonSupport.law` and `PoissonSupport.formula`. The count and partner marginals, clause widths, unique true literals and exact counts are proved. |
| Definition 2.3 | [PoissonTree](Papers/arxiv_2611_05981/PoissonTree.lean) constructs `PoissonTree.ordinary`, `PoissonTree.planted` and `PoissonTree.one`, their finite truncations, and the sign correspondence `PoissonTree.plantedSigns`. Forward thinning remains open. |
| Lemma 2.5 | [Sampling](Papers/arxiv_2611_05981/Sampling.lean) proves `samplingWithoutReplacement` and specializes it to agreement sets. |
| Lemma 2.6 | [Concentration](Papers/arxiv_2611_05981/Concentration.lean) proves `ClauseCount.fixed`, `ClauseCount.poisson` and the discrete version `ClauseCount.poisson_discrete`. |
| Lemma 2.7 | [BallSensitivity](Papers/arxiv_2611_05981/BallSensitivity.lean) relates radius-$2r$ walks to ball membership and proves `truncatedBall_card`, `coveringRoots_card`, `ballSensitivity` and `ballSensitivity_sum`. |
| Lemma 2.8 and Appendix A | [CountThreshold](Papers/arxiv_2611_05981/CountThreshold.lean) proves `eventual_cutoff_lower_of_tendsto` for the full vanishing-slack range. [WeightedFourier](Papers/arxiv_2611_05981/WeightedFourier.lean) evaluates the Walsh expansion and clause moments. [WeightedCounts](Papers/arxiv_2611_05981/WeightedCounts.lean) factors the moments of the weighted solution counts. [WeightedRatio](Papers/arxiv_2611_05981/WeightedRatio.lean) proves the ratio estimate. [WeightedVariance](Papers/arxiv_2611_05981/WeightedVariance.lean) applies Chebyshev and Markov. [WeightedOverlap](Papers/arxiv_2611_05981/WeightedOverlap.lean) proves `Weighted.deviation_eq` and `Weighted.cutoff_of_overlap`. [OverlapFull](Papers/arxiv_2611_05981/OverlapFull.lean) proves `Weighted.eventual_overlap` and both conclusions of `solution_count_lower` for arbitrary vanishing slack. |
| Appendix A, central overlaps | [OverlapBasic](Papers/arxiv_2611_05981/OverlapBasic.lean) and [OverlapIdentity](Papers/arxiv_2611_05981/OverlapIdentity.lean) group Walsh products by degree. [OverlapRecurrence](Papers/arxiv_2611_05981/OverlapRecurrence.lean) bounds their averages over samples without replacement. [OverlapMoment](Papers/arxiv_2611_05981/OverlapMoment.lean) proves the moment estimates by flipping a coordinate. [OverlapScale](Papers/arxiv_2611_05981/OverlapScale.lean), [OverlapCentral](Papers/arxiv_2611_05981/OverlapCentral.lean) and [OverlapPairs](Papers/arxiv_2611_05981/OverlapPairs.lean) bound the exponential error. |
| Appendix A, remaining pairs | [OverlapAgreement](Papers/arxiv_2611_05981/OverlapAgreement.lean) sums the Walsh expansion away from near agreement. [OverlapNear](Papers/arxiv_2611_05981/OverlapNear.lean) bounds the number of near pairs by a generating function. [OverlapDensity](Papers/arxiv_2611_05981/OverlapDensity.lean) verifies the density estimates. [OverlapBound](Papers/arxiv_2611_05981/OverlapBound.lean) proves the row-sum argument and the specialization `Weighted.connectivity_overlap` used in Theorem 1.1. |
| Lemma 2.9 and Appendix A | [Transfer](Papers/arxiv_2611_05981/Transfer.lean) proves `uniformTransfer_moment`. [RandomFormula](Papers/arxiv_2611_05981/RandomFormula.lean) and [Pair](Papers/arxiv_2611_05981/Pair.lean) prove `fixedAssignmentTransfer`, `fixedPairTransfer`, `poissonAssignmentTransfer` and `poissonPairTransfer`, with `secondMoment_le` and `poisson_at_mean`. |
| Definition 3.1 and Observation 3.2 | [Basic](Papers/arxiv_2611_05981/Basic.lean) defines `sat` and `Forces`. [ForcingTree](Papers/arxiv_2611_05981/ForcingTree.lean) defines `ForcingTree.Complete` and proves `ForcingTree.flip_complete_tree`. The pruning step in Lemma 3.3 is `ForcingTree.prune`. |
| Lemma 3.4 | [AveragingSigns](Papers/arxiv_2611_05981/AveragingSigns.lean) proves `averagingLiteralSigns_pinned` and `averagingLiteralSigns`. |

For sufficiently large $k$ and then sufficiently large $n$, the overlap
estimate holds uniformly for $m/n\le 2^k(\ln 2-1/\ln k)+1$. In particular,
the uniform-pair mean of $e^{m|f|}-1$ is at most $1/(10n)$ throughout
the density range of Lemma 2.8. Lemmas 2.4, 3.3 and 3.5 still require the
local limit and the probabilistic forcing-tree arguments.

### Sections 4–6

- **Definition 4.1.** [TreeUpdate](Papers/arxiv_2611_05981/TreeUpdate.lean) defines the weights and posterior. For fixed
  child marginals, `TreeUpdate.mean_acceptance`, `TreeUpdate.accepted_degree`
  and `TreeUpdate.acceptance_hasSum` give the sign averages, the accepted Poisson
  degree and the mean acceptance probability $e^{-\lambda}$. The full distributional
  iteration, Definition 4.2, Lemmas 4.3 and 4.5–4.7, Theorems 4.4 and 4.8, Algorithm 1
  and Lemmas 4.9–4.11 remain open.
- **Definitions 5.2 and 5.4 and Observation 5.3.** [StarCore](Papers/arxiv_2611_05981/StarCore.lean) proves
  `core_difference_flippable` and `deletion_correct` for every ranking of the
  variables. The probabilistic content of Theorem 5.1 and Lemmas 5.5–5.7 remains open.
- **Definitions 6.1 and 6.3.** [Gibbs](Papers/arxiv_2611_05981/Gibbs.lean) treats a finite formula with realized
  boundary weights. It proves `Gibbs.mass_sum`, `Gibbs.mass_of_unsat`,
  `Gibbs.boundary_separation`, `Gibbs.Coupling.variance_identity` and
  `Gibbs.posterior_monotonicity`. [TreeUpdate](Papers/arxiv_2611_05981/TreeUpdate.lean) proves `TreeUpdate.invert_root`.
  The distributional update and Lemmas 6.2 and 6.4–6.9 remain open.



### Section 7

| Source | Lean correspondence |
| --- | --- |
| Lemma 7.1 | [PoissonComparison](Papers/arxiv_2611_05981/PoissonComparison.lean) proves `Augmentation.poissonComparison` for multiset events, retaining the factor $15\sqrt m\exp(4m\epsilon_0^2)$, and `Augmentation.poissonToUniform`. |
| Definition 7.2 and the Hall step of Lemma 7.12 | [HallRepair](Papers/arxiv_2611_05981/HallRepair.lean) defines `RegularAtWidth`. The theorem `RegularAtWidth.match_insert` produces a pair matching after insertion of a selected clause under the stated size bound. |
| Definition 7.3, Algorithm 4 and Lemma 7.5 | [FindPath](Papers/arxiv_2611_05981/FindPath.lean) defines `IsRepair` and `IsGoodRepair`. Given a repair, `findPath_correct` gives the exact length of the satisfying path through its target. The cost bound is `findPath_scan_bound`. |
| Lemma 7.6 | [FormulaRegularity](Papers/arxiv_2611_05981/FormulaRegularity.lean) proves `formula_regularity` for independent uniform scopes with arbitrary signs, $k\ge16$, sufficiently large $D$ and then sufficiently large $n$, uniformly for $m\le2^k n$. [LocalSparsity](Papers/arxiv_2611_05981/LocalSparsity.lean) and [LocalSparsityEstimate](Papers/arxiv_2611_05981/LocalSparsityEstimate.lean) handle local sparsity. [TreeScopeLaw](Papers/arxiv_2611_05981/TreeScopeLaw.lean) transfers the tree estimate across sign laws. [OriginalRegularity](Papers/arxiv_2611_05981/OriginalRegularity.lean) passes both estimates to augmentations. |
| Lemma 7.6, root count | [TreeDegrees](Papers/arxiv_2611_05981/TreeDegrees.lean) and [TreeDegreeMoment](Papers/arxiv_2611_05981/TreeDegreeMoment.lean) control roots near high degrees. [TreeCycle](Papers/arxiv_2611_05981/TreeCycle.lean) and [TreeDense](Papers/arxiv_2611_05981/TreeDense.lean) bound the remaining cyclic neighborhoods using small dense sets. [TreeMean](Papers/arxiv_2611_05981/TreeMean.lean) proves `eventual_treeMean` and `eventual_tree_failure` using [TreeSensitivity](Papers/arxiv_2611_05981/TreeSensitivity.lean), [DrawConcentration](Papers/arxiv_2611_05981/DrawConcentration.lean), [TreeMonotone](Papers/arxiv_2611_05981/TreeMonotone.lean) and [TreeConcentration](Papers/arxiv_2611_05981/TreeConcentration.lean). |
| Lemma 7.7(i) | [UniformProximity](Papers/arxiv_2611_05981/UniformProximity.lean) proves `Spread.uniform_proximity` with $C_k=16\cdot 2^k k^2$. [Spread](Papers/arxiv_2611_05981/Spread.lean) and [SpreadStep](Papers/arxiv_2611_05981/SpreadStep.lean) bound disagreement by the explored set. [SpreadInvariance](Papers/arxiv_2611_05981/SpreadInvariance.lean) and [FreshScopes](Papers/arxiv_2611_05981/FreshScopes.lean) justify revealing scopes adaptively. [SpreadRates](Papers/arxiv_2611_05981/SpreadRates.lean), [SpreadMoment](Papers/arxiv_2611_05981/SpreadMoment.lean) and [ScheduleTail](Papers/arxiv_2611_05981/ScheduleTail.lean) control the exponential moment. [BlockInterpolation](Papers/arxiv_2611_05981/BlockInterpolation.lean) and [OriginalProximity](Papers/arxiv_2611_05981/OriginalProximity.lean) specialize the estimate to Algorithm 2. |
| Lemma 7.7(ii) | [ExceptionReduction](Papers/arxiv_2611_05981/ExceptionReduction.lean) proves `ConnectEvents.exceptions_of_escape` at every real threshold $s>0$ given Lemma 7.9. [ExceptionScope](Papers/arxiv_2611_05981/ExceptionScope.lean) bounds the one-clause probability. [ExceptionTail](Papers/arxiv_2611_05981/ExceptionTail.lean) proves the scalar estimates. [ExceptionMarks](Papers/arxiv_2611_05981/ExceptionMarks.lean), [PoissonDeletion](Papers/arxiv_2611_05981/PoissonDeletion.lean) and [ExceptionDeletion](Papers/arxiv_2611_05981/ExceptionDeletion.lean) count marked occurrences by deletion, giving `ConnectEvents.poisson_far_many`. |
| Lemma 7.8 | [Stationarity](Papers/arxiv_2611_05981/Stationarity.lean) proves `glauber_stationarity` and `jointProbability_univ`. The involution on draws and initial states preserves the retained clauses and reassigns signs on the omitted clauses. |
| Lemma 7.9, expansion | [EscapeEntropy](Papers/arxiv_2611_05981/EscapeEntropy.lean) and [EscapeInternal](Papers/arxiv_2611_05981/EscapeInternal.lean) bound the total internal flow by $2\lvert A\rvert\log_2\lvert A\rvert$. [EscapeEdges](Papers/arxiv_2611_05981/EscapeEdges.lean) and [EscapeCharge](Papers/arxiv_2611_05981/EscapeCharge.lean) count possible origins of each first exit edge. [EscapeFlow](Papers/arxiv_2611_05981/EscapeFlow.lean) proves `Escape.LocalUpdates.expansion` by comparison with the single-flip kernel. |
| Lemma 7.9, walk | [EscapeKernel](Papers/arxiv_2611_05981/EscapeKernel.lean) identifies the transition law of the schedule. [EscapeCheeger](Papers/arxiv_2611_05981/EscapeCheeger.lean) and [EscapeStep](Papers/arxiv_2611_05981/EscapeStep.lean) give a flow inequality and a squared-norm estimate. [EscapeMass](Papers/arxiv_2611_05981/EscapeMass.lean) and [EscapeExpansion](Papers/arxiv_2611_05981/EscapeExpansion.lean) prove `Escape.small_set_bound` for every time after the cutoff. [EscapeBall](Papers/arxiv_2611_05981/EscapeBall.lean) and [EscapeRates](Papers/arxiv_2611_05981/EscapeRates.lean) specialize the volume and decay rates. |
| Lemma 7.9, averaging | [EscapeStatic](Papers/arxiv_2611_05981/EscapeStatic.lean) defines the retained formula and miss probabilities. [EscapeStationary](Papers/arxiv_2611_05981/EscapeStationary.lean) and [EscapeSymmetry](Papers/arxiv_2611_05981/EscapeSymmetry.lean) prove stationarity with the tree test and invariance under flipping signs. [EscapeUnion](Papers/arxiv_2611_05981/EscapeUnion.lean), [EscapeWalk](Papers/arxiv_2611_05981/EscapeWalk.lean) and [EscapeReduction](Papers/arxiv_2611_05981/EscapeReduction.lean) derive `Escape.eventual_escape` from expansion and the initial mass estimate. |
| Lemma 4.11 applied in Lemma 7.9 | [EscapeScore](Papers/arxiv_2611_05981/EscapeScore.lean) gives insertion sensitivity for local scores. [EscapeActive](Papers/arxiv_2611_05981/EscapeActive.lean), [EscapeThin](Papers/arxiv_2611_05981/EscapeThin.lean) and [EscapeConcentration](Papers/arxiv_2611_05981/EscapeConcentration.lean) reduce concentration to a fixed intensity per variable. [EscapeScale](Papers/arxiv_2611_05981/EscapeScale.lean) proves that the exponent suffices. [EscapeRoot](Papers/arxiv_2611_05981/EscapeRoot.lean) and [EscapeTail](Papers/arxiv_2611_05981/EscapeTail.lean) prove `Escape.eventual_escape_of_flow` under `Escape.FlowInput` for every $t\ge Tn$. |
| Lemmas 7.9 and 7.7(ii), restricted density | [EscapeWitnessScore](Papers/arxiv_2611_05981/EscapeWitnessScore.lean) measures isolation in the active clauses. [EscapeWitnessTree](Papers/arxiv_2611_05981/EscapeWitnessTree.lean) transports the local tree test between enumerations. [EscapeWitnessKernel](Papers/arxiv_2611_05981/EscapeWitnessKernel.lean) proves the legal single-flip comparison. [EscapeIsolatedMass](Papers/arxiv_2611_05981/EscapeIsolatedMass.lean) computes the exact mean under the Poisson law. [EscapeIsolated](Papers/arxiv_2611_05981/EscapeIsolated.lean) proves `Escape.eventual_isolated_escape` for every $t\ge Tn$ and every exceptional-clause threshold $s>0$ when $m/n\le 2^k\ln(k)/(2k^3)$. |
| Definition 7.10 and Algorithm 3 | [Repair](Papers/arxiv_2611_05981/Repair.lean) proves `PairMatching.allocation` and `RepairAllocation.isRepair`. These certify the path property of a valid terminal allocation. |
| Algorithm 2 | [Connect](Papers/arxiv_2611_05981/Connect.lean) establishes path assembly. [ConnectAlgorithm](Papers/arxiv_2611_05981/ConnectAlgorithm.lean) implements `connect` with a repair parameter and proves `connect_correct`. [ConnectTransferWalks](Papers/arxiv_2611_05981/ConnectTransferWalks.lean) proves `ConnectEvents.connect_of_good`, including the sharper bound $2t+b\rho n$ on good runs. [ConnectProbability](Papers/arxiv_2611_05981/ConnectProbability.lean) relates verified returns to good runs. [ConnectAlgorithmWitness](Papers/arxiv_2611_05981/ConnectAlgorithmWitness.lean) exhibits a good run between distinct solutions with one clause. |
| Proof of Theorem 1.1 | [ConnectTransferEvents](Papers/arxiv_2611_05981/ConnectTransferEvents.lean) and [ConnectTransferMean](Papers/arxiv_2611_05981/ConnectTransferMean.lean) separate original-draw failures from the Poisson terms. [ConnectTransferBound](Papers/arxiv_2611_05981/ConnectTransferBound.lean) and [ConnectTransfer](Papers/arxiv_2611_05981/ConnectTransfer.lean) bound the mean error. [ConnectAsymptoticRate](Papers/arxiv_2611_05981/ConnectAsymptoticRate.lean) and [ConnectAsymptotic](Papers/arxiv_2611_05981/ConnectAsymptotic.lean) prove `eventual_connectBound`. [ConnectivityDensity](Papers/arxiv_2611_05981/ConnectivityDensity.lean) proves `eventual_density` for each $\gamma\le1$. |

Lemmas 7.4, 7.7(ii), 7.9 and 7.11–7.13 remain open as full statements.
The repair argument still needs the ordered augmentation loop, its termination,
and the probability estimate for its output. The joint stationarity identity
uses a uniform independent starting assignment and fair stay-or-flip proposals
for one chain.

### Section 8

| Source | Lean correspondence |
| --- | --- |
| Definitions 8.1 and 8.3 | [Geometry](Papers/arxiv_2611_05981/Geometry.lean) defines `energy`, `SublevelEdge` and `region`. [AuxiliaryCore](Papers/arxiv_2611_05981/AuxiliaryCore.lean) defines `AuxiliaryCore.core` and its directed graph. |
| Lemmas 8.4–8.7 | [Localization](Papers/arxiv_2611_05981/Localization.lean) proves `AuxiliaryCore.component_localization` using `AuxiliaryCore.closed_trimming` and `AuxiliaryCore.core_jump` from [AuxiliaryCore](Papers/arxiv_2611_05981/AuxiliaryCore.lean) and `DAG.trimming` from [DAGTrimming](Papers/arxiv_2611_05981/DAGTrimming.lean). |
| Lemma 8.8 | [ClauseIncidence](Papers/arxiv_2611_05981/ClauseIncidence.lean) proves `AuxiliaryCore.clause_incidence` with $c=\epsilon\kappa/256$ for all sufficiently large $k$ and every $n\ge k$. [Incidence](Papers/arxiv_2611_05981/Incidence.lean) and [IncidenceEstimate](Papers/arxiv_2611_05981/IncidenceEstimate.lean) derive the simultaneous tail bound. [IncidenceParameters](Papers/arxiv_2611_05981/IncidenceParameters.lean) and [IncidenceScale](Papers/arxiv_2611_05981/IncidenceScale.lean) control the prefix length, unforced-variable scale and error terms. |
| Lemma 8.12 | [WitnessConstraints](Papers/arxiv_2611_05981/WitnessConstraints.lean) proves both inequalities of `AuxiliaryCore.witness_constraints`, bounding the clause pools and the total number of zero rows and columns. |
| Theorems 8.2 and 1.4 | [Shattering](Papers/arxiv_2611_05981/Shattering.lean) proves `component_in_ball`, `region_bound_of_exceptions` and `volume_bound`. The partition, strict separation and barrier implications are in [Geometry](Papers/arxiv_2611_05981/Geometry.lean). |

Lemmas 8.9–8.11 and 8.13–8.14 remain open. Theorem 8.2 still needs the
probabilistic arguments for witnesses, expansion and solution mass.

## Formalization Notes

- A sign records the value satisfying a literal. A clause occurrence has its own
  index even when another occurrence has the same variables and signs. Restricting
  a factor graph keeps the omitted vertices isolated. Marks in the ball sensitivity
  calculation can be recovered from occurrence indices.
- The concentration arguments use measurable multiset observables. The transfer
  bounds retain the solution-count cutoff. For a pair they require $2\le k\le n$
  and $m/n\le 2^k/512$. Poisson deconditioning uses integer $m\ge1$.
- The posterior in the one-step update is set to $1/2$ at zero total weight.
  This branch has zero probability after reweighting. The finite Gibbs model
  handles an unsatisfiable formula by assigning zero mass.
- The `FindPath` cost counts literal scans, coordinate work and output writes.
  It bounds the paper's operations in that model. No compiled execution time
  is asserted.
- The localization proof uses depth $\lfloor4/\epsilon\rfloor$ for DAG trimming.
  It verifies the same size and source bounds needed for the contradiction.
  [Examples](Papers/arxiv_2611_05981/Examples.lean) checks a directed implication cycle with two separated regions and
  a localization instance with a nonempty disagreement.
- The sparse corollary applies the local sparsity calculation at a larger cutoff
  and reserves two distinct variables for every clause. It uses existence of a
  matching and the checked path procedure. No runtime for finding the matching
  is claimed.
- The tree estimate in Lemma 7.6 uses direct finite counting. For fixed
  width, depth and degree cutoff, the expected number of roots in small
  dense sets is bounded independently of $n$. An exponential moment handles
  roots near high degrees. This argument leaves the general local convergence
  theorem open.
- For the internal-flow bound, summing over all coordinate cuts counts a
  pair of assignments once for each disagreement. Dividing by Hamming
  distance cancels this multiplicity. The proof then recurses on a separating
  coordinate whose cut has at most the corresponding kernel flow.
- For score concentration, padding preserves the Poisson intensity of every
  signed clause with one or two true literals and assigns the leftover mass
  to an inactive clause. The resulting intensity is $(k^2+1)n$. This proves
  the tail needed in Section 7 conditional on a mean bound. The construction
  of the paper's score and the planted mean estimate remain open.
- The restricted density proof counts roots untouched by any clause with one
  or two true literals. Their expected number is at least $n\exp(-mk^3/(n2^k))$,
  by summing the incidence probabilities and applying a tangent bound to the
  exponential. At the stated density this is at least $n/\sqrt{k}$, which
  eventually exceeds $4\eta n$. The argument does not assume independence
  of the scores of different roots.
- The proof of `ConnectEvents.poisson_far_many` uses the Poisson recurrence
  and exchangeability. Deleting an omitted clause leaves the walk unchanged,
  which gives a factorial tail estimate without requiring a conditional law
  on each possible path.

## Verification

Run the following commands from this directory with the pinned Lean toolchain.

```sh
lake exe cache get
lake build --no-ansi -q
lake exe runLinter --no-build Papers.arxiv_2611_05981
lake exe module-system Papers.arxiv_2611_05981
lake exe axioms --root Papers
```

On a case-insensitive filesystem, Lake may report local changes in the pinned
PaperLib checkout. Some upstream paths differ only in case, including
`FlowShop.lean` and `Flowshop.lean`. The package checks passed on this checkout.
