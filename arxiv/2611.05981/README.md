# Single-Variable Connectivity in Random $k$-SAT

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Partial formalization of [arXiv:2611.05981v1](https://arxiv.org/abs/2611.05981v1).**
The strongest unconditional result for Theorem 1.1 is
`Connectivity.eventual_unforced_run` in [ConnectivityUnforced](Papers/arxiv_2611_05981/ConnectivityUnforced.lean). For sufficiently
large $k$ and then sufficiently large $n$, it proves both probability bounds,
satisfiability and the giant-component conclusion when
$$m/n\le (2^k/k)(\ln k-10\ln\ln k).$$

[ConnectivityEndpoint](Papers/arxiv_2611_05981/ConnectivityEndpoint.lean) proves `Connectivity.eventual_below_endpoint` for
the paper's $\gamma_*$. This covers a fraction $1-12\ln\ln k/\ln k$ of the
stated endpoint. [ConnectivityAlgorithm](Papers/arxiv_2611_05981/ConnectivityAlgorithm.lean) proves that the relative loss tends
to zero and gives a polynomial bound on the specified scans on **every**
tape. [ConnectivityFraction](Papers/arxiv_2611_05981/ConnectivityFraction.lean) also gives the fixed-fraction statement
with $m=\lfloor\alpha n\rfloor$ for each $0<\epsilon\le1$.
The full endpoint and an end-to-end running time proof remain open. All four
main theorems are incomplete in their full form.

There is also an explicit finite-size result. For $32\le k\le n$ and $4m\le n$,
with probability at least $1-1/(2n^4)$ the formula is satisfiable and every
pair of solutions can be joined in at most $2n$ flips.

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
| Theorem 1.1, connectivity | [SparseConnectivity](Papers/arxiv_2611_05981/SparseConnectivity.lean) proves `sparse_connectivity` and `sparse_connectivity_witness`. The unforced-variable proof above gives the two nested probability guarantees with a fixed repair algorithm. | Establish the two local inputs below up to the full threshold and prove the runtime bound. |
| Theorem 1.2, reconstruction | [Gibbs](Papers/arxiv_2611_05981/Gibbs.lean) proves finite posterior identities and comparison under conditioning. [TreeUpdate](Papers/arxiv_2611_05981/TreeUpdate.lean) computes the acceptance and degree laws. | Complete the soft-field threshold analysis, local convergence, contraction and prediction bounds, and the ordered limits. |
| Theorem 1.3, looseness and rigidity | [ForcingTree](Papers/arxiv_2611_05981/ForcingTree.lean) gives legal flips in complete trees. [Rigidity](Papers/arxiv_2611_05981/Rigidity.lean) proves `rigid_of_gap`, including a component size bound. | Obtain enough small forcing trees and prove the core-size and flippable-set estimates for a typical formula and solution. |
| Theorem 1.4, shattering | [Geometry](Papers/arxiv_2611_05981/Geometry.lean) proves `shattered_of_region_bound`. [Shattering](Papers/arxiv_2611_05981/Shattering.lean) proves `shattered_of_expansion` given a good prefix and explicit bounds on exceptional mass and ball volume. | Rule out witnesses with high probability, prove planted expansion, and compare the exceptional mass and volume with the full solution count. |

### Theorem 1.1 in Lean

[ConnectivityExecute](Papers/arxiv_2611_05981/ConnectivityExecute.lean) defines `Connectivity.execute`. It takes an integer tree
budget, a block count, the original and auxiliary clause draws, two endpoints
and the shared update schedule. `execute_correct` gives a satisfying path on
every successful return, even for a different integer budget. With the
paper's budget $\lfloor(\ln k)^6\rfloor$, `runProbability_execute` identifies
the success probability with that of this function.

[ConnectivityCost](Papers/arxiv_2611_05981/ConnectivityCost.lean) proves that the counted evaluator agrees with `execute`.
For schedules of length $Tn$, `counted_execution` bounds the walk and
verification scans plus the allowances for all repair and routing calls by
$C(k,b,T,\mathrm{limit})(n+m+1)^4$. This includes failure. The bound counts
clause and coordinate scans, tree nodes, forcing tests and matching table
entries. It omits sorting, set and list operations, completed-tree validity
checks, path comparisons, arithmetic implementation and random sampling.
These omissions matter for a proof of polynomial running time.

For a fixed sufficiently large width, the walk multiplier $T$ and block count
$b$ can be chosen independently of $n,m$. With probability at least $1-1/n$
over the formula, the formula has a solution and the probability of success
over two independent uniform solutions and the algorithm's randomness is at
least $1-1/n$. The length budget is $(2T+2b)n$ for positive clause counts and
$n$ for the empty formula. [GiantComponent](Papers/arxiv_2611_05981/GiantComponent.lean) and [TypicalConnectivity](Papers/arxiv_2611_05981/TypicalConnectivity.lean) give a
connected ball of relative size at least $1-1/n$ and intrinsic diameter at most
twice the length budget.

### What remains at the full endpoint

[ConnectivityReduction](Papers/arxiv_2611_05981/ConnectivityReduction.lean) and [ConnectivityRun](Papers/arxiv_2611_05981/ConnectivityRun.lean) reduce success to escape and
repair. [ConnectivityFlow](Papers/arxiv_2611_05981/ConnectivityFlow.lean) isolates the local update data. [ConnectivityPacking](Papers/arxiv_2611_05981/ConnectivityPacking.lean)
and [ConnectivityComparison](Papers/arxiv_2611_05981/ConnectivityComparison.lean) then specialize to Algorithm 3. For positive
clause counts, `Connectivity.eventual_run_of_comparison` takes two hypotheses.

1. **Local updates and expected flow.** `Escape.FlowInput` calls for symmetric
   substochastic kernels on satisfying paths in truncated neighborhoods.
   On roots passing the tree test, their flow must dominate a local score
   between zero and one. Its expected sum must be at least $4\eta n$ where
   $\eta=(\ln k)^{10}/(64k)$. The unforced-variable score meets this condition
   in the restricted range. The full range needs the planted-tree argument.
2. **One-root comparison.** `LocalRepair.ForwardComparison` asks that the
   probability of finding a small complete forcing tree in the finite draw
   be at least the success probability of the forward branching procedure
   minus $1/32$, for each root and each depth up to $26\ln k$. This is the
   outstanding local-limit step on the repair side. The reduction needs no
   independence assumption between different roots in the finite draw.

[SoftFieldCritical](Papers/arxiv_2611_05981/SoftFieldCritical.lean) defines $\gamma_*$ as the infimum of the parameters
with bounded mass iterates from the frozen boundary. `gammaStar_bounds`
supplies the inequality $\gamma_*\le1$ needed by the reduction.
`Connectivity.eventual_endpoint_of_local_inputs` in [ConnectivityEndpoint](Papers/arxiv_2611_05981/ConnectivityEndpoint.lean)
uses this constant and retains the two hypotheses above. [ConnectivityJoint](Papers/arxiv_2611_05981/ConnectivityJoint.lean) checks the two hypotheses
together for $m=n$ at sufficiently large $k,n$. [ConnectivityIsolated](Papers/arxiv_2611_05981/ConnectivityIsolated.lean) and
[ConnectivityExample](Papers/arxiv_2611_05981/ConnectivityExample.lean) retain the earlier radius-one reduction and the
three-variable example for `Connectivity.FlowAndRepair`.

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
| Lemma 3.3, recursion | [ForcingDriftScale](Papers/arxiv_2611_05981/ForcingDriftScale.lean), [ForcingDriftLog](Papers/arxiv_2611_05981/ForcingDriftLog.lean) and [ForcingDrift](Papers/arxiv_2611_05981/ForcingDrift.lean) bound the logarithmic update. [ForcingDriftDepth](Papers/arxiv_2611_05981/ForcingDriftDepth.lean) and [ForcingDriftSuccess](Papers/arxiv_2611_05981/ForcingDriftSuccess.lean) bound the depth to a large success probability. [ForcingDriftWeight](Papers/arxiv_2611_05981/ForcingDriftWeight.lean) and [ForcingDriftSize](Papers/arxiv_2611_05981/ForcingDriftSize.lean) prove `ForcingDrift.eventual_recurrence`. |
| Lemma 3.3, forward tree | [ForwardForcing](Papers/arxiv_2611_05981/ForwardForcing.lean) formalizes first-success selection and the size moment. [ForwardForcingPoisson](Papers/arxiv_2611_05981/ForwardForcingPoisson.lean) gives the countable Poisson law and proves both recursions. [ForwardForcingSmall](Papers/arxiv_2611_05981/ForwardForcingSmall.lean) proves `ForwardForcing.eventual_small_tree`, with success probability at least $15/16$ and depth at most $26\ln k$. |
| Lemma 3.3, finite neighborhoods | [RepairHighRoots](Papers/arxiv_2611_05981/RepairHighRoots.lean), [RepairHighMark](Papers/arxiv_2611_05981/RepairHighMark.lean), [RepairHighRate](Papers/arxiv_2611_05981/RepairHighRate.lean) and [RepairHighMean](Papers/arxiv_2611_05981/RepairHighMean.lean) bound the expected number of roots near high degrees by $n/64$. [RepairCycles](Papers/arxiv_2611_05981/RepairCycles.lean) counts cycles by dense sets in the original draw. [RepairLocalLimit](Papers/arxiv_2611_05981/RepairLocalLimit.lean) combines these charges to obtain `eventual_root_risk` with total cost at most $n/32$. |
| Lemma 3.3, concentration and avoidance | [RepairAvoidScore](Papers/arxiv_2611_05981/RepairAvoidScore.lean) and [RepairAvoidTrees](Papers/arxiv_2611_05981/RepairAvoidTrees.lean) turn a one-true neighborhood score into a family of complete trees with bounded congestion. [RepairAvoidTail](Papers/arxiv_2611_05981/RepairAvoidTail.lean) proves the packing estimate from its mean. [RepairAvoidRoot](Papers/arxiv_2611_05981/RepairAvoidRoot.lean) and [RepairAvoidMean](Papers/arxiv_2611_05981/RepairAvoidMean.lean) reduce that mean to a fixed-root tree probability and the average structural error. [RepairAvoid](Papers/arxiv_2611_05981/RepairAvoid.lean) proves simultaneous set avoidance and preservation after arbitrary deletions. |
| Lemma 3.3 applied in Section 7 | [RepairPacking](Papers/arxiv_2611_05981/RepairPacking.lean) compares the two exponential scales. [RepairMean](Papers/arxiv_2611_05981/RepairMean.lean) verifies the forcing mean and depth range. `LocalRepair.eventual_packing_of_comparison` in [RepairLocalLimit](Papers/arxiv_2611_05981/RepairLocalLimit.lean) requires the one-root comparison described above. |
| Lemma 3.4 | [AveragingSigns](Papers/arxiv_2611_05981/AveragingSigns.lean) proves `averagingLiteralSigns_pinned` and `averagingLiteralSigns`. |

For sufficiently large $k$ and then sufficiently large $n$, the overlap
estimate holds uniformly for $m/n\le 2^k(\ln 2-1/\ln k)+1$. In particular,
the uniform-pair mean of $e^{m|f|}-1$ is at most $1/(10n)$ throughout
the density range of Lemma 2.8. Lemma 2.4 and the corresponding finite-model
comparison for Lemma 3.3 are incomplete. Lemma 3.5 remains open.

### Sections 4–6

- **Definition 4.1.** [TreeUpdate](Papers/arxiv_2611_05981/TreeUpdate.lean) defines the weights and posterior. For fixed
  child marginals, `TreeUpdate.mean_acceptance`, `TreeUpdate.accepted_degree`
  and `TreeUpdate.acceptance_hasSum` give the sign averages, the accepted Poisson
  degree and the mean acceptance probability $e^{-\lambda}$. The full distributional
  iteration, Lemmas 4.3 and 4.5–4.7, Theorem 4.8, Algorithm 1 and
  Lemmas 4.9–4.11 remain open.
- **Definition 4.2.** [SoftFieldScalar](Papers/arxiv_2611_05981/SoftFieldScalar.lean) proves the scalar identities for
  $q,w,a$ and $g/f$. [SoftFieldLaw](Papers/arxiv_2611_05981/SoftFieldLaw.lean) represents each finite-depth iterate
  by a countable measure, with an explicit symmetry and finite exponential
  moments. [SoftFieldPoisson](Papers/arxiv_2611_05981/SoftFieldPoisson.lean) normalizes the ordered Poisson samples, including
  zero intensity. [SoftFieldUpdate](Papers/arxiv_2611_05981/SoftFieldUpdate.lean) and [SoftFieldMoment](Papers/arxiv_2611_05981/SoftFieldMoment.lean) prove preservation
  of the moment conditions and both identities $m'=\beta e^h$, $u'=\beta e^u$.
  This construction covers all iterates from the frozen boundary. The general
  map on measures with arbitrary support is outside its scope.
- **Theorem 4.4.** [SoftFieldBound](Papers/arxiv_2611_05981/SoftFieldBound.lean) and [SoftFieldCritical](Papers/arxiv_2611_05981/SoftFieldCritical.lean) give the scalar
  comparison and the lower bound below. [SoftFieldGap](Papers/arxiv_2611_05981/SoftFieldGap.lean) uses the exact
  Laplace transform of the two independent shifts to prove
  $m'-h'\ge\beta(1-c_0)$, where $c_0=2(\sqrt{2}-1)$.
  [SoftFieldEscape](Papers/arxiv_2611_05981/SoftFieldEscape.lean) and [SoftFieldPhase](Papers/arxiv_2611_05981/SoftFieldPhase.lean) prove divergence of $m_r,h_r$ for
  $\gamma<\gamma_*$ and the bounds
  $$1+\ln c_0\le\gamma_*\le 1-e^{-1}(1-c_0)<1.$$
  The sharper lower bound $c_0$, monotonicity, the entire bounded regime
  and the limits at equality remain open.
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
| Algorithm 3, ordering and searches | [RepairEnumerate](Papers/arxiv_2611_05981/RepairEnumerate.lean) obtains a computable enumeration with multiplicities. [RepairOrder](Papers/arxiv_2611_05981/RepairOrder.lean) sorts by the clause key and transports the hypotheses along a permutation. [RepairSearch](Papers/arxiv_2611_05981/RepairSearch.lean) proves soundness and completeness of the reference enumeration. [RepairAugmentPath](Papers/arxiv_2611_05981/RepairAugmentPath.lean) and [RepairAugment](Papers/arxiv_2611_05981/RepairAugment.lean) compute shortest alternating paths by dynamic programming and cache the matching after each update. `firstPath_eq_enumeration` includes lexicographic ties and failure. |
| Algorithm 3, tree search | [RepairGrow](Papers/arxiv_2611_05981/RepairGrow.lean) expands the first unresolved forcing clause using fresh children only. [RepairGrowPrefix](Papers/arxiv_2611_05981/RepairGrowPrefix.lean) and [RepairGrowProof](Papers/arxiv_2611_05981/RepairGrowProof.lean) prove `growTree_eq_findTree`, including the tree ordering and the avoided set. |
| Algorithm 3, scan bound | [RepairGrowCost](Papers/arxiv_2611_05981/RepairGrowCost.lean) bounds the search width and forcing tests. [RepairMatchCost](Papers/arxiv_2611_05981/RepairMatchCost.lean) bounds the matching-table scans. [RepairLoopCost](Papers/arxiv_2611_05981/RepairLoopCost.lean) and [RepairCost](Papers/arxiv_2611_05981/RepairCost.lean) combine the two charges with the loop bound and prove `measuredRepair_eq` and `measuredRepair_polynomial`. |
| Algorithm 3, transitions | [RepairState](Papers/arxiv_2611_05981/RepairState.lean), [RepairMove](Papers/arxiv_2611_05981/RepairMove.lean) and [RepairInvariant](Papers/arxiv_2611_05981/RepairInvariant.lean) define the state and prove its invariants. [RepairRemoval](Papers/arxiv_2611_05981/RepairRemoval.lean) bounds the cost in variables of a rematch. [RepairLoop](Papers/arxiv_2611_05981/RepairLoop.lean) proves termination in at most $n+\lfloor n/2\rfloor$ updates. [RepairTarget](Papers/arxiv_2611_05981/RepairTarget.lean) proves the target is a repair at completion. |
| Lemma 7.11(i) | [RepairCounts](Papers/arxiv_2611_05981/RepairCounts.lean) gives the three small-set tests. [RepairBlockedMark](Papers/arxiv_2611_05981/RepairBlockedMark.lean), [RepairBlockedCount](Papers/arxiv_2611_05981/RepairBlockedCount.lean) and [RepairBlockedRate](Papers/arxiv_2611_05981/RepairBlockedRate.lean) estimate the clause marks and their tails. [RepairBlockedDeletion](Papers/arxiv_2611_05981/RepairBlockedDeletion.lean) proves the deletion inequality. [RepairBlocked](Papers/arxiv_2611_05981/RepairBlocked.lean) sums over avoided sets. [RepairBlockedForced](Papers/arxiv_2611_05981/RepairBlockedForced.lean) treats the isolated-root density. [RepairBlockedView](Papers/arxiv_2611_05981/RepairBlockedView.lean) and [RepairTreeView](Papers/arxiv_2611_05981/RepairTreeView.lean) relate the marks to a lack of singleton or general complete trees. |
| Lemma 7.11(ii) | [RepairForcingBag](Papers/arxiv_2611_05981/RepairForcingBag.lean) counts occurrences. [RepairForcingCount](Papers/arxiv_2611_05981/RepairForcingCount.lean), [RepairForcingMoment](Papers/arxiv_2611_05981/RepairForcingMoment.lean) and [RepairForcingRate](Papers/arxiv_2611_05981/RepairForcingRate.lean) give the single-clause, exponential and scalar estimates. [RepairForcing](Papers/arxiv_2611_05981/RepairForcing.lean) proves the simultaneous bound for all sets in the specified size range. |
| Lemma 7.11(iii) | [RepairLinkScore](Papers/arxiv_2611_05981/RepairLinkScore.lean) bounds each clause's contribution, allowing arbitrary new signs on omitted clauses. [RepairLinkMoment](Papers/arxiv_2611_05981/RepairLinkMoment.lean) and [RepairLinkUnion](Papers/arxiv_2611_05981/RepairLinkUnion.lean) give the moment and union bounds. These three tests are used directly on retagged draws. The separate independent superformula formulation in the paper is not required here. |
| Lemma 7.12 | [RepairSize](Papers/arxiv_2611_05981/RepairSize.lean) supplies the eventual numerical estimates. [RepairCounting](Papers/arxiv_2611_05981/RepairCounting.lean) bounds the size of the working set. [RepairBudget](Papers/arxiv_2611_05981/RepairBudget.lean) rules out the failure branch under the three tests. [RepairAlgorithm](Papers/arxiv_2611_05981/RepairAlgorithm.lean) proves `repair_correct` and `repair_good` for the sorted algorithm. |
| Lemma 7.4 | [RepairView](Papers/arxiv_2611_05981/RepairView.lean) and [RepairViewStationary](Papers/arxiv_2611_05981/RepairViewStationary.lean) show that retagging retained clauses at the walk endpoint and marking omitted clauses as false preserves the Poisson law. [RepairTransfer](Papers/arxiv_2611_05981/RepairTransfer.lean) and [RepairFailure](Papers/arxiv_2611_05981/RepairFailure.lean) transfer the counts through the actual repair procedure. [RepairThin](Papers/arxiv_2611_05981/RepairThin.lean) handles a vanishing fraction of unforced roots. `Connectivity.eventual_unforced_repair` holds in the restricted range. `LocalRepair.eventual_repair_of_comparison` covers the full repair range subject to the one-root comparison. |
| Lemma 7.13 | [RepairDistance](Papers/arxiv_2611_05981/RepairDistance.lean) proves the simultaneous path length bound for nearby solutions. [RepairDistanceSupport](Papers/arxiv_2611_05981/RepairDistanceSupport.lean), [RepairDistanceMean](Papers/arxiv_2611_05981/RepairDistanceMean.lean), [RepairDistanceRisk](Papers/arxiv_2611_05981/RepairDistanceRisk.lean) and [RepairDistanceRate](Papers/arxiv_2611_05981/RepairDistanceRate.lean) transfer the small-set guarantee to a single uniform solution. [RepairDistanceLaw](Papers/arxiv_2611_05981/RepairDistanceLaw.lean) proves both probability bounds in the unforced range. [RepairDistancePacking](Papers/arxiv_2611_05981/RepairDistancePacking.lean) and [ConnectivityComparison](Papers/arxiv_2611_05981/ConnectivityComparison.lean) give conditional versions at higher densities. |
| Unforced-root range | [EscapeUnforcedScore](Papers/arxiv_2611_05981/EscapeUnforcedScore.lean) checks whether a single flip is available. [EscapeUnforcedDensity](Papers/arxiv_2611_05981/EscapeUnforcedDensity.lean) and [EscapeUnforced](Papers/arxiv_2611_05981/EscapeUnforced.lean) establish the score mean, concentration and local update hypotheses for the larger restricted range. |
| Lemma 3.3 in the unforced range | [RepairStarTree](Papers/arxiv_2611_05981/RepairStarTree.lean) chooses distinct unforced leaves for all clauses forcing a root. [RepairStarLoss](Papers/arxiv_2611_05981/RepairStarLoss.lean) charges failure to excessive root degree or to a clause with too few leaves. [RepairStarMass](Papers/arxiv_2611_05981/RepairStarMass.lean) and [RepairStarRate](Papers/arxiv_2611_05981/RepairStarRate.lean) bound the charge for a fresh occurrence. [RepairStarCharge](Papers/arxiv_2611_05981/RepairStarCharge.lean), [RepairStarMean](Papers/arxiv_2611_05981/RepairStarMean.lean) and [RepairStarPacking](Papers/arxiv_2611_05981/RepairStarPacking.lean) prove `eventual_star_packing` for the finite Poisson draw. |
| Algorithm 2, scan bound | [ConnectCostScan](Papers/arxiv_2611_05981/ConnectCostScan.lean) and [ConnectCostVerify](Papers/arxiv_2611_05981/ConnectCostVerify.lean) count walks and verification. [ConnectCostTable](Papers/arxiv_2611_05981/ConnectCostTable.lean) and [ConnectCostJoin](Papers/arxiv_2611_05981/ConnectCostJoin.lean) cache the intermediate calls. [ConnectCost](Papers/arxiv_2611_05981/ConnectCost.lean) proves `counted_connect` with at most $2b$ repair and $b+1$ routing calls. [RouteCost](Papers/arxiv_2611_05981/RouteCost.lean) bounds the latter on success and failure. |
| Algorithm 2 | [Connect](Papers/arxiv_2611_05981/Connect.lean) establishes path assembly. [ConnectAlgorithm](Papers/arxiv_2611_05981/ConnectAlgorithm.lean) implements `connect` with a repair parameter and proves `connect_correct`. [ConnectTransferWalks](Papers/arxiv_2611_05981/ConnectTransferWalks.lean) proves `ConnectEvents.connect_of_good`, including the sharper bound $2t+b\rho n$ on good runs. [ConnectProbability](Papers/arxiv_2611_05981/ConnectProbability.lean) relates verified returns to good runs. [ConnectAlgorithmWitness](Papers/arxiv_2611_05981/ConnectAlgorithmWitness.lean) exhibits a good run between distinct solutions with one clause. |
| Proof of Theorem 1.1 | [ConnectTransferEvents](Papers/arxiv_2611_05981/ConnectTransferEvents.lean) and [ConnectTransferMean](Papers/arxiv_2611_05981/ConnectTransferMean.lean) separate original-draw failures from the Poisson terms. [ConnectTransferBound](Papers/arxiv_2611_05981/ConnectTransferBound.lean) and [ConnectTransfer](Papers/arxiv_2611_05981/ConnectTransfer.lean) bound the mean error. [ConnectAsymptoticRate](Papers/arxiv_2611_05981/ConnectAsymptoticRate.lean) and [ConnectAsymptotic](Papers/arxiv_2611_05981/ConnectAsymptotic.lean) prove `eventual_connectBound`. [ConnectivityDensity](Papers/arxiv_2611_05981/ConnectivityDensity.lean) proves `eventual_density` for each $\gamma\le1$. |

The full ranges of Lemmas 7.7(ii) and 7.9 still need the marked flow
construction and mean estimate. The full ranges of Lemmas 7.4 and 7.13
still need the forward exploration comparison. The proof follows a different
probability argument for Lemma 7.11. It bounds simultaneous failures directly
at the retagged endpoint of the walk.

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
- The earlier isolated-root proof counts roots untouched by any clause with one
  or two true literals. Their expected number is at least $n\exp(-mk^3/(n2^k))$,
  by summing the incidence probabilities and applying a tangent bound to the
  exponential. At the stated density this is at least $n/\sqrt{k}$, which
  eventually exceeds $4\eta n$. The argument does not assume independence
  of the scores of different roots.
- The unforced-root proof counts variables that are the unique true literal
  of no clause. A flip there is legal. Their mean count is at least
  $n(\ln k)^{10}/k$ in the stated range. Write $s=\lfloor(\ln k)^6\rfloor$.
  A root with fewer than $s$ forcing clauses can use a distinct unforced
  leaf in each if each clause contains at least $s$ such variables. The
  expected loss on draws with enough unforced variables is at most $n/32$.
  The lower-tail estimate and structural tests each cost at most another
  $n/32$. This gives the $7n/8$ mean needed for the packing estimate without
  assuming independence of trees at different roots.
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
