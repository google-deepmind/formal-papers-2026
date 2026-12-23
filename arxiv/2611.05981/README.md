# Single-Variable Connectivity in Random $k$-SAT

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Lean 4 formalization of [arXiv:2611.05981v1](https://arxiv.org/abs/2611.05981v1).**
[ConnectivityTime](Papers/arxiv_2611_05981/ConnectivityTime.lean) proves
`Connectivity.algorithmic_connectivity`, Theorem 1.1 at the full stated density
$$0\le m/n\le (2^k/k)\bigl(\ln k+\ln\ln k+\gamma_*-(\ln\ln k)^{-1/16}\bigr).$$
For sufficiently large $k$ and then sufficiently large $n$, the probability
over formulas is at least $1-1/n$. On this event the formula is satisfiable,
the algorithm succeeds with probability at least $1-1/n$ over the uniform
endpoints and the random tape, and the giant component has the stated
connected subset. The theorem gives an absolute polynomial time exponent,
a linear flip bound and a polynomial number of fair bits. For each fixed
width, the walk multiplier, block count and tree limit are fixed integers.
[ConnectivityUniform](Papers/arxiv_2611_05981/ConnectivityUniform.lean) also
proves `Connectivity.uniform_connectivity`, with no supplied loop parameters
and absolute polynomial bounds on time and bit count.
[RAMLocal](Papers/arxiv_2611_05981/RAMLocal.lean) proves
`RepairRAM.local_connectivity`, Theorem 1.3(a,b). One set of solutions has
both the linear time reversal guarantee and the quadratic time local path
guarantee. [CoreTransition](Papers/arxiv_2611_05981/CoreTransition.lean)
proves `CoreLaw.transition`, all of Theorem 1.3, including the rigidity side
and a component mass bound. [ShatterTheorem](Papers/arxiv_2611_05981/ShatterTheorem.lean)
proves Theorems 8.2 and 1.4 for the full shattering interval.
[ReconstructionOnset](Papers/arxiv_2611_05981/ReconstructionOnset.lean)
proves `Reconstruction.reconstruction_onset`, Theorem 1.2, including the
first-onset formula. [DensityExamples](Papers/arxiv_2611_05981/DensityExamples.lean) and [MainExamples](Papers/arxiv_2611_05981/MainExamples.lean)
prove `Instances.main_instances`. At every sufficiently large width and size,
one draw with $m=n$ witnesses connectivity and looseness together. A second
draw with $m>n$ witnesses rigidity and shattering together, with positive
step and energy cutoffs. The corresponding reconstruction parameters are
zero and strictly positive, respectively.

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

The declarations in this table are relative to `Papers.arxiv_2611_05981`.

| Paper | Main declaration | Guarantee |
| --- | --- | --- |
| Theorem 1.1, connectivity | [`Connectivity.uniform_connectivity`](Papers/arxiv_2611_05981/ConnectivityUniform.lean) and [`Connectivity.algorithmic_connectivity`](Papers/arxiv_2611_05981/ConnectivityTime.lean) | Both probability bounds, verified paths with a linear flip budget, the intrinsic diameter bound and polynomial time. |
| Theorem 1.2, reconstruction | [`Reconstruction.reconstruction_onset`](Papers/arxiv_2611_05981/ReconstructionOnset.lean) | The two density ranges, prediction from outside a fixed ball and the asymptotic formula for the threshold. |
| Theorem 1.3, looseness and rigidity | [`CoreLaw.transition`](Papers/arxiv_2611_05981/CoreTransition.lean) | [Local reversal and routing](Papers/arxiv_2611_05981/RAMLocal.lean) on the same set of solutions below the window, and [rigidity](Papers/arxiv_2611_05981/CoreTheorem.lean) above it. |
| Theorem 1.4, shattering | [`Shatter.shattering`](Papers/arxiv_2611_05981/ShatterTheorem.lean) | Linear step and energy cutoffs and an exponentially small mass bound. [Geometry](Papers/arxiv_2611_05981/Geometry.lean) gives the partition and barrier implications. |

The machine proof of Theorem 1.1 gives an absolute polynomial exponent.
The separate scan and RAM estimates in [Section 7](#section-7) describe the
cost of the individual procedures in the paper's proof.
[SparseConnectivity](Papers/arxiv_2611_05981/SparseConnectivity.lean) gives the
explicit finite-size bound above.

### Theorem 1.1 in Lean

[ConnectivityTime](Papers/arxiv_2611_05981/ConnectivityTime.lean) measures
success directly as the fraction of bit strings on which a single program
returns a path. `machine_run` handles every valid input, even if the formula
is unsatisfiable. The bound holds for arbitrary integer parameters.
`algorithmic_connectivity` takes the program and exponent before choosing
the width or the size. It uses the fixed-width parameters in Section 7.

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
The separate machine proof below accounts for these operations.

[BitsString](Papers/arxiv_2611_05981/BitsString.lean) defines `FairBits.solve`
on a single block of independent fair bits. Two calls to the verified
procedure suffice. [BitsRank](Papers/arxiv_2611_05981/BitsRank.lean) chooses
each scope and update coordinate by ranking independent bit strings,
breaking ties by label. [BitsDecode](Papers/arxiv_2611_05981/BitsDecode.lean)
proves exact uniformity on the event of no within-row ties.
[BitsCollision](Papers/arxiv_2611_05981/BitsCollision.lean) and
[BitsWidth](Papers/arxiv_2611_05981/BitsWidth.lean) bound the omitted fraction
by $1/(2N)$, where $N$ is the number of ideal tapes.
[BitsRepeat](Papers/arxiv_2611_05981/BitsRepeat.lean) uses the gap of at
least $1/N$ to certainty for each proper success event.
[BitsRun](Papers/arxiv_2611_05981/BitsRun.lean) proves that the two-attempt
algorithm succeeds at least as often as one ideal call on each pair of
endpoints. [BitsBudget](Papers/arxiv_2611_05981/BitsBudget.lean) bounds the tape
length by $2(1+T)(7+3T)(n+m+1)^4$.
[ConnectivityBits](Papers/arxiv_2611_05981/ConnectivityBits.lean) proves
`Connectivity.eventual_fair` with these bits at the full endpoint.

For a fixed sufficiently large width, the walk multiplier $T$ and block count
$b$ can be chosen independently of $n,m$. With probability at least $1-1/n$
over the formula, the formula has a solution and the probability of success
over two independent uniform solutions and the algorithm's randomness is at
least $1-1/n$. The length budget is $(2T+2b)n$ for positive clause counts and
$n$ for the empty formula. [GiantComponent](Papers/arxiv_2611_05981/GiantComponent.lean) and [TypicalConnectivity](Papers/arxiv_2611_05981/TypicalConnectivity.lean) give a
connected ball of relative size at least $1-1/n$ and intrinsic diameter at most
twice the length budget.

### Machine model for the runtime proof

[PolyMachine](Papers/arxiv_2611_05981/PolyMachine.lean) defines an executable
first-order language over binary trees. Programs read the input, construct
and project pairs, write the empty value, compare trees, branch, compose
and fold over a list. Each instruction pays for dispatch and copying the
result. Structural comparison pays a quadratic cost in the combined
length of the operands. A fold pays for forming the complete input to
each execution of its body.

[PolyWorld](Papers/arxiv_2611_05981/PolyWorld.lean) and
[PolyData](Papers/arxiv_2611_05981/PolyData.lean) define `Time.Fast`.
For an indexed family of inputs this asserts the existence of **one**
program and **one** polynomial exponent. For Theorem 1.1, the program reads
only the specified input tree. Its read-only store is empty. The local
algorithm in Theorem 1.3(a) uses the same language with a store built from
the formula and starting assignment. [PolyFold](Papers/arxiv_2611_05981/PolyFold.lean)
proves the rule for a scan from a size bound for every accumulator and
a uniform program for updating it. [PolyLoop](Papers/arxiv_2611_05981/PolyLoop.lean)
implements iteration and arithmetic on unary integers.
[PolyArray](Papers/arxiv_2611_05981/PolyArray.lean) materializes every
entry of a finite table and implements lookup by scanning a list.
[PolySort](Papers/arxiv_2611_05981/PolySort.lean) proves the cost of
insertion sort given the comparison program.
[PolyBag](Papers/arxiv_2611_05981/PolyBag.lean) through
[PolyChoice](Papers/arxiv_2611_05981/PolyChoice.lean) implement the
operations on multisets and finite sets, including removal of duplicates
when forming a set. These bounds concern evaluation in this language.
They make no claim about the speed of the Lean compiler or interpreter.

[TimeRepair](Papers/arxiv_2611_05981/TimeRepair.lean) proves
`Time.Fast.rule` for the entire repair call. The bound allows the scale
to include $(k+1)^{\mathrm{limit}}$, a constant for each fixed width.
[TimeFrontier](Papers/arxiv_2611_05981/TimeFrontier.lean) replaces the
recursive search with a provably equivalent breadth-first computation,
with at most $(k+1)^r$ distinct candidates at depth $r$ from a single root.
[TimeAccept](Papers/arxiv_2611_05981/TimeAccept.lean) checks every condition
on a completed tree. [TimeExchange](Papers/arxiv_2611_05981/TimeExchange.lean)
and [TimeMatching](Papers/arxiv_2611_05981/TimeMatching.lean) implement
the dynamic program, path comparisons, exchanges and both augmentations.
[TimeFuel](Papers/arxiv_2611_05981/TimeFuel.lean) bounds forest size by
the number of inspections on every trace, including failure.

[TimeConnect](Papers/arxiv_2611_05981/TimeConnect.lean) combines
the augmented formula, walks, repairs, route construction and path
verification. [TimeRank](Papers/arxiv_2611_05981/TimeRank.lean) computes the
keys' ranks, selected scopes and signs, including ties.
[TimeSplit](Papers/arxiv_2611_05981/TimeSplit.lean) implements the offsets for
reading blocks and rows. [TimeSolve](Papers/arxiv_2611_05981/TimeSolve.lean)
combines the parser with both trials.
[TimeProgram](Papers/arxiv_2611_05981/TimeProgram.lean) proves that a single
program on the explicit header, clauses, assignments and bit string
computes exactly `FairBits.solve` within
$((2+k+\mathrm{limit}+b+T+(k+1)^{\mathrm{limit}})(n+m+1))^D$ ticks.
All naturals use unary encoding, scopes are sorted and signs outside the
scope are padded with false. The output is failure or a list of coordinates.
For fixed $k$, the constants $T,b$ are existential and the tree limit is
$\lfloor(\ln k)^6\rfloor$. The machine reads the three integers.

### A uniform algorithm without supplied loop parameters

[TimeTune](Papers/arxiv_2611_05981/TimeTune.lean) tries the integer triples
$(r,b,T)$ in $[0,n]^3$ with $(k+1)^r\le n$ and keeps the shortest verified
return. [TimeGuard](Papers/arxiv_2611_05981/TimeGuard.lean) caps powers at
$n+1$ so that rejected parameters also cost polynomial time.
[TimeAbsolute](Papers/arxiv_2611_05981/TimeAbsolute.lean) proves that a single
program implements `Time.tune` on dimensions, clauses, endpoints and a
single bit string, with at most $(n+m+1)^{10}$ bits and $(n+m+1)^D$ ticks
for an absolute $D$.

[TimePrefix](Papers/arxiv_2611_05981/TimePrefix.lean) proves that the prefix
seen by each attempt is uniform. No independence between attempts is
needed. For each sufficiently large width, eventually the admissible triples
include the one from the fixed-parameter proof.
[ConnectivityUniform](Papers/arxiv_2611_05981/ConnectivityUniform.lean)
counts only returns of length at most the linear budget as successes.
Longer paths can be returned on exceptional inputs. Every returned path
is verified. In the fixed-parameter version the length limit holds on all
runs.

### Proof of the full density range

[SoftFieldCritical](Papers/arxiv_2611_05981/SoftFieldCritical.lean) defines $\gamma_*$ as the infimum of the parameters
with bounded mass iterates from the frozen boundary. Its bound
$\gamma_*\le1$ places the full endpoint inside both the counting and repair
ranges. [ConnectivityReduction](Papers/arxiv_2611_05981/ConnectivityReduction.lean) and [ConnectivityRun](Papers/arxiv_2611_05981/ConnectivityRun.lean) reduce success to escape
and repair. [ConnectivityFlow](Papers/arxiv_2611_05981/ConnectivityFlow.lean) expresses escape in terms of a local update.
[ConnectivityPacking](Papers/arxiv_2611_05981/ConnectivityPacking.lean) and [ConnectivityComparison](Papers/arxiv_2611_05981/ConnectivityComparison.lean) reduce repair to finding
small complete forcing trees in the finite Poisson draw.

[ExploreComparison](Papers/arxiv_2611_05981/ExploreComparison.lean) proves the one-root comparison for these trees, and
[RepairFull](Papers/arxiv_2611_05981/RepairFull.lean) proves the resulting packing and repair estimates.
`Connectivity.eventual_endpoint_of_flow` in [ConnectivityFull](Papers/arxiv_2611_05981/ConnectivityFull.lean) therefore
needs only `Escape.FlowInput` for positive clause counts.
[ConnectivityJoint](Papers/arxiv_2611_05981/ConnectivityJoint.lean) also gives a direct check of both local inputs for $m=n$.
[ConnectivityIsolated](Papers/arxiv_2611_05981/ConnectivityIsolated.lean) and [ConnectivityExample](Papers/arxiv_2611_05981/ConnectivityExample.lean) retain the earlier radius-one
argument and the three-variable example for `Connectivity.FlowAndRepair`.

[ConnectivityPlanted](Papers/arxiv_2611_05981/ConnectivityPlanted.lean) proves
`Connectivity.eventual_endpoint_of_mean`. The reduction uses the transition
matrix and score of Algorithm 1 from [ConnectivityReveal](Papers/arxiv_2611_05981/ConnectivityReveal.lean).
[PruneResult](Papers/arxiv_2611_05981/PruneResult.lean) discharges the clause-pruning hypothesis.

[NeighborhoodPlanted](Papers/arxiv_2611_05981/NeighborhoodPlanted.lean)
proves `Neighborhood.eventual_planted_mean` for the entire range.
For one depth $L+1$ and retention probability, the expected sum of the
scores in the retained Poisson draw is at least $32768\,n(\ln k)^8/k$ for
every starting assignment. The concentration step is in
[RevealFlow](Papers/arxiv_2611_05981/RevealFlow.lean).
[SoftFieldEndpoint](Papers/arxiv_2611_05981/SoftFieldEndpoint.lean) and
[TreeFlowGain](Papers/arxiv_2611_05981/TreeFlowGain.lean) give at least twice the
required mean per root for the ordered active tree.
[TreeCountBits](Papers/arxiv_2611_05981/TreeCountBits.lean) proves the comparison
with the actual update on each matching tree.
[NeighborhoodSimulation](Papers/arxiv_2611_05981/NeighborhoodSimulation.lean)
explores the finite formula. Its error combined with the outer degree
cutoff is at most $1/k$ per root for sufficiently large $n$.

[EscapeTolerance](Papers/arxiv_2611_05981/EscapeTolerance.lean) and [ConnectivityTolerance](Papers/arxiv_2611_05981/ConnectivityTolerance.lean) allow the tree tolerance
to vary with the width. The Hamming ball estimate in [EscapeThreshold](Papers/arxiv_2611_05981/EscapeThreshold.lean)
permits $\eta=8192(\ln k)^8/k$. At the lower density $m/n\le(2^k/k)(\ln k-8\ln\ln k-\ln 32768)$,
a legal single-variable move already supplies the required expected flow
$4\eta n$. The bound on the ball and the repair proof use the same
$\rho=k^{-100\lceil(\ln k)^6\rceil}$.

## Section map

Declaration names below are relative to `Papers.arxiv_2611_05981`.

### Sections 1–3 and Appendix A

| Source | Lean correspondence |
| --- | --- |
| Model and Definition 2.1 | [Basic](Papers/arxiv_2611_05981/Basic.lean) defines `Clause`, `Formula`, `Satisfies`, `solutions` and `delta`. [RandomFormula](Papers/arxiv_2611_05981/RandomFormula.lean) gives the uniform indexed draw `FormulaDraw`, `sum_drawMass` and `firstMoment`. [ForcingTree](Papers/arxiv_2611_05981/ForcingTree.lean) defines `restrictedFactorGraph`. |
| Definition 2.2 | [PoissonSupport](Papers/arxiv_2611_05981/PoissonSupport.lean) defines `PoissonSupport.law` and `PoissonSupport.formula`. The count and partner marginals, clause widths, unique true literals and exact counts are proved. |
| Definition 2.3 | [PoissonTree](Papers/arxiv_2611_05981/PoissonTree.lean) constructs `PoissonTree.ordinary`, `PoissonTree.planted` and `PoissonTree.one`, their finite truncations, and the sign correspondence `PoissonTree.plantedSigns`. [BallLimitForward](Papers/arxiv_2611_05981/BallLimitForward.lean) proves independent Poisson thinning at every finite set of addresses for both planted and one-true trees. |
| Lemma 2.4 | [BallConvergence](Papers/arxiv_2611_05981/BallConvergence.lean) proves `BallLimit.marked_ball_limit` for bounded functions of rooted isomorphism classes. [BallTests](Papers/arxiv_2611_05981/BallTests.lean) states the joint total variation and empirical bounds in `BallConvergence`. [BallLimitEncode](Papers/arxiv_2611_05981/BallLimitEncode.lean) identifies the fixed-assignment and joint planted draws. [BallLimitSupport](Papers/arxiv_2611_05981/BallLimitSupport.lean) transfers the one-true law to the support model. |
| Lemma 2.5 | [Sampling](Papers/arxiv_2611_05981/Sampling.lean) proves `samplingWithoutReplacement` and specializes it to agreement sets. |
| Lemma 2.6 | [Concentration](Papers/arxiv_2611_05981/Concentration.lean) proves `ClauseCount.fixed`, `ClauseCount.poisson` and the discrete version `ClauseCount.poisson_discrete`. |
| Lemma 2.7 | [BallSensitivity](Papers/arxiv_2611_05981/BallSensitivity.lean) relates radius-$2r$ walks to ball membership and proves `truncatedBall_card`, `coveringRoots_card`, `ballSensitivity` and `ballSensitivity_sum`. |
| Lemma 2.8 and Appendix A | [CountThreshold](Papers/arxiv_2611_05981/CountThreshold.lean) proves `eventual_cutoff_lower_of_tendsto` for the full vanishing-slack range. [WeightedFourier](Papers/arxiv_2611_05981/WeightedFourier.lean) evaluates the Walsh expansion and clause moments. [WeightedCounts](Papers/arxiv_2611_05981/WeightedCounts.lean) factors the moments of the weighted solution counts. [WeightedRatio](Papers/arxiv_2611_05981/WeightedRatio.lean) proves the ratio estimate. [WeightedVariance](Papers/arxiv_2611_05981/WeightedVariance.lean) applies Chebyshev and Markov. [WeightedOverlap](Papers/arxiv_2611_05981/WeightedOverlap.lean) proves `Weighted.deviation_eq` and `Weighted.cutoff_of_overlap`. [OverlapFull](Papers/arxiv_2611_05981/OverlapFull.lean) proves `Weighted.eventual_overlap` and both conclusions of `solution_count_lower` for arbitrary vanishing slack. |
| Appendix A at the connectivity endpoint | [ConnectivityOverlap](Papers/arxiv_2611_05981/ConnectivityOverlap.lean) proves the normalized second-moment identity, bounds the relative variance by the exponential overlap mean, and proves `Connectivity.eventual_endpoint_overlap`. To get a strict inequality, it uses the estimate at $m+1$ and a diagonal pair. |
| Appendix A, central overlaps | [OverlapBasic](Papers/arxiv_2611_05981/OverlapBasic.lean) and [OverlapIdentity](Papers/arxiv_2611_05981/OverlapIdentity.lean) group Walsh products by degree. [OverlapRecurrence](Papers/arxiv_2611_05981/OverlapRecurrence.lean) bounds their averages over samples without replacement. [OverlapMoment](Papers/arxiv_2611_05981/OverlapMoment.lean) proves the moment estimates by flipping a coordinate. [OverlapScale](Papers/arxiv_2611_05981/OverlapScale.lean), [OverlapCentral](Papers/arxiv_2611_05981/OverlapCentral.lean) and [OverlapPairs](Papers/arxiv_2611_05981/OverlapPairs.lean) bound the exponential error. |
| Appendix A, remaining pairs | [OverlapAgreement](Papers/arxiv_2611_05981/OverlapAgreement.lean) sums the Walsh expansion away from near agreement. [OverlapNear](Papers/arxiv_2611_05981/OverlapNear.lean) bounds the number of near pairs by a generating function. [OverlapDensity](Papers/arxiv_2611_05981/OverlapDensity.lean) verifies the density estimates. [OverlapBound](Papers/arxiv_2611_05981/OverlapBound.lean) proves the row-sum argument and the specialization `Weighted.connectivity_overlap` used in Theorem 1.1. |
| Lemma 2.9 and Appendix A | [Transfer](Papers/arxiv_2611_05981/Transfer.lean) proves `uniformTransfer_moment`. [RandomFormula](Papers/arxiv_2611_05981/RandomFormula.lean) and [Pair](Papers/arxiv_2611_05981/Pair.lean) prove `fixedAssignmentTransfer`, `fixedPairTransfer`, `poissonAssignmentTransfer` and `poissonPairTransfer`, with `secondMoment_le` and `poisson_at_mean`. |
| Definition 3.1 and Observation 3.2 | [Basic](Papers/arxiv_2611_05981/Basic.lean) defines `sat` and `Forces`. [ForcingTree](Papers/arxiv_2611_05981/ForcingTree.lean) defines `ForcingTree.Complete` and proves `ForcingTree.flip_complete_tree`. The pruning step in Lemma 3.3 is `ForcingTree.prune`. |
| Lemma 3.3, recursion | [ForcingDriftScale](Papers/arxiv_2611_05981/ForcingDriftScale.lean), [ForcingDriftLog](Papers/arxiv_2611_05981/ForcingDriftLog.lean) and [ForcingDrift](Papers/arxiv_2611_05981/ForcingDrift.lean) bound the logarithmic update. [ForcingDriftDepth](Papers/arxiv_2611_05981/ForcingDriftDepth.lean) and [ForcingDriftSuccess](Papers/arxiv_2611_05981/ForcingDriftSuccess.lean) bound the depth to a large success probability. [ForcingDriftWeight](Papers/arxiv_2611_05981/ForcingDriftWeight.lean) and [ForcingDriftSize](Papers/arxiv_2611_05981/ForcingDriftSize.lean) prove `ForcingDrift.eventual_recurrence`. |
| Lemma 3.3, forward tree | [ForwardForcing](Papers/arxiv_2611_05981/ForwardForcing.lean) formalizes first-success selection and the size moment. [ForwardForcingPoisson](Papers/arxiv_2611_05981/ForwardForcingPoisson.lean) gives the countable Poisson law and proves both recursions. [ForwardForcingSmall](Papers/arxiv_2611_05981/ForwardForcingSmall.lean) proves `ForwardForcing.eventual_small_tree`, with success probability at least $15/16$ and depth at most $26\ln k$. |
| Lemma 3.3, finite neighborhoods | [RepairHighRoots](Papers/arxiv_2611_05981/RepairHighRoots.lean), [RepairHighMark](Papers/arxiv_2611_05981/RepairHighMark.lean), [RepairHighRate](Papers/arxiv_2611_05981/RepairHighRate.lean) and [RepairHighMean](Papers/arxiv_2611_05981/RepairHighMean.lean) bound the expected number of roots near high degrees by $n/64$. [RepairCycles](Papers/arxiv_2611_05981/RepairCycles.lean) counts cycles by dense sets in the original draw. [RepairLocalLimit](Papers/arxiv_2611_05981/RepairLocalLimit.lean) combines these charges to obtain `eventual_root_risk` with total cost at most $n/32$. |
| Lemma 3.3, concentration and avoidance | [RepairAvoidScore](Papers/arxiv_2611_05981/RepairAvoidScore.lean) and [RepairAvoidTrees](Papers/arxiv_2611_05981/RepairAvoidTrees.lean) turn a one-true neighborhood score into a family of complete trees with bounded congestion. [RepairAvoidTail](Papers/arxiv_2611_05981/RepairAvoidTail.lean) proves the packing estimate from its mean. [RepairAvoidRoot](Papers/arxiv_2611_05981/RepairAvoidRoot.lean) and [RepairAvoidMean](Papers/arxiv_2611_05981/RepairAvoidMean.lean) reduce that mean to a fixed-root tree probability and the average structural error. [RepairAvoid](Papers/arxiv_2611_05981/RepairAvoid.lean) proves simultaneous set avoidance and preservation after arbitrary deletions. |
| Lemma 3.3, exposure of forcing clauses | [RowSplitMark](Papers/arxiv_2611_05981/RowSplitMark.lean), [RowSplitCounts](Papers/arxiv_2611_05981/RowSplitCounts.lean) and [RowSplit](Papers/arxiv_2611_05981/RowSplit.lean) derive the Poisson count and conditional clause law for a fresh variable, allowing repeated occurrences. [RowLabels](Papers/arxiv_2611_05981/RowLabels.lean) and [RowLabelsBound](Papers/arxiv_2611_05981/RowLabelsBound.lean) bound collisions among the other variables in these clauses. [RowPrice](Papers/arxiv_2611_05981/RowPrice.lean) sums the probabilities of distinct multisets of clauses. |
| Lemma 3.3, constructing the witness | [RowAttachBase](Papers/arxiv_2611_05981/RowAttachBase.lean), [RowAttach](Papers/arxiv_2611_05981/RowAttach.lean) and [RowWitness](Papers/arxiv_2611_05981/RowWitness.lean) assemble a complete forcing tree from disjoint subtrees, with bounds on depth and size. [RowChildren](Papers/arxiv_2611_05981/RowChildren.lean) handles first-success selection and reserves variables for unexplored branches. |
| Lemma 3.3, finite comparison | [ExploreTrial](Papers/arxiv_2611_05981/ExploreTrial.lean) and [ExploreEvent](Papers/arxiv_2611_05981/ExploreEvent.lean) compose the comparisons for bounded tests. [ExplorePartition](Papers/arxiv_2611_05981/ExplorePartition.lean), [ExploreReveal](Papers/arxiv_2611_05981/ExploreReveal.lean), [ExploreCut](Papers/arxiv_2611_05981/ExploreCut.lean) and [ExploreBranch](Papers/arxiv_2611_05981/ExploreBranch.lean) combine row exposure, truncation and collision errors. [ExploreStep](Papers/arxiv_2611_05981/ExploreStep.lean) inducts on depth with a uniform exploration budget. [ExploreComparison](Papers/arxiv_2611_05981/ExploreComparison.lean) applies the size cutoff and proves `LocalRepair.eventual_forward_comparison`. |
| Lemma 3.3 applied in Section 7 | [RepairPacking](Papers/arxiv_2611_05981/RepairPacking.lean) compares the exponential scales. [RepairMean](Papers/arxiv_2611_05981/RepairMean.lean) verifies the forcing mean and depth range. [RepairFull](Papers/arxiv_2611_05981/RepairFull.lean) proves `LocalRepair.eventual_packing` and `eventual_avoidance` for the signed Poisson formula used by the walk. For each fixed assignment the guarantee is simultaneous over all subformulas and allowed forbidden sets. |
| Lemma 3.3, arbitrary intensities | [SupportAvoidance](Papers/arxiv_2611_05981/SupportAvoidance.lean) proves `PoissonSupport.small_complete_forcing_trees` for `PoissonSupport.law`. [SupportRows](Papers/arxiv_2611_05981/SupportRows.lean) and [SupportCombine](Papers/arxiv_2611_05981/SupportCombine.lean) derive the law of the observed lists from infinite streams. [SupportIntensity](Papers/arxiv_2611_05981/SupportIntensity.lean) identifies the one-true restriction. [SupportTilt](Papers/arxiv_2611_05981/SupportTilt.lean) and [SupportPacking](Papers/arxiv_2611_05981/SupportPacking.lean) change the Poisson mean and recover the claimed exponent. [SupportIndexed](Papers/arxiv_2611_05981/SupportIndexed.lean) transfers tree witnesses to the original numbering of occurrences. |
| Lemma 3.4 | [AveragingSigns](Papers/arxiv_2611_05981/AveragingSigns.lean) proves `averagingLiteralSigns_pinned` and `averagingLiteralSigns`. |
| Lemma 3.5 | [ObstructionBound](Papers/arxiv_2611_05981/ObstructionBound.lean) proves `Obstruction.obstructed_forcing_trees` with the two stated errors. [ObstructionMass](Papers/arxiv_2611_05981/ObstructionMass.lean) identifies the expectation. [ObstructionResample](Papers/arxiv_2611_05981/ObstructionResample.lean) pins the forced variables. [ObstructionRoots](Papers/arxiv_2611_05981/ObstructionRoots.lean) preserves a common set of roots across all admissible resamplings. [ObstructionSample](Papers/arxiv_2611_05981/ObstructionSample.lean) gives the lower tail for sampling without replacement. [ObstructionPrefix](Papers/arxiv_2611_05981/ObstructionPrefix.lean) extracts a subset of variables and indexed clauses. [ObstructionSeries](Papers/arxiv_2611_05981/ObstructionSeries.lean) sums over such sets. [ObstructionLoss](Papers/arxiv_2611_05981/ObstructionLoss.lean) transfers the exceptional probability. |

For sufficiently large $k$ and then sufficiently large $n$, the overlap
estimate holds uniformly for $m/n\le 2^k(\ln 2-1/\ln k)+1$. In particular,
the uniform-pair mean of $e^{m|f|}-1$ is at most $1/(10n)$ throughout
the density range of Lemma 2.8. At the endpoint of Theorem 1.1, the bound
is strict. In fact [OverlapRate](Papers/arxiv_2611_05981/OverlapRate.lean) proves that for each $\epsilon>0$ the mean
is at most $\epsilon/n$ for sufficiently large $k$ and then sufficiently
large $n$, uniformly in the clause count up to the endpoint. This follows by
applying the overlap bound to an integer multiple of the clause count.

For Lemma 2.4, [BallShape](Papers/arxiv_2611_05981/BallShape.lean) defines
`Kind` as the quotient of rooted marked factor graphs by isomorphism.
An isomorphism matches clause occurrences as well as variables. It
preserves the root, variable spins, incidences and marks on incidences.
[BallRead](Papers/arxiv_2611_05981/BallRead.lean) proves that reordering the
formula leaves the observed ball unchanged, even with repeated clauses.

[BallLimitExplore](Papers/arxiv_2611_05981/BallLimitExplore.lean) records
a successful exploration of disjoint trees.
[BallRealization](Papers/arxiv_2611_05981/BallRealization.lean) proves
`Realizes.balls` for every list of requested radii. The proof keeps
the original clause indices through each deletion, joins the disjoint
child trees at their parent and checks that the resulting vertices and
clauses form exactly the factor ball. Thus every bounded function of the
observed balls satisfies the agreement condition in
[BallLimitTheorem](Papers/arxiv_2611_05981/BallLimitTheorem.lean).
The bound allows arbitrary values within the prescribed range on collisions.

[BallDraw](Papers/arxiv_2611_05981/BallDraw.lean) proves `tree_integral`,
which identifies the recursive expectation with integration over the
depth-$r$ truncation of the sampled Poisson tree.
[BallTruth](Papers/arxiv_2611_05981/BallTruth.lean) converts the incidence
marks into ordinary signs, planted signs together with the plant, or truth
values for any fixed assignment. In the last case the auxiliary spins
are erased. The two-root bounds are uniform over distinct roots and tests
with a common bound. Taking event indicators gives total variation.
[BallLimitEmpirical](Papers/arxiv_2611_05981/BallLimitEmpirical.lean)
uses the one- and two-root bounds to obtain convergence in probability
of the empirical average. Both conclusions cover fixed and Poisson clause counts.

[BallFinite](Papers/arxiv_2611_05981/BallFinite.lean) translates the
observations at all roots to the finite models. In the ordinary and
planted cases, `ordinary_observations`, `planted_observations` and
`joint_observations` give the exact expectations under the original draw,
conditioning on any fixed assignment, and a uniform plant, respectively.
For the one-true model, `support_joint` and `support_average` state both
limits directly under `PoissonSupport.law`, uniformly in the assignment.

### Sections 4–6

- **Definition 4.1.** [TreeUpdate](Papers/arxiv_2611_05981/TreeUpdate.lean) defines the weights and posterior. For fixed
  child marginals, `TreeUpdate.mean_acceptance`, `TreeUpdate.accepted_degree`
  and `TreeUpdate.acceptance_hasSum` give the sign averages, the accepted Poisson
  degree and the mean acceptance probability $e^{-\lambda}$. [PlantedRecDegree](Papers/arxiv_2611_05981/PlantedRecDegree.lean)
  gives the degree law and the number of compatible sign patterns.
  [PlantedRecIteration](Papers/arxiv_2611_05981/PlantedRecIteration.lean) proves `PlantedRec.distributional_iteration` by
  assembling independent child trees from the pinned boundary. The proof of
  `boundary_count` identifies the root posterior by counting compatible
  assignments on each observation of positive probability.
- **Lemma 4.3.** [PlantedRecLimit](Papers/arxiv_2611_05981/PlantedRecLimit.lean) proves the two scalar envelopes, the
  one-step estimate for all bounded Borel tests vanishing at the endpoints
  and local Lipschitz continuity in weighted total variation and the rate.
  The constant multiplying $u^2/\lambda$ in `one_step_error` is
  $48\beta\exp(6U)\exp(1+4U\exp(6U))$.
- **Algorithm 1 and Theorem 4.8(i).** [RevealRules](Papers/arxiv_2611_05981/RevealRules.lean) uses the child clauses in
  each layer, counts conditional extensions in the descendant subformulas
  and implements the two bottom-up reveal tests. [RevealCoins](Papers/arxiv_2611_05981/RevealCoins.lean) proves the
  independent Bernoulli law on depth-one vertices. [RevealTranscript](Papers/arxiv_2611_05981/RevealTranscript.lean) proves
  that agreeing on the final revealed bits forces the same sequence of
  reveal decisions. Uniform resampling within each resulting class is
  symmetric. [ForestRoute](Papers/arxiv_2611_05981/ForestRoute.lean) and [ForestBall](Papers/arxiv_2611_05981/ForestBall.lean) prove existence of a shortest
  path supported on the disagreements in an acyclic ball. [RevealUpdate](Papers/arxiv_2611_05981/RevealUpdate.lean)
  combines these facts in `Reveal.local_update`, with the boundary and
  exterior fixed. This is a mathematical transition law.
- **Theorem 4.8(ii).** [PruneMask](Papers/arxiv_2611_05981/PruneMask.lean) proves `Reveal.update_prune_ball`
  for every acyclic rooted ball. It identifies the probability of each
  output assignment, keeping all exterior bits fixed. [PruneBridge](Papers/arxiv_2611_05981/PruneBridge.lean)
  and [PruneLive](Papers/arxiv_2611_05981/PruneLive.lean) show that each deleted branch
  meets at most one retained variable. [PruneSwap](Papers/arxiv_2611_05981/PruneSwap.lean) and
  [PruneSupport](Papers/arxiv_2611_05981/PruneSupport.lean) give equality of the child marginals
  by swapping free coordinates. [PruneHistory](Papers/arxiv_2611_05981/PruneHistory.lean) compares
  successive layers, [PruneEnd](Papers/arxiv_2611_05981/PruneEnd.lean) proves equality of the final
  resampling classes, and [PruneCoins](Papers/arxiv_2611_05981/PruneCoins.lean) integrates out the
  discarded retention bits. This includes both endpoints of the coin parameter.
- **Theorem 4.8(iii) and Lemma 4.11.** [RevealMask](Papers/arxiv_2611_05981/RevealMask.lean) transfers
  neighborhoods, solutions and tree tests across the retained indexing.
  [RevealKernel](Papers/arxiv_2611_05981/RevealKernel.lean) proves `Reveal.kernel_updates` on the retained formula.
  [RevealBall](Papers/arxiv_2611_05981/RevealBall.lean) checks that the active ball, including multiplicities, is a
  function of the marked neighborhood. [RevealFlow](Papers/arxiv_2611_05981/RevealFlow.lean) proves that the score
  has the required locality and proves a concentration bound given its mean.
  [PruneResult](Papers/arxiv_2611_05981/PruneResult.lean) proves the score comparison in Lemma 4.11(i)
  for the retained formula. [FlowScoreComparison](Papers/arxiv_2611_05981/FlowScoreComparison.lean) proves the inequality and
  the equality case for a tree ball of an arbitrary formula. [FlowScoreResult](Papers/arxiv_2611_05981/FlowScoreResult.lean)
  proves `FlowScore.eventual_concentration` for the Poisson planted model,
  uniformly in the assignment and the permitted real densities, with
  $b_k=\exp(-40(L+1)\log k)$. [FlowScoreRealize](Papers/arxiv_2611_05981/FlowScoreRealize.lean) realizes each ordered
  tree as an indexed formula. [FlowScoreGain](Papers/arxiv_2611_05981/FlowScoreGain.lean) proves `FlowScore.eventual_flow`
  for the normalized movement of the root under Algorithm 1, averaged over
  the tree, planting and update randomness. [FlowScoreJoint](Papers/arxiv_2611_05981/FlowScoreJoint.lean) gives
  `FlowScore.planted_flow` with a common depth and retention probability
  for both conclusions.
- **Lemma 4.10.** [SoftFieldCampbell](Papers/arxiv_2611_05981/SoftFieldCampbell.lean)
  sums additive marks on a Poisson cloud. [SoftFieldFirst](Papers/arxiv_2611_05981/SoftFieldFirst.lean)
  gives the two first-moment bounds. [SoftFieldBins](Papers/arxiv_2611_05981/SoftFieldBins.lean)
  and [SoftFieldCentral](Papers/arxiv_2611_05981/SoftFieldCentral.lean) give the central mass
  lower bound $1/(10(1+h))$ by grouping the two independent sums into bins.
  [SymmetricMoment](Papers/arxiv_2611_05981/SymmetricMoment.lean) and [SymmetricCentral](Papers/arxiv_2611_05981/SymmetricCentral.lean) give both conclusions for
  every symmetric finite measure supported on the specified interval.
- **Lemma 4.9.** [FlowScoreRecursion](Papers/arxiv_2611_05981/FlowScoreRecursion.lean) proves `FlowScore.actual_recursion`.
  The field law before the test, its restriction to the acceptance interval
  and the independent retention factor are identities of Borel measures.
  [FlowScoreVolume](Papers/arxiv_2611_05981/FlowScoreVolume.lean) relates the marked size bound to the expected number
  of free variables.
- **Finite recursion in Lemma 4.9 and Theorem 4.8(iii).**
  [SoftFieldFinite](Papers/arxiv_2611_05981/SoftFieldFinite.lean) includes the probability that
  the other children are frozen and the marginal cutoff at $T$.
  [SoftFieldPrefix](Papers/arxiv_2611_05981/SoftFieldPrefix.lean) controls the accumulated
  truncation error up to escape. [SoftFieldTarget](Papers/arxiv_2611_05981/SoftFieldTarget.lean)
  chooses the first depth attaining the target and the retention probability.
  [SoftFieldSize](Papers/arxiv_2611_05981/SoftFieldSize.lean) carries a size mark on each
  history. [SoftFieldVolume](Papers/arxiv_2611_05981/SoftFieldVolume.lean) and
  [SoftFieldPayoff](Papers/arxiv_2611_05981/SoftFieldPayoff.lean) bound the size moment and
  the expected flip divided by size for these histories.
  [SoftFieldPrediction](Papers/arxiv_2611_05981/SoftFieldPrediction.lean) proves a lower
  bound $(\log k)^{10}/k$ at depth $O((\log\log k)^{1/16})$ for rates from
  $\tfrac12\log k$ to the upper limit of Theorem 4.8(iii).
- **Planted messages for Lemma 4.9 and Theorem 4.8(iii).**
  [TreeFlowSign](Papers/arxiv_2611_05981/TreeFlowSign.lean) and
  [TreeFlowPatterns](Papers/arxiv_2611_05981/TreeFlowPatterns.lean) classify the surviving
  clauses. [TreeFlowSole](Papers/arxiv_2611_05981/TreeFlowSole.lean) supplies the probability
  of the pinned siblings. [TreeFlowTilt](Papers/arxiv_2611_05981/TreeFlowTilt.lean) and
  [TreeFlowIntensity](Papers/arxiv_2611_05981/TreeFlowIntensity.lean) derive the two equal
  jump intensities by orienting the field toward the planted bit and
  weighting a free message by $e^{-z}$. [SoftFieldSplit](Papers/arxiv_2611_05981/SoftFieldSplit.lean)
  proves Poisson superposition with size marks.
  [TreeFlowStep](Papers/arxiv_2611_05981/TreeFlowStep.lean) and
  [TreeFlowSample](Papers/arxiv_2611_05981/TreeFlowSample.lean) prove the joint law
  including the retention bits. [TreeFlowGain](Papers/arxiv_2611_05981/TreeFlowGain.lean)
  gives the claimed lower bound on the message payoff for the full rate
  interval, with one depth and coin working for the full and active trees.
- **Conditional counts and the planted payoff.**
  [TreeCountCover](Papers/arxiv_2611_05981/TreeCountCover.lean) partitions the internal clauses.
  [TreeCountReplace](Papers/arxiv_2611_05981/TreeCountReplace.lean) computes a marginal by
  exchanging a child subtree with an independent conditional sample.
  [TreeCountOdds](Papers/arxiv_2611_05981/TreeCountOdds.lean) multiplies the conditional odds
  as parent clauses are added. [TreeCountVolume](Papers/arxiv_2611_05981/TreeCountVolume.lean)
  recovers the free size and the marginal-window test.
  [TreeCountJump](Papers/arxiv_2611_05981/TreeCountJump.lean) checks the surviving field and size
  after the child tests. [TreeCountTranscript](Papers/arxiv_2611_05981/TreeCountTranscript.lean)
  proves `RootMatch.records` for the actual bottom-up transcript.
  [TreeCountCell](Papers/arxiv_2611_05981/TreeCountCell.lean) and
  [TreeCountPayoff](Papers/arxiv_2611_05981/TreeCountPayoff.lean) compare its final support
  and Hamming distance to the root message. [TreeFlowAverage](Papers/arxiv_2611_05981/TreeFlowAverage.lean)
  integrates the independent depth-one bits.
  [TreeCountBits](Papers/arxiv_2611_05981/TreeCountBits.lean) proves `Reveal.Realizes.flow`
  for any acyclic ball matching the ordered tree and any satisfying
  planting.
- **Finite exposure of the active tree.**
  [NeighborhoodCoding](Papers/arxiv_2611_05981/NeighborhoodCoding.lean) identifies each
  incident active clause by its scope and truth pattern.
  [NeighborhoodPoisson](Papers/arxiv_2611_05981/NeighborhoodPoisson.lean) and
  [NeighborhoodSplit](Papers/arxiv_2611_05981/NeighborhoodSplit.lean) split the Poisson
  clause draw into one such row and an independent remainder.
  [NeighborhoodCompare](Papers/arxiv_2611_05981/NeighborhoodCompare.lean) bounds the
  error due to repeated labels and rows of length at least $k^4$ by
  $2\exp(-k^4/2)$ per row, for $k\ge 8$, sufficiently large $n$ and
  forward mean at most $2\ln k$.
  [NeighborhoodStep](Papers/arxiv_2611_05981/NeighborhoodStep.lean) proves that a
  successful inspection preserves the distances, degrees and counts.
  [NeighborhoodSiblings](Papers/arxiv_2611_05981/NeighborhoodSiblings.lean) processes
  independent child histories sequentially.
  [NeighborhoodSimulation](Papers/arxiv_2611_05981/NeighborhoodSimulation.lean)
  proves `Neighborhood.Scale.root` for bounded payoffs at any fixed height $H$.
  It costs at most $2(1+2k^5)^H\exp(-k^4/2)$ in addition to the error
  on completed explorations.
  [NeighborhoodDistance](Papers/arxiv_2611_05981/NeighborhoodDistance.lean) shows
  that their levels and occurrences are exactly those of the corresponding
  untruncated factor balls.
- **Comparison with the retained Poisson formula.**
  [NeighborhoodForest](Papers/arxiv_2611_05981/NeighborhoodForest.lean)
  excludes cycles by the exact relation between the number of variables
  and occurrences. [NeighborhoodRead](Papers/arxiv_2611_05981/NeighborhoodRead.lean)
  checks the degree cutoff and the extracted multiset.
  [NeighborhoodBranches](Papers/arxiv_2611_05981/NeighborhoodBranches.lean),
  [NeighborhoodRealizes](Papers/arxiv_2611_05981/NeighborhoodRealizes.lean) and
  [NeighborhoodScore](Papers/arxiv_2611_05981/NeighborhoodScore.lean) transfer the
  tree comparison to the actual local score.
  [NeighborhoodBoundary](Papers/arxiv_2611_05981/NeighborhoodBoundary.lean) bounds
  the probability of excess boundary degree.
  [NeighborhoodTransfer](Papers/arxiv_2611_05981/NeighborhoodTransfer.lean) proves
  the resulting finite expectation inequality for the sum over all roots.
  [NeighborhoodBudget](Papers/arxiv_2611_05981/NeighborhoodBudget.lean) bounds
  the combined error uniformly in $H\le 2k+4$.
- **Definition 4.2.** [SoftFieldScalar](Papers/arxiv_2611_05981/SoftFieldScalar.lean) proves the scalar identities for
  $q,w,a$ and $g/f$. [SoftFieldLaw](Papers/arxiv_2611_05981/SoftFieldLaw.lean) represents each finite-depth iterate
  by a countable measure, with an explicit symmetry and finite exponential
  moments. [SoftFieldPoisson](Papers/arxiv_2611_05981/SoftFieldPoisson.lean) normalizes the ordered Poisson samples, including
  zero intensity. [SoftFieldUpdate](Papers/arxiv_2611_05981/SoftFieldUpdate.lean) and [SoftFieldMoment](Papers/arxiv_2611_05981/SoftFieldMoment.lean) prove preservation
  of the moment conditions and both identities $m'=\beta e^h$, $u'=\beta e^u$.
  [SymmetricUpdate](Papers/arxiv_2611_05981/SymmetricUpdate.lean) constructs the update for general measures as the scaled
  law of the difference of independent compound Poisson sums.
  [SymmetricIteration](Papers/arxiv_2611_05981/SymmetricIteration.lean) identifies this construction with the countable
  model on every iterate from the frozen boundary and proves `Symmetric.threshold`.
- **Theorem 4.4.** [SoftFieldThreshold](Papers/arxiv_2611_05981/SoftFieldThreshold.lean) proves
  `SoftField.critical_threshold` for the countable iterates from the frozen
  boundary. The mass and potential increase with depth. At and above
  $\gamma_*$, every mass is at most one. At equality the mass converges to
  one and the potential to $\gamma_*$. Below criticality both diverge.
  [SoftFieldGap](Papers/arxiv_2611_05981/SoftFieldGap.lean) and [SoftFieldPhase](Papers/arxiv_2611_05981/SoftFieldPhase.lean)
  give an explicit upper bound. Together the bounds are
  $$c_0=2(\sqrt{2}-1)\le\gamma_*\le 1-e^{-1}(1-c_0)<1.$$
- **Lemma 4.5.** [SoftFieldTest](Papers/arxiv_2611_05981/SoftFieldTest.lean) represents bounded tests by
  supporting linear forms in likelihood coordinates. These include the
  mass, the potential, and their difference. [SoftFieldExponentiate](Papers/arxiv_2611_05981/SoftFieldExponentiate.lean)
  groups the Poisson series by the total count after adding null events.
  [SoftFieldComparison](Papers/arxiv_2611_05981/SoftFieldComparison.lean) proves order preservation for
  this class and the potential contraction. [SoftFieldMonotone](Papers/arxiv_2611_05981/SoftFieldMonotone.lean)
  proves the parameter order and continuity at each depth. The comparison
  for every continuous concave posterior test vanishing at both endpoints
  follows for countable inputs in
  [SoftFieldPosterior](Papers/arxiv_2611_05981/SoftFieldPosterior.lean).
  [SoftFieldConcave](Papers/arxiv_2611_05981/SoftFieldConcave.lean) clips
  the field-coordinate score. The converse uses finite minima of affine
  majorants in [SoftFieldPolygon](Papers/arxiv_2611_05981/SoftFieldPolygon.lean)
  and dominated convergence. For general measures [SymmetricOrder](Papers/arxiv_2611_05981/SymmetricOrder.lean) and
  [SymmetricComparison](Papers/arxiv_2611_05981/SymmetricComparison.lean) prove `Ordered.update_le` and `Ordered.contraction`.
  [SymmetricIteration](Papers/arxiv_2611_05981/SymmetricIteration.lean) gives the two orders on iterates, monotonicity of the
  deficit and continuity in the parameter at every fixed depth.
- **Lemmas 4.6 and 4.7.** [SoftFieldDamping](Papers/arxiv_2611_05981/SoftFieldDamping.lean)
  uses $\operatorname{sech}^6(tz)$ with $0\le t\le 1/6$.
  [SoftFieldCubic](Papers/arxiv_2611_05981/SoftFieldCubic.lean) and
  [SoftFieldSpread](Papers/arxiv_2611_05981/SoftFieldSpread.lean) give a
  $10/3$ loss coefficient on the product of two dispersions under a random sign.
  [SoftFieldPoissonDamp](Papers/arxiv_2611_05981/SoftFieldPoissonDamp.lean) sums
  the inequality over the two independent Poisson clouds.
  [SoftFieldDrift](Papers/arxiv_2611_05981/SoftFieldDrift.lean) proves
  $H_{r+1}-H_r\ge 3u^2(1-u)/20$ for small $0\le u\le \log M_{r+2}$.
  [SoftFieldSupercritical](Papers/arxiv_2611_05981/SoftFieldSupercritical.lean)
  deduces the stated $\varepsilon^2/7$ lower bound for $M_{r+1}\ge1+\varepsilon$,
  without a bound on $M_r$. [SoftFieldApproach](Papers/arxiv_2611_05981/SoftFieldApproach.lean)
  gives $H_r\ge\gamma_*-4/(r+4)$ for $\gamma<\gamma_*$.
  [SoftFieldPassage](Papers/arxiv_2611_05981/SoftFieldPassage.lean) and
  [SoftFieldBands](Papers/arxiv_2611_05981/SoftFieldBands.lean) prove
  `near_critical_escape` with depth $O(\delta^{-1})$ and product
  $O(\delta^{-8})$ uniformly for $0<\delta\le1$ and $\gamma\le\gamma_*-\delta$.
- **Excess in Section 5.** [ExcessScore](Papers/arxiv_2611_05981/ExcessScore.lean)
  counts incidences beyond the first in a scope. [ExcessMoment](Papers/arxiv_2611_05981/ExcessMoment.lean)
  controls a product with separate weights for the total count and the count
  from clauses forcing variables inside the set. [ExcessTail](Papers/arxiv_2611_05981/ExcessTail.lean)
  bounds the factorial moments of the intersection size and
  [ExcessSigns](Papers/arxiv_2611_05981/ExcessSigns.lean) handles sign patterns.
  [ExcessBound](Papers/arxiv_2611_05981/ExcessBound.lean) proves `Excess.eventual_unsafe`.
  The expected solution fraction with such a witness is at most $n^{-5}$.
  This uses the forcing count for parents inside the set, which suffices for
  the exploration, without testing connectivity through other parents.
- **Deterministic looseness in Section 5.** [LooseRun](Papers/arxiv_2611_05981/LooseRun.lean)
  defines `Looseness.run`. Starting from a solution, every successful return
  reverses the requested variable along a satisfying path. `Good.reversal`
  gives success and the bound $32(\ln k)^5\ln n$ under the degree, size,
  excess and obstruction hypotheses. [LooseIndex](Papers/arxiv_2611_05981/LooseIndex.lean)
  builds incidence lists by occurrence. [LoosePlan](Papers/arxiv_2611_05981/LoosePlan.lean)
  computes the full incidence sum using just the rows meeting the trial set.
  [LooseWitness](Papers/arxiv_2611_05981/LooseWitness.lean) proves completeness
  of the bounded search. It checks all eligible trees in a fixed order for
  each child. [LooseCharge](Papers/arxiv_2611_05981/LooseCharge.lean) and
  [LooseAvailable](Papers/arxiv_2611_05981/LooseAvailable.lean) charge rejected
  candidates to increments in the incidence sum. [LooseBorder](Papers/arxiv_2611_05981/LooseBorder.lean)
  extracts the obstructed subtree if an occurrence remains after the last
  attachment. [LoosePath](Papers/arxiv_2611_05981/LoosePath.lean) checks every
  prefix of the flip order.
- **Joint event in Theorem 1.3(a,b).** [LooseBudget](Papers/arxiv_2611_05981/LooseBudget.lean)
  checks the integer cutoff $q=\lfloor\log_k(n^{16})\rfloor$.
  [LooseUnion](Papers/arxiv_2611_05981/LooseUnion.lean) gives an expected
  excluded fraction at most $2/n^5$ on the count event.
  [LooseDegree](Papers/arxiv_2611_05981/LooseDegree.lean) gives an error at most
  $1/n^6$ for the cutoff $4(1+\lfloor\log_2 n\rfloor)$.
  [LooseLaw](Papers/arxiv_2611_05981/LooseLaw.lean) combines these with
  Lemmas 2.8 and 7.13. The estimate holds up to `repairDensity`, with
  coefficient 6 in place of 8 in the subtracted term. The local path to
  any other solution within distance $\rho^2 n/2$ has length at most
  $\rho n$, where $\rho=k^{-100\lceil(\ln k)^6\rceil}$.
- **Linear time for Theorem 1.3(a).** [LocalScan](Papers/arxiv_2611_05981/LocalScan.lean)
  and [LocalSetup](Papers/arxiv_2611_05981/LocalSetup.lean) count a word RAM
  pass through the literal lists. The model uses words of $O_k(\log(n+2))$
  bits, unit cost arithmetic including integer division, constant cost array
  access and linked list insertion, and a quadratic allowance in the width
  for ordering the variables in each clause. The array of row heads is
  updated in place. The pass includes the degree test.
  [LocalBinary](Papers/arxiv_2611_05981/LocalBinary.lean) verifies the binary
  address representation and [LocalRecords](Papers/arxiv_2611_05981/LocalRecords.lean)
  specifies the two types of records. Each fetch charges the fourth power
  of one plus the two address widths and the sizes of the key and response,
  in addition to the machine's copying cost. Incidence lists are encoded
  on demand. [LocalProgram](Papers/arxiv_2611_05981/LocalProgram.lean) proves
  that for each integer tree limit a single program implements the local
  search, with a clock polynomial in the address widths, clause width and
  number of attachments. [LocalMachine](Papers/arxiv_2611_05981/LocalMachine.lean)
  includes preprocessing and integer parameter calculation.
  [LocalLinear](Papers/arxiv_2611_05981/LocalLinear.lean) absorbs the
  polylogarithmic local cost into $n$ at sufficiently large $n$ for fixed
  width and tree limit, even on unsuccessful calls. The clock measures this
  algorithm on the stated model. The executable search is `Looseness.run`.
- **Quadratic time for Theorem 1.3(b).** [RAMPath](Papers/arxiv_2611_05981/RAMPath.lean)
  defines the counted deterministic algorithm `RepairRAM.path` and proves
  agreement with `LocalRepair.localPath`. For $n>0$, [RAMRepair](Papers/arxiv_2611_05981/RAMRepair.lean)
  bounds repair by $C_k n(n+m)$ on arbitrary subformulas, including failure.
  The density range implies $m\le 2^k n$. [RAMOrder](Papers/arxiv_2611_05981/RAMOrder.lean)
  uses stable passes that scan the list once per digit value, preserving
  the occurrence index as the last tie breaker. [RAMDigits](Papers/arxiv_2611_05981/RAMDigits.lean)
  counts these visits. [RAMBranch](Papers/arxiv_2611_05981/RAMBranch.lean)
  bounds all branches of the tree search, including duplicate candidates,
  validation and comparisons. [RAMState](Papers/arxiv_2611_05981/RAMState.lean)
  bounds a forest traversal by $3n$ live entries. [RAMLoop](Papers/arxiv_2611_05981/RAMLoop.lean)
  charges the actual iterations, using reverse breadth-first search.
  The word RAM count uses direct addressing, clause lists and bitmaps,
  with shared tree tables and a list of their live entries. It includes
  sorting, initialization, the target assignment and greedy routing.
  It makes no claim about the cost of Lean's native finite set operations.
- **Definitions 5.2 and 5.4 and Observation 5.3.** [StarCore](Papers/arxiv_2611_05981/StarCore.lean) proves
  `core_difference_flippable` and `deletion_correct` for every ranking of the
  variables.
- **Lemmas 5.6 and 5.7.** [CoreConditional](Papers/arxiv_2611_05981/CoreConditional.lean)
  proves `CoreLaw.fixed_labels`. Given the two bounds of Lemma 5.5, for any
  fixed surviving row lengths the probability of a reachability violation
  is at most $e^{-n/k^{30}}$, and the probability of a flippable set of size
  in $[n/k^{13},2n/k^{13}]$ is at most $2e^{-n/k^{30}}$.
  [CoreFixed](Papers/arxiv_2611_05981/CoreFixed.lean) samples independent
  uniform partner sets, one per surviving occurrence.
  [CoreBasin](Papers/arxiv_2611_05981/CoreBasin.lean) takes the largest set
  whose members outside the starting set are singly supported and have
  a partner in the set. This contains both backward paths and directed
  cycles. For a proposed set of size $s$, outside single rows must miss
  all $s$ vertices, while inside single rows must meet the other $s-1$.
  [CorePattern](Papers/arxiv_2611_05981/CorePattern.lean) and
  [CoreSizeMoment](Papers/arxiv_2611_05981/CoreSizeMoment.lean) bound their
  joint probability using a binomial generating function.
  [CoreHeavy](Papers/arxiv_2611_05981/CoreHeavy.lean) adds two mandatory
  meetings per vertex with multiple clauses.
- **The random core.** [CoreCells](Papers/arxiv_2611_05981/CoreCells.lean)
  proves that equality of the capped count laws on each fixed subset
  gives equality in law of the core and its set of single rows. The proof
  pins an arbitrary subset and partitions by its largest supported extension.
  [CoreSample](Papers/arxiv_2611_05981/CoreSample.lean) and
  [CoreRates](Papers/arxiv_2611_05981/CoreRates.lean) apply this comparison to
  the original Poisson sample. [CoreGap](Papers/arxiv_2611_05981/CoreGap.lean)
  also bounds the joint probability of the two core size conditions and a
  flippable set in the forbidden interval.
- **Lemma 5.5.** [CoreSize](Papers/arxiv_2611_05981/CoreSize.lean) proves
  `CoreLaw.poisson_size` for the original independent rows. A nested
  sequence of deterministic partner sets gives the comparison process.
  [CoreSurvival](Papers/arxiv_2611_05981/CoreSurvival.lean) controls its
  finite survival probabilities with sampling without replacement.
  [CoreCensus](Papers/arxiv_2611_05981/CoreCensus.lean) and
  [CoreReliability](Papers/arxiv_2611_05981/CoreReliability.lean) count zero
  and single rows, then apply a deviation bound simultaneously over sizes.
  The joint failure bound for the size and gap tests is $3e^{-n/k^{30}}$.
- **Theorem 5.1 and Theorem 1.3(c).** [CoreBag](Papers/arxiv_2611_05981/CoreBag.lean)
  identifies the finite row tests with the star core and single supports of
  an indexed formula. Removing clauses with no forced variable leaves these
  tests unchanged. [CorePlanted](Papers/arxiv_2611_05981/CorePlanted.lean)
  derives the exact planted law with row mean $mk/(n(2^k-1))$.
  [CoreExpansion](Papers/arxiv_2611_05981/CoreExpansion.lean) and
  [CoreDensity](Papers/arxiv_2611_05981/CoreDensity.lean) prove the sharper
  lower endpoint with coefficient seven and $m=\lfloor\alpha n\rfloor$.
  [CoreExponent](Papers/arxiv_2611_05981/CoreExponent.lean) bounds the mean
  exceptional fraction on the solution-count event by $e^{-n/(2k^{35})}$.
  [CoreComponent](Papers/arxiv_2611_05981/CoreComponent.lean) handles every
  component by using a rigid set from one good solution, or by charging
  the entire component to the exceptional fraction.
  [CoreTheorem](Papers/arxiv_2611_05981/CoreTheorem.lean) proves
  `CoreLaw.quantitative_rigidity`. With probability at least $1-1/n$,
  at least a $1-e^{-n/k^{40}}$ fraction of solutions each have at least
  $(1-2/(k\ln k))n$ variables that require distance greater than $n/k^{40}$
  to reverse. Every component with step size at most $n/k^{40}$ has mass at
  most $e^{-n/k^{40}}$. The coefficient eight in Theorem 1.3(c) follows
  by inclusion.
- **Definitions 6.1 and 6.3.** [Gibbs](Papers/arxiv_2611_05981/Gibbs.lean) treats a finite formula with realized
  boundary weights. It proves `Gibbs.mass_sum`, `Gibbs.mass_of_unsat`,
  `Gibbs.boundary_separation`, `Gibbs.Coupling.variance_identity` and
  `Gibbs.posterior_monotonicity`. [TreeUpdate](Papers/arxiv_2611_05981/TreeUpdate.lean) proves `TreeUpdate.invert_root`.
  [OrdinaryStep](Papers/arxiv_2611_05981/OrdinaryStep.lean)
  implements the ordinary distributional update at fixed degree for every
  finite prior and posterior pair with the right conditional mean.
  [OrdinaryMartingale](Papers/arxiv_2611_05981/OrdinaryMartingale.lean)
  proves preservation of the prior data under the change of law.
  [OrdinaryTree](Papers/arxiv_2611_05981/OrdinaryTree.lean) iterates these
  updates and initializes the observed boundary. The cutoff assigns the
  Poisson tail to degree zero. Its mass tends to zero.
  [WeakGibbs](Papers/arxiv_2611_05981/WeakGibbs.lean) integrates out the
  independent child boundaries for either proposed root bit.
  [WeakBayes](Papers/arxiv_2611_05981/WeakBayes.lean) obtains the root
  marginal, boundary reweighting and posterior from the joint probability
  after enforcing all the new clauses. The identity also holds when the
  boundary has zero weight. [WeakSymmetry](Papers/arxiv_2611_05981/WeakSymmetry.lean)
  and [WeakReflection](Papers/arxiv_2611_05981/WeakReflection.lean) prove joint
  complementation symmetry at every depth and the fair depth-zero posterior.
  [WeakMonotone](Papers/arxiv_2611_05981/WeakMonotone.lean) proves that the expected posterior variance is nondecreasing
  in the radius by passing the finite exterior comparison to the joint limit.
- **Lemma 6.5.**
  [OrdinaryFixed](Papers/arxiv_2611_05981/OrdinaryFixed.lean) proves
  `Ordinary.fixed_degree`. The clause estimate charges the inverse clause
  factor to one child distinct from the position being changed. The other
  $d-2$ positions give the second-moment decay.
  [OrdinaryComparison](Papers/arxiv_2611_05981/OrdinaryComparison.lean)
  bounds the mean coefficient by
  $128d^2\lambda\exp(-2(d-1)v_0)$ and the updated inverse bias by $7/2$.
  Both bounds hold uniformly over degree cutoffs and for the Poisson sums.
  [WeakComparison](Papers/arxiv_2611_05981/WeakComparison.lean) proves
  `Weak.hellinger_comparison` for arbitrary joint probability laws. The
  first coordinate is the reference marginal $q$ in this statement.
  [WeakJensen](Papers/arxiv_2611_05981/WeakJensen.lean) proves that
  averaging within finite cells preserves both input inequalities.
  [WeakLower](Papers/arxiv_2611_05981/WeakLower.lean) passes the nonnegative
  ratios through these approximations by Fatou's lemma.
- **Lemma 6.4.**
  [UpdateDecay](Papers/arxiv_2611_05981/UpdateDecay.lean) bounds the
  discrepancy for every bounded test by its supremum bound times
  $(9/10)^d$. This includes indicators of arbitrary events. The proof
  compares densities before applying the posterior map, with a second
  moment computed by Poisson summation. [UpdateStability](Papers/arxiv_2611_05981/UpdateStability.lean)
  proves the $4d\lambda$ bound for every finite coupling tested against
  normalized 1-Lipschitz functions.
  [WeakOrdinary](Papers/arxiv_2611_05981/WeakOrdinary.lean) and
  [WeakPlanted](Papers/arxiv_2611_05981/WeakPlanted.lean) construct
  probability measures for the full Poisson updates by changing density
  and pushing forward the product measures.
  [WeakVariation](Papers/arxiv_2611_05981/WeakVariation.lean) proves
  `Weak.planted_approximation` for arbitrary input laws and every Borel
  event. [WeakWasserstein](Papers/arxiv_2611_05981/WeakWasserstein.lean)
  proves `Weak.wasserstein_stability` with constant $4d\lambda$ using
  TauCeti's optimal coupling and Kantorovich–Rubinstein duality.
- **Comparison tools for Lemmas 6.6 and 6.7.**
  [SquareProduct](Papers/arxiv_2611_05981/SquareProduct.lean) bounds the
  square-root test on a product of independent signed child marginals.
  [SquareExponential](Papers/arxiv_2611_05981/SquareExponential.lean) lifts
  inequalities for translated tests to the compensated Poisson sums.
  [SquarePlant](Papers/arxiv_2611_05981/SquarePlant.lean) and
  [SquareAction](Papers/arxiv_2611_05981/SquareAction.lean) identify the
  resulting operators with the planted and soft-field updates respectively.
- **The Gibbs pair in Definition 6.1 and Lemma 6.2(ii).**
  [TreeGibbs](Papers/arxiv_2611_05981/TreeGibbs.lean) defines the probability
  of an assignment on the depth-$r$ ordinary tree by normalizing the product
  of its satisfaction indicator and its boundary weights. For independent
  weights of law $P$, [TreeGibbsLaw](Papers/arxiv_2611_05981/TreeGibbsLaw.lean)
  defines `TreeGibbs.gibbsPair` as the joint law of the root marginal
  $p_{r,P}$ and the root probability $Q_{r,P}$ conditional on the boundary
  of an assignment drawn from this measure.
  [TreeGibbsUnique](Papers/arxiv_2611_05981/TreeGibbsUnique.lean) proves
  `gibbs_tree` and `recursion_gibbs` for every $P$ supported on $(0,1)$
  and $k\ge 2$. Splitting the assignment and the product measure at the
  root gives the recursion of Definition 6.3. Uniqueness identifies the
  recursive law with the Gibbs pair.
  [TreeGibbsLimit](Papers/arxiv_2611_05981/TreeGibbsLimit.lean) proves
  `gibbs_convergence`, including $\operatorname{Law}(p_{r,P})=P$ at every
  depth and $(p_v,q_{v,r})\Rightarrow(p_{r,P},Q_{r,P})$ for each fixed
  $r$. The same file states Lemmas 6.6 and 6.7 for this pair in
  `gibbs_variance` and `gibbs_prediction`.
- **Lemma 6.2 and Definition 6.3.**
  [WeakStationary](Papers/arxiv_2611_05981/WeakStationary.lean) proves
  `Weak.local_weak_convergence` for every density in the range, including
  zero. The depth-zero law samples a prior and reveals a Bernoulli bit.
  The unique sequence satisfying `OrdinaryTreeLaw` uses independent child
  pairs, fair signs and the full Poisson sum. Its first marginal is the
  same at every depth. [WeakConcentration](Papers/arxiv_2611_05981/WeakConcentration.lean)
  proves convergence in probability in every weak neighborhood by using
  the two-site comparison to control second moments and compactness to
  reduce each neighborhood to finitely many tests.
  [WeakEnvelope](Papers/arxiv_2611_05981/WeakEnvelope.lean) rules out endpoint
  mass and gives the stronger inverse-moment bound $7/2$.
  [WeakProduct](Papers/arxiv_2611_05981/WeakProduct.lean) proves convergence
  of independent replicas. [WeakBalance](Papers/arxiv_2611_05981/WeakBalance.lean)
  proves that the exact ratio of normalizers integrates to one, using
  continuous approximations to the reciprocal and the conditional mean
  identity. [WeakPoisson](Papers/arxiv_2611_05981/WeakPoisson.lean)
  passes the update through the joint limit and removes the degree cutoff.
- **Lemmas 6.6 and 6.7.**
  [SquareSeed](Papers/arxiv_2611_05981/SquareSeed.lean) proves
  `Square.tree_seed`. The posterior variance is at least
  $(\log k)^{10}/(8k)$ at a common depth of order $(\log\log k)^{1/16}$
  and at all greater depths. After $s$ more levels, the square of the
  expected absolute discrepancy is at most $2(1/2)^s$.
  [SquareMinorize](Papers/arxiv_2611_05981/SquareMinorize.lean) uses
  the chord of a rescaled test to retain the single free child contribution.
  [SquareVariance](Papers/arxiv_2611_05981/SquareVariance.lean) bounds
  the marked payoff by the variance using $\sqrt{1+3p}-(1+p)$.
  Above onset, [SquareMargin](Papers/arxiv_2611_05981/SquareMargin.lean)
  proves `Square.tree_prediction`, with prediction error at most
  $1/(k\log k)$ at every radius. Both results hold uniformly over all
  free depths and sufficiently large degree cutoffs.
  [WeakThreshold](Papers/arxiv_2611_05981/WeakThreshold.lean) transfers
  the bounds to the limiting tree law. `Weak.depth_variance` uses the
  same depth uniformly over the density. `Weak.prediction_error`
  retains the sharper $1/(2d\lambda)$ bound from Lemma 6.7.
- **Lemma 6.8.** [PinAverage](Papers/arxiv_2611_05981/PinAverage.lean)
  proves `Pinning.factorization` with the stated constant for every nonempty
  coordinate set, positive pin bound and tuple length, including repeated
  coordinates. [PinInformation](Papers/arxiv_2611_05981/PinInformation.lean)
  computes the expected relative entropy by concatenating independent tuples.
  [PinDistance](Papers/arxiv_2611_05981/PinDistance.lean) derives the finite
  Pinsker inequality from PaperLib's scalar inequality.
- **Finite estimates for Lemmas 6.2 and 6.9.**
  [HellingerUnpin](Papers/arxiv_2611_05981/HellingerUnpin.lean) proves
  `Ordinary.tuple_bound`, removing the pins with error bounded by the pinning
  term plus the tuple length times the square root of the mean discrepancy.
  [PinVariance](Papers/arxiv_2611_05981/PinVariance.lean) proves the variance
  bound on large fibers and bounds the mass of the remaining fibers.
  [HellingerScale](Papers/arxiv_2611_05981/HellingerScale.lean) proves
  reference normalization for finite measures. In
  [CavityInsert](Papers/arxiv_2611_05981/CavityInsert.lean),
  `Ordinary.Extension.transfer` gives the finite reference inequality by
  counting extensions of cavity solutions and comparing the resulting joint
  law of the pins and root with the reference law.
  [CavityInterior](Papers/arxiv_2611_05981/CavityInterior.lean)
  supplies an explicit denominator bound for fixed cutoff and depth.
  [CavityCharge](Papers/arxiv_2611_05981/CavityCharge.lean) handles
  the possibility of pinning the removed variable.
  [CavityAverage](Papers/arxiv_2611_05981/CavityAverage.lean) proves
  `Ordinary.Base.contraction` for the mean insertion cost with independent
  child labels at fixed degree. Its error separates the pinning estimate,
  the small fibers and the probability of pinning the root.
- **The finite graph model in Section 6.**
  [GraphUniform](Papers/arxiv_2611_05981/GraphUniform.lean) gives an exact
  degree decomposition for the original uniform clause sample.
  [GraphRows](Papers/arxiv_2611_05981/GraphRows.lean) compares the ordered
  partners with independent labels at a density ratio tending to one.
  [GraphSolutions](Papers/arxiv_2611_05981/GraphSolutions.lean) identifies
  the solution space of the restored formula with the cavity extension.
  [GraphReference](Papers/arxiv_2611_05981/GraphReference.lean) defines
  the degree-truncated free reference by recursive root deletion.
  [GraphPerturb](Papers/arxiv_2611_05981/GraphPerturb.lean) bounds the mean
  change in any empirical unit-interval test after restoring a fixed number
  of incident clauses. [GraphRoot](Papers/arxiv_2611_05981/GraphRoot.lean)
  combines fixed-degree limits into a Poisson average. The density filter
  in [GraphDensity](Papers/arxiv_2611_05981/GraphDensity.lean) uses the excess
  of the number of variables over the width as index, and `actual_ratio`
  verifies the limit for the actual variable count.
- **Empirical priors and contraction in Lemma 6.9.**
  [GraphEmpirical](Papers/arxiv_2611_05981/GraphEmpirical.lean) proves
  convergence of the empirical reference distribution in mean total variation
  for fixed depth and degree cutoff. The proof uses the same root insertion to
  evaluate its first two moments. [GraphCount](Papers/arxiv_2611_05981/GraphCount.lean)
  gives the lower solution count along the whole density filter.
  [GraphCavity](Papers/arxiv_2611_05981/GraphCavity.lean) then bounds the cost
  of a restored root, assigning zero discrepancy to an unsatisfiable formula.
  [GraphContraction](Papers/arxiv_2611_05981/GraphContraction.lean) takes the
  graph limit followed by the pinning limit, retaining an explicit Poisson
  tail, and finally sends the degree cutoff to infinity.
  [GraphRegime](Papers/arxiv_2611_05981/GraphRegime.lean) proves
  `Regime.geometric` with $\kappa_k=\exp(-k/(256\log^2 k))$ throughout
  the counting range, including zero density.
- **Neighborhoods in Section 6.**
  [GraphReach](Papers/arxiv_2611_05981/GraphReach.lean) identifies variable
  distances for the clause multiset with the original formula balls.
  [GraphRegion](Papers/arxiv_2611_05981/GraphRegion.lean) proves an exact
  identity for the union of the hidden regions when replacing a root of
  maximal radius by its children. [GraphSeparated](Papers/arxiv_2611_05981/GraphSeparated.lean)
  proves that two independent uniform variables have vanishing probability
  of lying within any fixed distance of each other.
- **Lemma 6.9.** [GraphBranch](Papers/arxiv_2611_05981/GraphBranch.lean)
  defines the untruncated tree prior recursively on disjoint branches,
  with value $1/2$ on failure. [GraphBranchLimit](Papers/arxiv_2611_05981/GraphBranchLimit.lean)
  bounds failures by a vanishing degree tail after the graph limit.
  [GraphLemma](Papers/arxiv_2611_05981/GraphLemma.lean) proves both
  contraction bounds for the resulting iterated limsup.
- **Fixed-radius comparison for Theorem 1.2.**
  [GraphTuple](Papers/arxiv_2611_05981/GraphTuple.lean) compares the actual
  joint prior on a tuple of uniform sites with a product of reference bits.
  [LocalInsertion](Papers/arxiv_2611_05981/LocalInsertion.lean) transfers
  tests of the joint prior and posterior across the exact cavity identity.
  [LocalCutoff](Papers/arxiv_2611_05981/LocalCutoff.lean) makes the pullback
  Lipschitz by damping small normalizers, with the cost on independent trees
  bounded in [LocalOmitted](Papers/arxiv_2611_05981/LocalOmitted.lean).
  [LocalStart](Papers/arxiv_2611_05981/LocalStart.lean) proves the comparison
  by induction on radius and the number of sites of maximal radius, starting
  from complete disclosure. The order of approximation is graph size,
  degree cutoff, then depth of the free tree.
  [LocalExterior](Papers/arxiv_2611_05981/LocalExterior.lean) identifies the
  single-site observable with the uniform-solution average conditional on
  the exterior. [LocalInformation](Papers/arxiv_2611_05981/LocalInformation.lean)
  proves that its expected absolute change decreases weakly with radius.
- **Theorem 1.2.** [ReconstructionDraw](Papers/arxiv_2611_05981/ReconstructionDraw.lean)
  proves `radius_limit`, the convergence to $R_k(\alpha)$ of the inner
  limit superiors as the radius tends to infinity.
  [ReconstructionFloor](Papers/arxiv_2611_05981/ReconstructionFloor.lean)
  specializes the comparison to $m=\lfloor\alpha n\rfloor$.
  [ReconstructionBelow](Papers/arxiv_2611_05981/ReconstructionBelow.lean)
  proves non-reconstruction, including $\alpha=0$.
  [ReconstructionGuess](Papers/arxiv_2611_05981/ReconstructionGuess.lean) identifies
  the misclassification probability of the majority vote in the observed cell.
  [ReconstructionAbove](Papers/arxiv_2611_05981/ReconstructionAbove.lean)
  bounds this error by $1/(k\log k)+o_n(1)$ and proves
  $R_k(\alpha)\ge 1/4-1/(k\log k)$ throughout the upper range.
  [ReconstructionOnset](Papers/arxiv_2611_05981/ReconstructionOnset.lean)
  takes the infimum over densities where the probability of unsatisfiability
  tends to zero and $R_k(\alpha)>0$. The proof uses a lower exclusion interval
  and a single upper witness, with no assumption of monotonicity in density.

### Section 7

| Source | Lean correspondence |
| --- | --- |
| Lemma 7.1 | [PoissonComparison](Papers/arxiv_2611_05981/PoissonComparison.lean) proves `Augmentation.poissonComparison` for multiset events, retaining the factor $15\sqrt m\exp(4m\epsilon_0^2)$, and `Augmentation.poissonToUniform`. |
| Definition 7.2 and the Hall step of Lemma 7.12 | [HallRepair](Papers/arxiv_2611_05981/HallRepair.lean) defines `RegularAtWidth`. The theorem `RegularAtWidth.match_insert` produces a pair matching after insertion of a selected clause under the stated size bound. |
| Definition 7.3, Algorithm 4 and Lemma 7.5 | [FindPath](Papers/arxiv_2611_05981/FindPath.lean) defines `IsRepair` and `IsGoodRepair`. Given a repair, `findPath_correct` gives the exact length of the satisfying path through its target. [RouteCost](Papers/arxiv_2611_05981/RouteCost.lean) proves `RouteCost.find_bound` with at most $(13+2k)n(n+\lvert I\rvert)$ scans, including failure. |
| Lemma 7.6 | [FormulaRegularity](Papers/arxiv_2611_05981/FormulaRegularity.lean) proves `formula_regularity` for independent uniform scopes with arbitrary signs, $k\ge16$, sufficiently large $D$ and then sufficiently large $n$, uniformly for $m\le2^k n$. [LocalSparsity](Papers/arxiv_2611_05981/LocalSparsity.lean) and [LocalSparsityEstimate](Papers/arxiv_2611_05981/LocalSparsityEstimate.lean) handle local sparsity. [TreeScopeLaw](Papers/arxiv_2611_05981/TreeScopeLaw.lean) transfers the tree estimate across sign laws. [OriginalRegularity](Papers/arxiv_2611_05981/OriginalRegularity.lean) passes both estimates to augmentations. |
| Lemma 7.6, root count | [TreeDegrees](Papers/arxiv_2611_05981/TreeDegrees.lean) and [TreeDegreeMoment](Papers/arxiv_2611_05981/TreeDegreeMoment.lean) control roots near high degrees. [TreeCycle](Papers/arxiv_2611_05981/TreeCycle.lean) and [TreeDense](Papers/arxiv_2611_05981/TreeDense.lean) bound the remaining cyclic neighborhoods using small dense sets. [TreeMean](Papers/arxiv_2611_05981/TreeMean.lean) proves `eventual_treeMean` and `eventual_tree_failure` using [TreeSensitivity](Papers/arxiv_2611_05981/TreeSensitivity.lean), [DrawConcentration](Papers/arxiv_2611_05981/DrawConcentration.lean), [TreeMonotone](Papers/arxiv_2611_05981/TreeMonotone.lean) and [TreeConcentration](Papers/arxiv_2611_05981/TreeConcentration.lean). |
| Lemma 7.7(i) | [UniformProximity](Papers/arxiv_2611_05981/UniformProximity.lean) proves `Spread.uniform_proximity` with $C_k=16\cdot 2^k k^2$. [Spread](Papers/arxiv_2611_05981/Spread.lean) and [SpreadStep](Papers/arxiv_2611_05981/SpreadStep.lean) bound disagreement by the explored set. [SpreadInvariance](Papers/arxiv_2611_05981/SpreadInvariance.lean) and [FreshScopes](Papers/arxiv_2611_05981/FreshScopes.lean) justify revealing scopes adaptively. [SpreadRates](Papers/arxiv_2611_05981/SpreadRates.lean), [SpreadMoment](Papers/arxiv_2611_05981/SpreadMoment.lean) and [ScheduleTail](Papers/arxiv_2611_05981/ScheduleTail.lean) control the exponential moment. [BlockInterpolation](Papers/arxiv_2611_05981/BlockInterpolation.lean) and [OriginalProximity](Papers/arxiv_2611_05981/OriginalProximity.lean) specialize the estimate to Algorithm 2. |
| Lemma 7.7(ii) | [ExceptionsReal](Papers/arxiv_2611_05981/ExceptionsReal.lean) proves `ConnectEvents.real_exceptions` throughout the stated range for all $s>0$, with the exact Poisson tail. [ExceptionReduction](Papers/arxiv_2611_05981/ExceptionReduction.lean) proves `ConnectEvents.exceptions_of_escape` at every real threshold $s>0$ given Lemma 7.9. [ExceptionScope](Papers/arxiv_2611_05981/ExceptionScope.lean) bounds the one-clause probability. [ExceptionTail](Papers/arxiv_2611_05981/ExceptionTail.lean) proves the scalar estimates. [ExceptionMarks](Papers/arxiv_2611_05981/ExceptionMarks.lean), [PoissonDeletion](Papers/arxiv_2611_05981/PoissonDeletion.lean) and [ExceptionDeletion](Papers/arxiv_2611_05981/ExceptionDeletion.lean) count marked occurrences by deletion, giving `ConnectEvents.poisson_far_many`. |
| Lemma 7.8 | [Stationarity](Papers/arxiv_2611_05981/Stationarity.lean) proves `glauber_stationarity` and `jointProbability_univ`. The involution on draws and initial states preserves the retained clauses and reassigns signs on the omitted clauses. |
| Lemma 7.9 | [EscapeFull](Papers/arxiv_2611_05981/EscapeFull.lean) and [EscapeReal](Papers/arxiv_2611_05981/EscapeReal.lean) prove `Escape.real_escape` at $\eta=(\log k)^{10}/(64k)$ for every real Poisson mean up to the endpoint, including zero. The time multiplier is uniform in the mean and initial assignment. |
| Lemma 7.9, expansion | [EscapeEntropy](Papers/arxiv_2611_05981/EscapeEntropy.lean) and [EscapeInternal](Papers/arxiv_2611_05981/EscapeInternal.lean) bound the total internal flow by $2\lvert A\rvert\log_2\lvert A\rvert$. [EscapeEdges](Papers/arxiv_2611_05981/EscapeEdges.lean) and [EscapeCharge](Papers/arxiv_2611_05981/EscapeCharge.lean) count possible origins of each first exit edge. [EscapeFlow](Papers/arxiv_2611_05981/EscapeFlow.lean) proves `Escape.LocalUpdates.expansion` by comparison with the single-flip kernel. |
| Lemma 7.9, walk | [EscapeKernel](Papers/arxiv_2611_05981/EscapeKernel.lean) identifies the transition law of the schedule. [EscapeCheeger](Papers/arxiv_2611_05981/EscapeCheeger.lean) and [EscapeStep](Papers/arxiv_2611_05981/EscapeStep.lean) give a flow inequality and a squared-norm estimate. [EscapeMass](Papers/arxiv_2611_05981/EscapeMass.lean) and [EscapeExpansion](Papers/arxiv_2611_05981/EscapeExpansion.lean) prove `Escape.small_set_bound` for every time after the cutoff. [EscapeBall](Papers/arxiv_2611_05981/EscapeBall.lean) and [EscapeRates](Papers/arxiv_2611_05981/EscapeRates.lean) specialize the volume and decay rates. |
| Lemma 7.9, averaging | [EscapeStatic](Papers/arxiv_2611_05981/EscapeStatic.lean) defines the retained formula and miss probabilities. [EscapeStationary](Papers/arxiv_2611_05981/EscapeStationary.lean) and [EscapeSymmetry](Papers/arxiv_2611_05981/EscapeSymmetry.lean) prove stationarity with the tree test and invariance under flipping signs. [EscapeUnion](Papers/arxiv_2611_05981/EscapeUnion.lean), [EscapeWalk](Papers/arxiv_2611_05981/EscapeWalk.lean) and [EscapeReduction](Papers/arxiv_2611_05981/EscapeReduction.lean) derive `Escape.eventual_escape` from expansion and the initial mass estimate. |
| Lemma 4.11 applied in Lemma 7.9 | [EscapeScore](Papers/arxiv_2611_05981/EscapeScore.lean) gives insertion sensitivity for local scores. [EscapeActive](Papers/arxiv_2611_05981/EscapeActive.lean), [EscapeThin](Papers/arxiv_2611_05981/EscapeThin.lean) and [EscapeConcentration](Papers/arxiv_2611_05981/EscapeConcentration.lean) reduce concentration to a fixed intensity per variable. [EscapeScale](Papers/arxiv_2611_05981/EscapeScale.lean) proves that the exponent suffices. [EscapeRoot](Papers/arxiv_2611_05981/EscapeRoot.lean) and [EscapeTail](Papers/arxiv_2611_05981/EscapeTail.lean) prove `Escape.eventual_escape_of_flow` under `Escape.FlowInput` for every $t\ge Tn$. |
| Lemmas 7.9 and 7.7(ii), restricted density | [EscapeWitnessScore](Papers/arxiv_2611_05981/EscapeWitnessScore.lean) measures isolation in the active clauses. [EscapeWitnessTree](Papers/arxiv_2611_05981/EscapeWitnessTree.lean) transports the local tree test between enumerations. [EscapeWitnessKernel](Papers/arxiv_2611_05981/EscapeWitnessKernel.lean) proves the legal single-flip comparison. [EscapeIsolatedMass](Papers/arxiv_2611_05981/EscapeIsolatedMass.lean) computes the exact mean under the Poisson law. [EscapeIsolated](Papers/arxiv_2611_05981/EscapeIsolated.lean) proves `Escape.eventual_isolated_escape` for every $t\ge Tn$ and every exceptional-clause threshold $s>0$ when $m/n\le 2^k\ln(k)/(2k^3)$. |
| Definition 7.10 and Algorithm 3 | [Repair](Papers/arxiv_2611_05981/Repair.lean) proves `PairMatching.allocation` and `RepairAllocation.isRepair`. These certify the path property of a valid terminal allocation. |
| Algorithm 3, ordering and searches | [RepairEnumerate](Papers/arxiv_2611_05981/RepairEnumerate.lean) obtains a computable enumeration with multiplicities. [RepairOrder](Papers/arxiv_2611_05981/RepairOrder.lean) sorts by the clause key and transports the hypotheses along a permutation. [RepairSearch](Papers/arxiv_2611_05981/RepairSearch.lean) proves soundness and completeness of the reference enumeration. [RepairAugmentPath](Papers/arxiv_2611_05981/RepairAugmentPath.lean) and [RepairAugment](Papers/arxiv_2611_05981/RepairAugment.lean) compute shortest alternating paths by dynamic programming and cache the matching after each update. `firstPath_eq_enumeration` includes lexicographic ties and failure. |
| Algorithm 3, tree search | [RepairGrow](Papers/arxiv_2611_05981/RepairGrow.lean) expands the first unresolved forcing clause using fresh children only. [RepairGrowPrefix](Papers/arxiv_2611_05981/RepairGrowPrefix.lean) and [RepairGrowProof](Papers/arxiv_2611_05981/RepairGrowProof.lean) prove `growTree_eq_findTree`, including the tree ordering and the avoided set. |
| Algorithm 3, alternating paths in linear time | [BFSFlood](Papers/arxiv_2611_05981/BFSFlood.lean) traverses the reverse graph from all copies with a free neighbor. [BFSFollow](Papers/arxiv_2611_05981/BFSFollow.lean) reconstructs the first shortest path by descending the layers. [BFSPair](Papers/arxiv_2611_05981/BFSPair.lean) proves `RepairBFS.attempt_eq` for both insertions, including ties and failure. [BFSPairCost](Papers/arxiv_2611_05981/BFSPairCost.lean) bounds the work by `pairFactor k * (n + m + 1)` for rows of at most two entries and proves this invariant on the output. |
| Algorithm 3, scan bound | [RepairGrowCost](Papers/arxiv_2611_05981/RepairGrowCost.lean) bounds the search width and forcing tests. [RepairMatchCost](Papers/arxiv_2611_05981/RepairMatchCost.lean) bounds the matching-table scans. [RepairLoopCost](Papers/arxiv_2611_05981/RepairLoopCost.lean) and [RepairCost](Papers/arxiv_2611_05981/RepairCost.lean) combine the two charges with the loop bound and prove `measuredRepair_eq` and `measuredRepair_polynomial`. |
| Algorithm 3, transitions | [RepairState](Papers/arxiv_2611_05981/RepairState.lean), [RepairMove](Papers/arxiv_2611_05981/RepairMove.lean) and [RepairInvariant](Papers/arxiv_2611_05981/RepairInvariant.lean) define the state and prove its invariants. [RepairRemoval](Papers/arxiv_2611_05981/RepairRemoval.lean) bounds the cost in variables of a rematch. [RepairLoop](Papers/arxiv_2611_05981/RepairLoop.lean) proves termination in at most $n+\lfloor n/2\rfloor$ updates. [RepairTarget](Papers/arxiv_2611_05981/RepairTarget.lean) proves the target is a repair at completion. |
| Lemma 7.11(i) | [RepairCounts](Papers/arxiv_2611_05981/RepairCounts.lean) gives the three small-set tests. [RepairBlockedMark](Papers/arxiv_2611_05981/RepairBlockedMark.lean), [RepairBlockedCount](Papers/arxiv_2611_05981/RepairBlockedCount.lean) and [RepairBlockedRate](Papers/arxiv_2611_05981/RepairBlockedRate.lean) estimate the clause marks and their tails. [RepairBlockedDeletion](Papers/arxiv_2611_05981/RepairBlockedDeletion.lean) proves the deletion inequality. [RepairBlocked](Papers/arxiv_2611_05981/RepairBlocked.lean) sums over avoided sets. [RepairBlockedForced](Papers/arxiv_2611_05981/RepairBlockedForced.lean) treats the isolated-root density. [RepairBlockedView](Papers/arxiv_2611_05981/RepairBlockedView.lean) and [RepairTreeView](Papers/arxiv_2611_05981/RepairTreeView.lean) relate the marks to a lack of singleton or general complete trees. |
| Lemma 7.11(ii) | [RepairForcingBag](Papers/arxiv_2611_05981/RepairForcingBag.lean) counts occurrences. [RepairForcingCount](Papers/arxiv_2611_05981/RepairForcingCount.lean), [RepairForcingMoment](Papers/arxiv_2611_05981/RepairForcingMoment.lean) and [RepairForcingRate](Papers/arxiv_2611_05981/RepairForcingRate.lean) give the single-clause, exponential and scalar estimates. [RepairForcing](Papers/arxiv_2611_05981/RepairForcing.lean) proves the simultaneous bound for all sets in the specified size range. |
| Lemma 7.11(iii) | [RepairLinkScore](Papers/arxiv_2611_05981/RepairLinkScore.lean) bounds each clause's contribution, allowing arbitrary new signs on omitted clauses. [RepairLinkMoment](Papers/arxiv_2611_05981/RepairLinkMoment.lean) and [RepairLinkUnion](Papers/arxiv_2611_05981/RepairLinkUnion.lean) give the moment and union bounds. [RepairIndependentTheorem](Papers/arxiv_2611_05981/RepairIndependentTheorem.lean) combines the three tests in `LocalRepair.Independent.small_sets` for two independent Poisson samples and every intermediate formula. |
| Lemma 7.12 | [RepairSize](Papers/arxiv_2611_05981/RepairSize.lean) supplies the eventual numerical estimates. [RepairCounting](Papers/arxiv_2611_05981/RepairCounting.lean) bounds the size of the working set. [RepairBudget](Papers/arxiv_2611_05981/RepairBudget.lean) rules out the failure branch under the three tests. [RepairAlgorithm](Papers/arxiv_2611_05981/RepairAlgorithm.lean) proves `repair_correct` and `repair_good` for the sorted algorithm. |
| Lemma 7.4 | [RAMRepair](Papers/arxiv_2611_05981/RAMRepair.lean) proves `RepairRAM.quadratic_repair` on every input of positive size, including failure. [RepairReal](Papers/arxiv_2611_05981/RepairReal.lean) proves `LocalRepair.real_repair` for every admissible real Poisson mean. [RepairView](Papers/arxiv_2611_05981/RepairView.lean) and [RepairViewStationary](Papers/arxiv_2611_05981/RepairViewStationary.lean) show that retagging retained clauses at the walk endpoint and marking omitted clauses as false preserves the Poisson law. [RepairTransfer](Papers/arxiv_2611_05981/RepairTransfer.lean) and [RepairFailure](Papers/arxiv_2611_05981/RepairFailure.lean) transfer the counts through the actual repair procedure. [RepairThin](Papers/arxiv_2611_05981/RepairThin.lean) handles a vanishing fraction of unforced roots. `Connectivity.eventual_unforced_repair` holds in the restricted range. `LocalRepair.eventual_repair` in [RepairFull](Papers/arxiv_2611_05981/RepairFull.lean) proves the bound throughout the repair range. |
| Lemma 7.13 | [RAMPath](Papers/arxiv_2611_05981/RAMPath.lean) proves `RepairRAM.path_eq` and `RepairRAM.path_le` for the path used here, in time $O_k(n(n+m))$. [RepairDistance](Papers/arxiv_2611_05981/RepairDistance.lean) proves the simultaneous path length bound for nearby solutions. [RepairDistanceSupport](Papers/arxiv_2611_05981/RepairDistanceSupport.lean), [RepairDistanceMean](Papers/arxiv_2611_05981/RepairDistanceMean.lean), [RepairDistanceRisk](Papers/arxiv_2611_05981/RepairDistanceRisk.lean) and [RepairDistanceRate](Papers/arxiv_2611_05981/RepairDistanceRate.lean) transfer the small-set guarantee to a single uniform solution. [RepairDistanceLaw](Papers/arxiv_2611_05981/RepairDistanceLaw.lean) proves both probability bounds in the unforced range. [RepairDistancePacking](Papers/arxiv_2611_05981/RepairDistancePacking.lean) and [ConnectivityComparison](Papers/arxiv_2611_05981/ConnectivityComparison.lean) reduce both estimates to the forcing-tree bound. `LocalRepair.eventual_local` in [RepairFull](Papers/arxiv_2611_05981/RepairFull.lean) proves both throughout the repair range. |
| Unforced-root range | [EscapeUnforcedScore](Papers/arxiv_2611_05981/EscapeUnforcedScore.lean) checks whether a single flip is available. [EscapeUnforcedDensity](Papers/arxiv_2611_05981/EscapeUnforcedDensity.lean) and [EscapeUnforced](Papers/arxiv_2611_05981/EscapeUnforced.lean) establish the score mean, concentration and local update hypotheses for the density with correction $10\ln\ln k$. |
| Lemma 3.3 in the unforced range | [RepairStarTree](Papers/arxiv_2611_05981/RepairStarTree.lean) chooses distinct unforced leaves for all clauses forcing a root. [RepairStarLoss](Papers/arxiv_2611_05981/RepairStarLoss.lean) charges failure to excessive root degree or to a clause with too few leaves. [RepairStarMass](Papers/arxiv_2611_05981/RepairStarMass.lean) and [RepairStarRate](Papers/arxiv_2611_05981/RepairStarRate.lean) bound the charge for a fresh occurrence. [RepairStarCharge](Papers/arxiv_2611_05981/RepairStarCharge.lean), [RepairStarMean](Papers/arxiv_2611_05981/RepairStarMean.lean) and [RepairStarPacking](Papers/arxiv_2611_05981/RepairStarPacking.lean) prove `eventual_star_packing` for the finite Poisson draw. |
| Algorithm 2, scan bound | [ConnectCostScan](Papers/arxiv_2611_05981/ConnectCostScan.lean) and [ConnectCostVerify](Papers/arxiv_2611_05981/ConnectCostVerify.lean) count walks and verification. [ConnectCostTable](Papers/arxiv_2611_05981/ConnectCostTable.lean) and [ConnectCostJoin](Papers/arxiv_2611_05981/ConnectCostJoin.lean) cache the intermediate calls. [ConnectCost](Papers/arxiv_2611_05981/ConnectCost.lean) proves `counted_connect` with at most $2b$ repair and $b+1$ routing calls. [RouteCost](Papers/arxiv_2611_05981/RouteCost.lean) bounds the latter on success and failure. |
| Algorithm 2 | [Connect](Papers/arxiv_2611_05981/Connect.lean) establishes path assembly. [ConnectAlgorithm](Papers/arxiv_2611_05981/ConnectAlgorithm.lean) implements `connect` with a repair parameter and proves `connect_correct`. [ConnectTransferWalks](Papers/arxiv_2611_05981/ConnectTransferWalks.lean) proves `ConnectEvents.connect_of_good`, including the sharper bound $2t+b\rho n$ on good runs. [ConnectProbability](Papers/arxiv_2611_05981/ConnectProbability.lean) relates verified returns to good runs. [ConnectAlgorithmWitness](Papers/arxiv_2611_05981/ConnectAlgorithmWitness.lean) exhibits a good run between distinct solutions with one clause. |
| Proof of Theorem 1.1 | [ConnectTransferEvents](Papers/arxiv_2611_05981/ConnectTransferEvents.lean) and [ConnectTransferMean](Papers/arxiv_2611_05981/ConnectTransferMean.lean) separate original-draw failures from the Poisson terms. [ConnectTransferBound](Papers/arxiv_2611_05981/ConnectTransferBound.lean) and [ConnectTransfer](Papers/arxiv_2611_05981/ConnectTransfer.lean) bound the mean error. [ConnectAsymptoticRate](Papers/arxiv_2611_05981/ConnectAsymptoticRate.lean) and [ConnectAsymptotic](Papers/arxiv_2611_05981/ConnectAsymptotic.lean) prove `eventual_connectBound`. [ConnectivityDensity](Papers/arxiv_2611_05981/ConnectivityDensity.lean) proves `eventual_density` for each $\gamma\le1$. |

The finite planted mean needed for the endpoint is proved in
[NeighborhoodPlanted](Papers/arxiv_2611_05981/NeighborhoodPlanted.lean).
For the walk we bound simultaneous failures directly at the retagged
endpoint. The independent experiment of Lemma 7.11 has its own proof.
[RepairIndependentLaw](Papers/arxiv_2611_05981/RepairIndependentLaw.lean) derives the product distribution of the planted
and ordinary Poisson samples by tagging their occurrences. The proof of
`LocalRepair.Independent.small_sets` in [RepairIndependentTheorem](Papers/arxiv_2611_05981/RepairIndependentTheorem.lean)
bounds the probability of failure by $\exp(-\rho^8n)$ simultaneously for
all intermediate formulas and all choices of their occurrence indices.
[RepairFractional](Papers/arxiv_2611_05981/RepairFractional.lean) handles real Poisson means by a change of measure.

### Section 8

| Source | Lean correspondence |
| --- | --- |
| Definitions 8.1 and 8.3 | [Geometry](Papers/arxiv_2611_05981/Geometry.lean) defines `energy`, `SublevelEdge` and `region`. [AuxiliaryCore](Papers/arxiv_2611_05981/AuxiliaryCore.lean) defines `AuxiliaryCore.core` and its directed graph. |
| Lemma 8.4 | [Localization](Papers/arxiv_2611_05981/Localization.lean) proves `AuxiliaryCore.component_localization` for connected low-energy assignments. |
| Lemma 8.5 | [AuxiliaryCore](Papers/arxiv_2611_05981/AuxiliaryCore.lean) proves `AuxiliaryCore.closed_trimming`, which trims the disagreement set without increasing the energy. |
| Lemma 8.6 | [AuxiliaryCore](Papers/arxiv_2611_05981/AuxiliaryCore.lean) proves `AuxiliaryCore.core_jump`, bounding the new sources created by a change of core. |
| Lemma 8.7 | [DAGTrimming](Papers/arxiv_2611_05981/DAGTrimming.lean) proves `DAG.trimming` for the directed acyclic graph of dependencies. |
| Lemma 8.8 | [ClauseIncidence](Papers/arxiv_2611_05981/ClauseIncidence.lean) proves `AuxiliaryCore.clause_incidence` with $c=\epsilon\kappa/256$ for all sufficiently large $k$ and every $n\ge k$. [Incidence](Papers/arxiv_2611_05981/Incidence.lean) and [IncidenceEstimate](Papers/arxiv_2611_05981/IncidenceEstimate.lean) derive the simultaneous tail bound. [IncidenceParameters](Papers/arxiv_2611_05981/IncidenceParameters.lean) and [IncidenceScale](Papers/arxiv_2611_05981/IncidenceScale.lean) control the prefix length, unforced-variable scale and error terms. |
| Lemma 8.9 | [WitnessCensus](Papers/arxiv_2611_05981/WitnessCensus.lean) proves `Witness.energy_census`. [WitnessDecay](Papers/arxiv_2611_05981/WitnessDecay.lean) proves uniform exponential decay for each admissible pair of sizes. [WitnessTails](Papers/arxiv_2611_05981/WitnessTails.lean) bounds both tails of the unforced count. |
| Lemma 8.10 | [WitnessMatrix](Papers/arxiv_2611_05981/WitnessMatrix.lean) proves `Witness.weighted_matrix` for arbitrary finite alphabets. [WitnessTables](Papers/arxiv_2611_05981/WitnessTables.lean) identifies the ordered expansion with the full sum over multiplicities. [WitnessColumns](Papers/arxiv_2611_05981/WitnessColumns.lean) bounds the column series by tracking the number of missing symbols and using the finite negative binomial sum in [WitnessBinomial](Papers/arxiv_2611_05981/WitnessBinomial.lean). |
| Lemma 8.11 | [WitnessPressure](Papers/arxiv_2611_05981/WitnessPressure.lean) proves `Witness.pressure_bound` on the closed unit interval. [WitnessMaximum](Papers/arxiv_2611_05981/WitnessMaximum.lean) gives the strict bound at an attained maximum. The proof uses tangent inequalities and a quadratic with rational coefficients. [WitnessNumerics](Papers/arxiv_2611_05981/WitnessNumerics.lean) certifies the logarithms, and [WitnessMargin](Papers/arxiv_2611_05981/WitnessMargin.lean) proves uniform negativity for nearby parameters. |
| Lemma 8.12 | [WitnessConstraints](Papers/arxiv_2611_05981/WitnessConstraints.lean) proves both inequalities of `AuxiliaryCore.witness_constraints`, bounding the clause pools and the total number of zero rows and columns. |
| Lemma 8.13 | [WitnessWindow](Papers/arxiv_2611_05981/WitnessWindow.lean) proves `Witness.conditional_first_moment` for all sufficiently large fixed widths and then all sufficiently large instance sizes. [WitnessMoment](Papers/arxiv_2611_05981/WitnessMoment.lean) defines the random count and its conditional expectation and proves `Witness.conditional_moment` under the finite bounds in [WitnessFixed](Papers/arxiv_2611_05981/WitnessFixed.lean). [WitnessLaw](Papers/arxiv_2611_05981/WitnessLaw.lean) proves the exact distribution of the unforced set. |
| Lemma 8.14 | [PlantExpansion](Papers/arxiv_2611_05981/PlantExpansion.lean) proves `Planted.forcing_expansion` with failure probability at most $\exp(-n/(5\log k))$. [PlantSample](Papers/arxiv_2611_05981/PlantSample.lean) uses elementary symmetric sums to count partner sets with fewer than two hits. [PlantHits](Papers/arxiv_2611_05981/PlantHits.lean), [PlantAvoid](Papers/arxiv_2611_05981/PlantAvoid.lean) and [PlantEntropy](Papers/arxiv_2611_05981/PlantEntropy.lean) bound the probability that a large subset is missed. |
| Theorems 8.2 and 1.4 | [ShatterTheorem](Papers/arxiv_2611_05981/ShatterTheorem.lean) proves `Shatter.low_energy_components` and `Shatter.shattering`. [Shattering](Papers/arxiv_2611_05981/Shattering.lean) proves `component_in_ball`, `region_bound_of_exceptions` and `volume_bound`. The partition, strict separation and barrier implications are in [Geometry](Papers/arxiv_2611_05981/Geometry.lean). |

[WitnessProduct](Papers/arxiv_2611_05981/WitnessProduct.lean) gives a finite
logarithmic bound for the column product. [WitnessTilt](Papers/arxiv_2611_05981/WitnessTilt.lean)
bounds the cost of the penalty on empty rows and columns by $\exp(25\xi N)$.
[WitnessRead](Papers/arxiv_2611_05981/WitnessRead.lean) identifies the
penalty from the recorded clause counts. [WitnessWeight](Papers/arxiv_2611_05981/WitnessWeight.lean)
then bounds the probability for one pair using both constraints of Lemma 8.12.
[WitnessMajorant](Papers/arxiv_2611_05981/WitnessMajorant.lean) separates
outside variables, the matrix and the remaining clause weights.
[WitnessError](Papers/arxiv_2611_05981/WitnessError.lean) bounds the cost of
exceptional clauses in the exponent by $432e^{6T}N/\lambda$.
[WitnessPrefix](Papers/arxiv_2611_05981/WitnessPrefix.lean) and
[WitnessSurvival](Papers/arxiv_2611_05981/WitnessSurvival.lean) control
the rounded prefix and the correction for sampling without replacement.
[PlantList](Papers/arxiv_2611_05981/PlantList.lean) compares ordered planted clauses
with the Poissonized experiment, and [PlantPrefix](Papers/arxiv_2611_05981/PlantPrefix.lean)
proves the prefix law and the transfer to the full formula.

[ShatterTransfer](Papers/arxiv_2611_05981/ShatterTransfer.lean) uses both
planted estimates and the solution-count cutoff to bound the exceptional
share. [ShatterBall](Papers/arxiv_2611_05981/ShatterBall.lean) counts the
binary ball with a product weight. [ShatterScale](Papers/arxiv_2611_05981/ShatterScale.lean)
sets $\delta_k=1/(2^k k^3)$ and $\zeta_k=\min(1,\eta/4)/(8k\log k)$.
[ShatterComponents](Papers/arxiv_2611_05981/ShatterComponents.lean) applies
localization and bounds every component, with no restriction on its
reference assignment. The two conclusions hold uniformly in the density
and take $m=\lfloor\alpha n\rfloor$, $D=\lfloor\delta_k n\rfloor$
and $h=\lfloor n/k^{60}\rfloor$.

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
  handles an unsatisfiable formula by assigning zero mass. The tree measure
  uses a point mass at the all-false assignment if its partition function
  vanishes. `TreeGibbs.partition_pos` excludes this case for $k\ge 2$ and
  interior weights, which hold almost surely in `gibbs_convergence`.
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
  roots near high degrees. Lemma 2.4 has a separate proof by joint exploration.
- For the internal-flow bound, summing over all coordinate cuts counts a
  pair of assignments once for each disagreement. Dividing by Hamming
  distance cancels this multiplicity. The proof then recurses on a separating
  coordinate whose cut has at most the corresponding kernel flow.
- For score concentration, padding preserves the Poisson intensity of every
  signed clause with one or two true literals and assigns the leftover mass
  to an inactive clause. The resulting intensity is $(k^2+1)n$. This proves
  the tail needed in Section 7 using the mean bound in [EscapeFull](Papers/arxiv_2611_05981/EscapeFull.lean). The
  score of Algorithm 1 has the required locality by `Reveal.score_marked`.
- The earlier isolated-root proof counts roots untouched by any clause with one
  or two true literals. Their expected number is at least $n\exp(-mk^3/(n2^k))$,
  by summing the incidence probabilities and applying a tangent bound to the
  exponential. At the stated density this is at least $n/\sqrt{k}$, which
  eventually exceeds $4\eta n$. The argument does not assume independence
  of the scores of different roots.
- The unforced-root proof counts variables that are the unique true literal
  of no clause. A flip there is legal. At the earlier density
  `unforcedDensity`, their mean count is at least $n(\ln k)^{10}/k$. Write $s=\lfloor(\ln k)^6\rfloor$.
  A root with fewer than $s$ forcing clauses can use a distinct unforced
  leaf in each if each clause contains at least $s$ such variables. The
  expected loss on draws with enough unforced variables is at most $n/32$.
  The lower-tail estimate and structural tests each cost at most another
  $n/32$. This gives the $7n/8$ mean needed for the packing estimate without
  assuming independence of trees at different roots.
- The full repair proof explores the clauses forcing a given variable.
  The event describing the past is invariant under insertion of a clause
  forcing any as yet unexposed variable. Thus one can expose each row in
  turn, reserving labels needed by later explorations. At fixed depth the
  Poisson tail can be made arbitrarily small with a finite count cutoff.
  With this cutoff, collisions with any bounded number of reserved labels
  have probability tending to zero. The resulting one-root comparison
  has error at most $1/32$ uniformly over depths up to $26\ln k$.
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
