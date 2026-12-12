# Single-Variable Connectivity in Random $k$-SAT

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Partial formalization of [arXiv:2611.05981v1](https://arxiv.org/abs/2611.05981v1).**
The four main theorems remain open in this package. The checked results include the
solution-law transfer estimates, correctness of `FindPath` given a repair, joint
stationarity for one Glauber walk, auxiliary-core localization, and the random
formula incidence estimate. The files contain proofs of the stated intermediate
results. Missing results are listed below.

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
| Theorem 1.1, connectivity | [GiantComponent](Papers/arxiv_2611_05981/GiantComponent.lean) proves `giantComponent_of_pair_success`, including the diameter bound within the large ball. [TypicalConnectivity](Papers/arxiv_2611_05981/TypicalConnectivity.lean) proves `typical_connectivity` by averaging over formulas and endpoints. | Prove the solution-count and mean failure bounds for the actual randomized algorithm in the full density range, along with its runtime. |
| Theorem 1.2, reconstruction | [Gibbs](Papers/arxiv_2611_05981/Gibbs.lean) proves finite posterior identities and comparison under conditioning. [TreeUpdate](Papers/arxiv_2611_05981/TreeUpdate.lean) computes the acceptance and degree laws. | Establish the soft-field threshold, local convergence, contraction and prediction bounds, and the ordered limits. |
| Theorem 1.3, looseness and rigidity | [ForcingTree](Papers/arxiv_2611_05981/ForcingTree.lean) gives legal flips in complete trees. [Rigidity](Papers/arxiv_2611_05981/Rigidity.lean) proves `rigid_of_gap`, including a component size bound. | Obtain enough small forcing trees and prove the core-size and flippable-set estimates for a typical formula and solution. |
| Theorem 1.4, shattering | [Geometry](Papers/arxiv_2611_05981/Geometry.lean) proves `shattered_of_region_bound`. [Shattering](Papers/arxiv_2611_05981/Shattering.lean) proves `shattered_of_expansion` given a good prefix and explicit bounds on exceptional mass and ball volume. | Rule out witnesses with high probability, prove planted expansion, and compare the exceptional mass and volume with the full solution count. |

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
| Lemma 2.9 and Appendix A | [Transfer](Papers/arxiv_2611_05981/Transfer.lean) proves `uniformTransfer_moment`. [RandomFormula](Papers/arxiv_2611_05981/RandomFormula.lean) and [Pair](Papers/arxiv_2611_05981/Pair.lean) prove `fixedAssignmentTransfer`, `fixedPairTransfer`, `poissonAssignmentTransfer` and `poissonPairTransfer`, with `secondMoment_le` and `poisson_at_mean`. |
| Definition 3.1 and Observation 3.2 | [Basic](Papers/arxiv_2611_05981/Basic.lean) defines `sat` and `Forces`. [ForcingTree](Papers/arxiv_2611_05981/ForcingTree.lean) defines `ForcingTree.Complete` and proves `ForcingTree.flip_complete_tree`. The pruning step in Lemma 3.3 is `ForcingTree.prune`. |
| Lemma 3.4 | [AveragingSigns](Papers/arxiv_2611_05981/AveragingSigns.lean) proves `averagingLiteralSigns_pinned` and `averagingLiteralSigns`. |

Lemmas 2.4, 2.8, 3.3 and 3.5 still require the local limit, the solution-count
lower bound and the probabilistic forcing-tree arguments.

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
| Lemma 7.8 | [Stationarity](Papers/arxiv_2611_05981/Stationarity.lean) proves `glauber_stationarity` and `jointProbability_univ`. The involution on draws and initial states preserves the retained clauses and reassigns signs on the omitted clauses. |
| Definition 7.10 and Algorithm 3 | [Repair](Papers/arxiv_2611_05981/Repair.lean) proves `PairMatching.allocation` and `RepairAllocation.isRepair`. These certify the path property of a valid terminal allocation. |
| Algorithm 2 | [Connect](Papers/arxiv_2611_05981/Connect.lean) proves `connect_empty`, `connect_from_walks` and `connect_of_goodRepairs`. These cover the empty case and the assembly of paths from the specified inputs. |

Lemmas 7.4, 7.6–7.7, 7.9 and 7.11–7.13 remain open as full statements.
In particular, matching existence leaves the ordered augmentation loop, termination,
and the probability of finding a good repair to be proved. The joint stationarity
identity uses a uniform independent starting assignment and fair stay-or-flip
proposals for one chain. The coupled walk needs separate estimates.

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
- In `typical_connectivity` the estimates $1/(2n)$ on cutoff failure and
  $1/(4n^2)$ on mean failure restricted to the cutoff are hypotheses. Proving
  these for the algorithm is necessary to obtain Theorem 1.1.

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
