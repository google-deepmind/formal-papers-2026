# Formalization of `arXiv:2608.08616v3`: A Counting and Sampling Lovász Local Lemma

## Source & Attribution

- **Title:** *A Counting and Sampling Lovász Local Lemma*
- **Authors:** Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou
- **Source:** <https://arxiv.org/abs/2608.08616> (`arXiv:2608.08616v3`, updated 2026-10-08)
- **License:** Author-contributed under `LicenseRef-arXiv-nonexclusive-distrib-1.0` (`arXiv-1.0`) and the Google Contributor License Agreement (CLA). This Lean 4 formalization is licensed under the Apache License, Version 2.0 (see [`LICENSE`](LICENSE)).

## Scope

This Lean 4 package proves the counting and sampling results of arXiv:2608.08616v3
under the symmetric condition $4 e p (D+1)^2 \le 1$. The three main statements are
in the namespace `Papers.arxiv_2608_08616`. Write $n$ for the number of variables,
$m$ for the number of constraints, $k$ for the maximum scope size and $q$ for the
maximum domain size.

- **Theorem 1.2.** `deterministic_approximate_counting` proves relative error at
  most $\varepsilon$ for `detCountAlg`. For $L$ given by `detCountBudget`, every
  oracle yields at most $m q^{7 k D L}$ queries and $1+n+m(q^{7 k D L}+3)$ steps.
- **Theorem 1.3.** `randomized_approximate_counting` proves relative error at most
  $\varepsilon$ with probability at least $13/16$ for `randCountTruncPMF`.
  The query and step caps hold on every supported outcome, including interruption.
- **Theorem 1.4.** `exact_sampling_near_linear_time` proves the point probabilities
  of `exactSamplerPMF` equal the uniform solution probabilities. The expected costs
  are at most $700m$ evaluations and $n+3500(k+1)(D+1)^2m$ steps.

The two randomized algorithms also have implementations using only independent
fair bits. Define $F(a)=2(\lceil\log_2 a\rceil+1)$ for $a\ge1$, with $F(0)=2$.
`randomized_counting_fair_bits` preserves the probability guarantee and query
cap, with a step cap multiplied by $F(q)$. `exact_sampling_fair_bits` preserves
the exact law and expected query bound, with the expected step bound multiplied
by $F(\max(q,m))$. The integer implementation
[below](#integer-arithmetic-in-the-randomized-counter) also accounts for
the widths of the arithmetic operands. See [the cost model](#interpretation-and-limits)
for the assumptions on indexed access.

## Section-to-Module Map

All declarations live inside `namespace Papers.arxiv_2608_08616` across 71 modules under `Papers/arxiv_2608_08616/`. Numbering throughout both this table and all Lean docstrings follows the compiled LaTeX output of `arXiv:2608.08616v3` (shared section-reset counter), paired with the source `\label` keys.

| Source Section / Item | Source Label | Lean Module(s) | Key Lean Declaration(s) |
| :--- | :--- | :--- | :--- |
| §1, Assumption 1 (Evaluation Oracle) | `assumption:evaluation-oracle` | `DeterministicCountingCore.lean` | `CSPEvalQuery`, `CSPFormula.evalOracle` |
| §1, Condition 1.1 ($4 e p (D+1)^2 \le 1$) | `cond:sym-counting-LLL` | `BasicCore.lean` | `CountingLLLCondition`, `CSPFormula.SatisfiesCountingLLL` |
| §1 & §4.2, Theorem 1.2 (Deterministic Counting) | `thm:fptas-counting-LLL` | `DeterministicCounting.lean` | `detCountAlg`, `deterministic_approximate_counting` |
| §1 & §5.3, Theorem 1.3 (Randomized Counting) | `thm:fpras-counting-LLL` | `RandomizedCounting.lean` | `randCountTruncPMF`, `randomized_approximate_counting` |
| §1 & §6.2, Theorem 1.4 (Exact Sampling) | `thm:fpaus-sampling-LLL` | `ExactSampling.lean` | `exactSamplerPMF`, `exact_sampling_near_linear_time` |
| §2.1 (CSPs & Product Measures) | `sec:preliminaries` | `BasicCore.lean` | `CSPFormula`, `Assignment`, `solSet`, `partitionFun`, `uniformProb`, `condProb`, `solMeasure` |
| §2.2, Theorem 2.1 (Lovász Local Lemma) | `thm:locallemma` | `BasicCore.lean` | `csp_lovasz_local_lemma`, `CSPFormula.partitionFun_pos_of_countingLLL` |
| §2.2, Theorem 2.2 (HSS Conditional LLL) | `thm:HSS` | `BasicCore.lean` | `csp_haeupler_saha_srinivasan`, `CSPFormula.condProb_le_of_countingLLL` |
| §2.3, Definition 2.3 (Dependency Graph) | `def:dependency-graph` | `BasicCore.lean` | `CSPFormula.depGraph`, `sqGraph`, `inclNbr`, `inclNbrTwo`, `depDeg` |
| §2.3, Definition 2.4 ($2$-Tree) | `definition:2-tree` | `BasicCore.lean` | `IsTwoTree`, `CSPFormula.twoTrees`, `CSPFormula.mem_twoTrees_iff` |
| §2.3, Lemma 2.5 (Connected Subsets) | `lemma:number-of-component` | `Basic.lean` | `card_connected_subsets_le_exp_mul_pow` |
| §2.3, Corollary 2.6 ($2$-Tree Count) | `cor:num-2-tree` | `Basic.lean` | `card_twoTrees_size_le_exp` |
| §2.4 (Finite random choices from fair bits) | `sec:computational-model` | `UniformBits.lean`, `IndexedChoice.lean` | `bitWord`, `drawFromBits`, `drawFromBits_uniform`, `drawFromBits_spec`, `chooseIndex_refines`, `drawVarsBits_spec` |
| §2.4 and Remark 5.2 (Dependency lists) | `remark:efficient-implementation` | `GraphPreprocessing.lean` | `dependencyTable`, `mem_dependencyTable`, `dependencyTable_steps`, `activeRow_val`, `indexedExpansion_eq`, `indexedExpansion_steps_le` |
| §§4–6 (Maintaining adjacency lists across recursive calls) | `remark:efficient-implementation` | `ActiveGraph.lean`, `Main.lean` | `ActiveGraph.edit`, `ActiveGraph.read_eq`, `ActiveGraph.roots_spec`, `ActiveGraph.subproblems_spec`, `ActiveGraph.fromTrace_spec`, `witness_graph_edits` |
| §3.1, Lemma 3.1 (Marginal Bound) | `lem:marginal-bound` | `TwoTreeExpansion.lean` | `CSPFormula.marginalViolProb`, `CSPFormula.marginalViolProb_bounds` |
| §3.2, Algorithm 1 (`Tree`) & Lemma 3.2 | `Alg:gen-tree`, `lem:property-2-tree` | `TwoTreeCanonical.lean` | `CanonicalTreeState`, `CanonicalTreeStateSpec`, `canonicalTreeLoop`, `canonicalTree`, `canonicalTree_mem_twoTrees`, `canonicalTree_fixed_point` |
| §3.2, Definition 3.3 (Free Constraints) | `def:bad-and-free` | `TwoTreeCanonical.lean` | `freeConstraints` |
| §3.2, Lemma 3.4 (Canonical Inversion) | `lem:property-gen-tree` | `TwoTreeCanonical.lean` | `canonicalTree_eq_iff`, `canonicalTreeState_flip_coupling` |
| §3.3, Lemma 3.5 ($2$-Tree Recursion) | `lemma:2-tree-expansion-recursion` | `TwoTreeExpansion.lean` | `twoTree_pointwise_identity`, `twoTree_expansion_refined`, `twoTree_expansion_recursion` |
| §3.4, Lemma 3.6 (Correlation Decay) | `lem:2-tree-expansion-correlation-decay` | `TwoTreeExpansion.lean` | `twoTree_single_bound`, `twoTree_correlation_decay_sub`, `twoTree_correlation_decay` |
| §3.4, Claim 3.7 (Product Lipschitz) | `claim:product-lipshitz` | `TwoTreeExpansion.lean` | `product_reciprocal_lipschitz` |
| §4.1 (Rooted tree enumeration and boundary preparation) | `lem:ratio-2-tree-efficiency` | `TreeEnumeration.lean`, `DeterministicTraversal.lean` | `enumerateTrees`, `enumerateTrees_eq`, `detLocalData`, `detLocalData_val`, `detLocalData_steps_le` |
| §§4.2, 5.3 (Domain products and prefixes) | — | `CountSetup.lean` | `domainProduct`, `countPrefix_mem` |
| §4.1, Lemma 4.1 (Marginal Estimator Cost) | `lem:ratio-2-tree-efficiency` | `DeterministicCountingCore.lean` | `detMargEstAlg`, `run_detMargEstAlg`, `steps_detMargEstAlg_le` |
| §4.1, Lemma 4.2 (Boundary Free Reduction) | `lem:free-1-probability` | `TruncatedRecursion.lean` | `freeOne`, `freeConstraints_sdiff_freeOne`, `condProb_allViolSet_free_eq_freeOne`, `card_freeOne_le` |
| §4.1, Lemma 4.3 (Truncated Accuracy) | `lem:ratio-2-tree-correctness` | `TruncatedRecursion.lean` | `truncMargEst`, `truncMargEst_correctness` |
| §5–6 (Joint output and cost laws) | — | `CostedPMF.lean` | `CostedOutcome`, `CostedPMF`, `HasFiniteCost`, `HasFiniteMoments`, `CostedMomentsEq`, `uniformPMF`, `bernoulliPMF`, `pmf_markov`, `pmf_chebyshev`, `costIidAvg_moments` |
| §§5–6 (Randomized loops and oracle operations) | — | `CostedLoop.lean`, `ConstraintOps.lean` | `loopPMF`, `loopPMF_unfold`, `rejectLoop`, `costExp_rejectLoop`, `drawVars`, `drawChecked`, `checkFamily` |
| §§5–6 (Comparison of implementations) | `sec:computational-model` | `TimeRefinement.lean`, `LoopAgreement.lean` | `weightedWork`, `TimeRefinement`, `TimeRefinement.loop`, `loopWeight_eq_sum`, `iterLoopOrPure_eq_loopPMF` |
| §§5–6 (Lazy exploration and distribution proof) | — | `TreeFrontier.lean`, `TreeTape.lean`, `LazyTree.lean`, `TreeSearchBounds.lean` | `expandFrontier`, `LocalTapeSpec`, `growTree`, `lazyTreePMF`, `lazyTreePMF_eq`, `rootPayoff_le` |
| §§5–6 (Trace and recursive subproblems) | — | `RouteTrace.lean`, `ChildTraversal.lean` | `routeTrace`, `routeTrace_bounds`, `rejectedScan`, `buildChildren` |
| §5.1, Lemma 5.1 (Alternate Recursion) | `lemma:2-tree-expansion-recursion-alternate` | `AlternateExpansion.lean`, `TreeSelection.lean` | `LocalSampleSpace`, `twoTree_expansion_alternate`, `selectTreePMF`, `selectTreePMF_prob_some` |
| §5.2, Algorithm 2 (`RandMargEst`) | `Alg:random-marginal-estimate` | `RandMargEst.lean` | `randMargEstPMF` |
| §5.2.1, Algorithm 3 (`RecipEst`) & Lemma 5.4 | `Alg:reciprocal-estimate`, `lem:reciprocal-correctness` | `RecipLoop.lean`, `RecipSeries.lean` | `RecipPair`, `recipStep`, `recipSeriesPMF`, `recipSeriesPMF_apply`, `RecipSeriesSpec`, `recipSeriesPMF_correctness` |
| §5.2.2, Lemma 5.5 (Rooted Tree Coefficients) | `lem:rooted-tree-coefficients` | `Basic.lean`, `AlternateExpansion.lean` | `card_connected_subsets_le_upsilon`, `card_twoTrees_size_le_upsilon`, `tsum_upsilon_mul_exp_neg` |
| §5.2.2, Lemma 5.6 (Unbiasedness & 2nd Moment) | `lem:random-marginal-estimate-correctness` | `RandMargEst.lean` | `RandMargEstSpec`, `randMargEstPMF_correctness` |
| §5.2.3, Lemma 5.7 (Randomized Efficiency) | `lem:random-marginal-estimate-efficiency` | `RandomizedCountingCore.lean` | `expected_selectedTreeSize_le`, `RandMargEstEfficiencySpec`, `randMargEstPMF_efficiency` |
| §5.3 (Interruptible execution) | `thm:fpras-counting-LLL` | `Budget.lean`, `BudgetLoop.lean`, `BudgetTraversal.lean`, `BudgetChoice.lean`, `BudgetTree.lean`, `BudgetMarginal.lean`, `RandomizedCounting.lean` | `Budgeted`, `Implements`, `Realizes`, `fromBits_implements`, `select_realizes`, `marginal_realizes`, `randCountBudget_implements`, `randCountBudget_realizes`, `randCountCapped`, `randomized_counting_fair_bits` |
| §5.3 (Costs of integer products and Algorithm 3) | `remark:counting-bit-certificate` | `ArithmeticRun.lean`, `IntegerProduct.lean`, `IntegerReciprocal.lean` | `QuerySimulation`, `Priced`, `intWidth`, `work_digitMul`, `intProduct_profile`, `IntRecip.charge`, `intReciprocal`, `Priced.reciprocal` |
| §5.3 (Marginal arithmetic and final ratio) | `remark:counting-bit-certificate` | `ArithmeticTrees.lean`, `IntegerMarginal.lean`, `IntegerBatch.lean`, `IntegerCounting.lean` | `selectTreePMF_exponential_moment`, `intMarginal_priced`, `partialSum_width`, `intProduct_batch`, `integerCountBudget_priced`, `integerCount`, `randomized_counting_integer` |
| §6.1, Lemma 6.1 (Distributional Expansion) | `lem:distributional-2-tree-expansion` | `DistributionalExpansion.lean` | `treeWeight`, `distributional_twoTree_expansion`, `parity_balance_identity`, `sum_odd_sub_even_treeWeight` |
| §6.2, Loop & Local Transport Primitives | `sec:samp-algorithm` | `LocalConditioning.lean`, `DynamicPassCore.lean`, `DynamicPass.lean` | `iterLoopPMF`, `iterLoopPMF_marginal`, `iterLoopPMF_exp_cost_le`, `localCondDrawPMF`, `localCondDrawPMF_cost`, `localCondDrawPMF_spec`, `localUnifRedrawPMF`, `localUnifRedrawPMF_spec`, `seqKernel_transport` |
| §6.2 (Local preparation and termination) | `sec:samp-algorithm` | `UpdatePlan.lean`, `FiniteLoop.lean` | `prepareUpdate`, `loopContMass_tsum_ne_top`, `iterLoopOrPure_hasFiniteCost` |
| §6.2, One-Pass Kernel & Loop Linearity | `sec:samp-algorithm` | `UpdatePassCore.lean`, `UpdatePass.lean` | `solMeasurePMF`, `iterLoopOrPure`, `iterLoopPMF_marginal_avg`, `iterLoopPMF_cost_avg_le`, `updatePostRoutePMF`, `updateTreeBranchPMF`, `updatePassPMF`, `updateTreeBranchPMF_avg` |
| §6.2, Algorithm 4 (`Update`) & Lemma 6.2 | `alg:samp-update`, `lem:samp-insert-erase-completed` | `ExactSamplingCore.lean`, `ExactSampling.lean` | `UpdatePassSpec`, `updatePassPMF_spec`, `updatePMF`, `update_branching_factor_lt_quarter`, `UpdatePMFSpec`, `updatePMF_correctness_and_efficiency` |
| §6.3.1 (Local experiments and grouped checks) | `alg:samp-propose` | `LocalExperiment.lean`, `ProposalPlan.lean`, `ProposeStageCore.lean` | `localExpTrial`, `localExpPMF`, `localExpPMF_spec`, `prepareProposal`, `prepareProposal_steps_le`, `runProposalPlan` |
| §6.3, Tree Weights & Biased Proposals | `sec:samp-propose` | `TreeWeightsCore.lean`, `TreeWeights.lean`, `BiasedSamplingCore.lean`, `BiasedSampling.lean`, `ProposeStageCore.lean`, `ProposeStage.lean` | `sum_treeWeight_bounds`, `sum_treeWeight_moments`, `initialPropPMF`, `initialPropPMF_prob_some`, `biased_selectedTreeSize_moments`, `proposeStage23_spec` |
| §6.3, Algorithm 5 (`Propose`) & Lemma 6.3 | `alg:samp-propose`, `lem:samp-tree-law` | `ProposeStageCore.lean`, `SamplingPropose.lean` | `proposePMF`, `ProposeLawSpec`, `proposePMF_correctness_and_efficiency` |
| §6.3.2, Algorithm 6 (`ReciprocalTest`) walk analysis & Lemma 6.5 | `alg:samp-reciprocal-test`, `lem:samp-reciprocal-test` | `ReciprocalTest.lean`, `ReciprocalTestLoop.lean` | `walkHitProb`, `coinLoop`, `coinLoop_invocations_eq`, `walkStep`, `walkWidth_reachable`, `reciprocalTestCosted`, `reciprocalTestCosted_spec`, `reciprocalTestCosted_calls` |
| §6.4, Algorithm 7 (`Route`) & Lemma 6.4 | `alg:samp-route`, `lem:samp-parity-pairing` | `SamplingRoute.lean` | `route_flip_invariance`, `routePMF`, `RoutePMFSpec`, `routePMF_correctness` |
| §6 (Sampling with fair bits) | `thm:fpaus-sampling-LLL` | `FairProposal.lean`, `FairSampling.lean` | `initialPropPMF_bits`, `proposePMF_bits`, `routeFromBits`, `updatePMF_bits`, `exactSamplerFromBits`, `exact_sampling_fair_bits` |
| Appendix A (Hardness Threshold & Self-Reduction) | `app:known-lower-bound` | `Main.lean` | `appendixA_threshold_inequality`, `boolean_harris_fkg_real`, `boolean_harris_fkg_monotone`, `appendixA_self_reduction_marginal_ge` |
| §5.3 (Interruption during a binary draw) | — | `ExecutionSupport.lean` | `Budgeted.fromBits_support`, `Budgeted.fromBits_timeout_path` |
| §§6.2–6.3 (Joint support of finite executions) | — | `ExecutionSupport.lean`, `Main.lean` | `rejectLoop_retry_path`, `localExpPMF_retry_path`, `initialPropPMF_retry_path`, `localCondDrawPMF_retry_path`, `reciprocalTestCosted_retry_path`, `drawFromBits_retry_path`, `reciprocalTestCosted_up_path`, `witness_retry_paths` |
| Non-Degenerate Joint-Hypothesis Witnesses | — | `Main.lean` | `witnessCSP`, `witnessCSP_satisfiesCountingLLL`, `witnessCSP_nontrivial_twoTree`, `witnessCSP_partitionFun_bounds`, `witness_satisfies_main_theorems`, `witness_fair_bits`, `witness_integer_count` |

## Formalization Notes

### Execution and the cost model

The deterministic programs use PaperLib's `OracleAlg` with the scope-restricted
query type `CSPEvalQuery Φ`. Their accuracy proofs use `Φ.evalOracle`. Their
cost bounds quantify over every oracle. Each local tally includes the work to
enumerate assignments, prepare scope entries for the queries and accumulate
the counts.
`enumerateTrees` builds the rooted trees by level, counts candidate visits
including repeated extensions, and deduplicates the next level. For each emitted
tree, `detLocalData` constructs the trace, boundary and recursive prefixes.
`detMargEstAlg` includes the counters returned by both traversals.

For randomized programs, `CostedPMF α` is the joint law of the result, number
of constraint evaluations and number of steps. `costBind` branches on the result
and adds both counters along the branch taken. A local evaluation uses the actual
constraint on the assignment supplied to it. `loopPMF` takes the increasing
limit of the masses of completed finite executions. Its default receives any
mass of nontermination. The proofs establish almost sure termination on the
inputs where the algorithm is used. In particular, `UpdatePMFSpec.terminates`
applies to every supported initial assignment. `updatePassPMF` starts with
the proposal and does no global solution-membership test.

- **Algorithms 2 and 5.** `lazyTreePMF` queries the root, then visits the least
  eligible candidate at each step. On acceptance it extends the frontier by
  scanning adjacency lists. On rejection it removes the candidate. It fills
  the remaining boundary variables and checks the boundary at completion.
  `selectTreePMF` uses `drawChecked`. `initialPropPMF` uses `localExpPMF`,
  which repeats the local draw and evaluation until a violation or a stop
  coin. `localExpPMF_spec` derives $2/(1+p_c)$ expected evaluations.
  `lazyTreePMF_eq` couples the adaptive execution to a product space for
  analysis. `prepareProposal` groups the remaining checks by their first owner.
- **Algorithm 3 and the counting cutoff.** `recipStep` calls the estimator
  afresh and accumulates the product and sum up to the first zero.
  `recipSeriesPMF_apply` identifies its joint law with the series used to
  prove the moments. `Budgeted` checks the remaining query and step budgets
  before each instruction. `randCountBudget_implements` identifies the mass
  of every completed outcome with both counters. On exhaustion the program
  stops with the costs incurred so far and `randCountTruncPMF` returns zero.
- **Algorithm 4.** `drawViolation` redraws each disjoint tree scope until it
  witnesses a violation. `localAttemptOn` fills the remaining variables
  and evaluates the free boundary. Failure restarts the attempt.
  `localCondDrawPMF_prob_eq` proves the conditional law and
  `localCondDrawPMF_cost` derives the expectation `localCondDrawExpQueries`
  from the executed trials. The reverse redraw visits each variable once.
  `prepareUpdate` supplies the lists used by both branches and records
  the work to build them.
- **Algorithm 6.** `coinLoop` calls the input procedure and branches on its
  bit. `coinLoop_invocations_eq` derives the joint law of the returned bit
  and call count by unfolding this loop. `walkStep` updates the two counters
  and implements the early returns.
  For $B=\Pr[\mathcal O=0]\ge e^{-3/10}$, `reciprocalTestCosted_spec`
  proves acceptance probability $1/(2B)$ and bounds the accumulated costs.
  `reciprocalTestCosted_calls` counts one query per invocation and proves
  at most $3/B$ expected invocations and ten expected additional steps.
  The walk uses `drawFromBits` for its counter-dependent uniform choice.
  Every live iteration charges $\lceil\log_2(2j)\rceil$ for its counter
  update. `walkWidth_reachable` proves that both counters fit this width
  at every reachable state. The drift of $11ij/2$ covers the counter cost
  and the bits used by all retries. The test takes only the oracle procedure
  as input.
- **Algorithm 7.** `routeTrace` records the search in reverse order.
  `markTrace` evaluates the visited constraints and marks affected vertices.
  `routeWork_val` identifies the computed safe set and `routeWork_cost`
  bounds the queries and traversal steps.

### Checks on the joint output and cost laws

`ExecutionSupport.lean` constructs finite paths and proves that their exact
output and costs have positive probability. In `Main.lean`, `witness_retry_paths`
specializes the results to the width-seven Boolean example. For every positive
integer $r$, the following outcomes are in the respective supports.

| Procedure and outcome | Queries | Steps |
| --- | ---: | ---: |
| Stage 1 of the proposal returns no tree | $r$ | $16r+1$ |
| The singleton conditional draw succeeds | $r$ | $15r$ |
| The reciprocal test accepts immediately | $0$ | $1$ |
| The first up-step accepts after $r-1$ discarded binary words | $3$ | $52+2(r-1)$ |
| The reciprocal test rejects after $r+1$ local calls | $r+1$ | $16(r+1)+3$ |

### Fair-bit draws and interruption

`bitWord` draws one unbiased bit for each position. `chooseIndex` discards
words outside the domain, counting the bits and the comparison on every
attempt. For each set of outputs, `TimeRefinement` compares the expected
work multiplied by its indicator. This stronger comparison allows later
decisions to depend on earlier outputs. `iterLoopOrPure_eq_loopPMF` proves
that summing over first-return times and taking the increasing limit of
completed paths agree, including both accumulated costs.

`randCountCapped (.bits q)` checks the remaining budget before each bit
and before each range test. `Budgeted.fromBits_support` proves that a draw
interrupted at a budget of $t$ steps has used exactly $t$ steps and zero
queries. If the domain size is not a power of two, `fromBits_timeout_path`
exhibits this outcome for every $t$, even partway through a binary word.

`randCountBudget_realizes` matches its completed
paths to an unrestricted execution with the same costs. The accuracy proof
transfers the untruncated law, then applies the query and time cutoffs to
that execution. `exactSamplerFromBits` uses these same indexed draws for
variables and for the final choice from the computed safe set. The bound
uses `safeSet_subset` to account for every recursive routing call.

### Integer arithmetic in the randomized counter

`integerCountBudget` runs the same tree search and marginal recursion with
signed integers. It reserves work before updating each register. The width
of an integer is one sign bit plus the binary length of its magnitude.
Addition and subtraction charge the sum of operand widths. Schoolbook
multiplication charges their product. In Algorithm 3 the width of the new
product is bounded by the sum of its input widths when reserving the addition.
`Priced.reciprocal` bounds expected work by $2T+4$ for input work bounded
in expectation by $T$, and bounds the mean output width by three bits.

For a batch of $L$ samples, `intFactor` forms $L$ minus the sample sum.
`integerCount` multiplies the batch numerators and the domain sizes and
returns the signed result over $L^m$. A timeout returns $0/1$.
`randomized_counting_integer` proves the same $13/16$ success guarantee.
Every outcome uses at most $16(4mL+1)$ queries. Write $b(x)$ for `Nat.size`,
$u=n(b(q)+1)+2$, $v=m(b(L)+3)+2$, and
$T=12F(q)(k+1)+128(D+1)^2$. The step cap `integerStepCap` is

$$
16\bigl(mL(T+3b(L)+7)+(u+2v)^2+m+1\bigr).
$$

Here $L$ is `randBatchSize` and $mL\le n(D+1)+8n^2/\varepsilon^2$.
The proof bounds the mean width of every partial sum and uses independence
between factors when charging their product. Computation time and the
returned value of a single factor may be correlated.

### Interpretation and limits

The step bounds count scope entries when preparing queries, visits to graph
and prefix lists, arithmetic updates and indexed set operations. The primitive
versions charge one operation per uniform variable draw or uniform safe choice.
The fair-bit versions execute rejection sampling for those choices. Algorithm
6 uses fair bits directly for its auxiliary uniform choice in both versions.

The bounds assume access to active adjacency lists and ordered iteration over
indexed sets. `dependencyTable` constructs the input graph from the scope lists
in at most $m+km(D+2)$ steps, counting repeated encounters. `activeRow_val`
identifies rows filtered by a recursive subinstance with `depList`. For a
frontier expansion, `indexedExpansion_eq` preserves the state and accounts
for the extra visits to inactive entries. `indexedExpansion_steps_le`
includes those visits in its bound of $2(D+1)^2$.

Alternatively, `ActiveGraph` maintains the active lists. Each membership
edit visits only the full neighbors of the changed constraint, updating
their buckets even if they are currently inactive. `ActiveGraph.read_eq`
proves equality of the ordered lists, including empty rows. The cost is
one flag write plus one update per neighbor, at most $D+1$ operations.
`roots_spec` includes shared preprocessing and all initial prefix edits.
`subproblems_spec` and `fromTrace_spec` verify the recursive families,
roots and row iterators and bound the cost of the corresponding scans by
$D+1$ times the abstract bounds.

The headline bounds use the active adjacency list interface. They exclude
shared preprocessing and the extra work of maintaining those lists.
Indexed operations have unit cost. Arithmetic is charged by width in
the integer counter and in the walk of Algorithm 6. The remaining arithmetic
updates have unit cost.
The integer program receives the batch size and budgets as natural numbers.
Their choice from a real tolerance is part of the theorem. The digit charges
model arithmetic on the sample values and the final ratio. A full verification
of the binary machine model in Section 2.4 would also require implementations
of the indexed data structures, address and control operations, and the
underlying arithmetic routines.

### Foundations and witnesses

The package uses PaperLib's local lemma and conditional local lemma, Cayley's
formula, step-counted oracle algorithms and Lambert $W$ series, together with
Mathlib's finite uniform and Bernoulli measures. The local lemma distribution
and Cayley imports are private proof dependencies in `BasicCore` and `Basic`.
Under Condition 1.1, `CSPFormula.partitionFun_pos_of_countingLLL` supplies the
positivity needed to condition on solution sets. The local rejection proof
uses `localCond_pos` on trees of positive event mass.

`Main.lean` checks all three main theorems on `witnessCSP`, a width-seven
Boolean instance with 19 variables, three constraints, $D=2$ and $p=1/128$.
It proves that the graph is nontrivial, that $\{0,2\}$ is a $2$-tree and
that $0<Z<2^{19}$. At $\varepsilon=1/2$, `witness_fair_bits` bounds counting by
2,128 evaluations and 92,160 steps on every path, including timeouts. It bounds
the exact sampler by 2,100 evaluations and 4,536,114 steps in expectation.
With the same batch size of 11, `witness_integer_count` proves the same
2,128-query cap and a cap of 997,504 steps including digit charges.
The shared dependency table takes at most 87 steps, or at most 96 with
all initial prefix edits. `witness_graph_edits` removes the middle vertex
of the path, checks that both endpoints become isolated, then restores the
entire index. Each edit takes exactly three operations.

For Appendix A, it verifies the strict threshold inequality
using irrationality of $e$ and proves the marginal lower bound by Harris–FKG
on the Boolean cube.
