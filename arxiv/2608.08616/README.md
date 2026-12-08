# Formalization of `arXiv:2608.08616v3`: A Counting and Sampling Lovász Local Lemma

## Source & Attribution

- **Title:** *A Counting and Sampling Lovász Local Lemma*
- **Authors:** Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou
- **Source:** <https://arxiv.org/abs/2608.08616> (`arXiv:2608.08616v3`, updated 2026-10-08)
- **License:** Author-contributed under `LicenseRef-arXiv-nonexclusive-distrib-1.0` (`arXiv-1.0`) and the Google Contributor License Agreement (CLA). This Lean 4 formalization is licensed under the Apache License, Version 2.0 (see [`LICENSE`](LICENSE)).

## Scope

This standalone Lean 4 package (`namespace Papers.arxiv_2608_08616`) formalizes the full mathematical and algorithmic content of `arXiv:2608.08616v3`:

- **Section 1–2 (CSP Model, LLL, and $2$-Trees):** general finite-domain CSPs, evaluation-oracle model, symmetric Counting and Sampling LLL condition $4 e p (D + 1)^2 \le 1$, Lovász Local Lemma, Haeupler–Saha–Srinivasan conditional LLL, dependency and square graphs, $2$-trees, and Borgs–Chayes–Kahn–Lovász rooted connected-set / $2$-tree enumeration.
- **Section 3 (Canonical $2$-Tree Expansion and Correlation Decay):** constraint marginals, greedy canonical $2$-tree extractor (Algorithm 1), free constraints, canonical fiber inversion, exact $2$-tree inclusion–exclusion recurrence, product reciprocal Lipschitz bound, and correlation decay.
- **Section 4 (Deterministic Approximate Counting):** boundary free-constraint reduction, truncated $2$-tree marginal recursion, evaluation-oracle deterministic counting algorithm, and the deterministic approximate counting theorem (Theorem 1.2).
- **Section 5 (Randomized Approximate Counting):** alternate $2$-tree recursion, Cayley–Lambert $W$ bounds, zero-terminated reciprocal series estimator (Algorithm 3), randomized marginal estimator (Algorithm 2), unbiasedness, second-moment and efficiency bounds, and the randomized approximate counting theorem (Theorem 1.3).
- **Section 6 (Near-Linear Time Exact Sampling):** distributional $2$-tree expansion and parity balance, reciprocal acceptance test via a contracted $(+2, -1)$ random walk (Algorithm 6), weighted $2$-tree proposals (Algorithm 5), parity routing (Algorithm 7), dynamic insertion/deletion sampler (Algorithm 4), and the near-linear time exact sampling theorem (Theorem 1.4).
- **Appendix A (Hardness Lower Bound Verification) & Witnesses:** threshold inequality verification for $p D^2 < 4 e^2$, Harris / FKG positive correlation on the Boolean cube, monotone self-reduction marginal lower bounds, and a concrete non-degenerate joint-hypothesis CSP witness.

## Section-to-Module Map

All declarations live inside `namespace Papers.arxiv_2608_08616` across 20 modules under `Papers/arxiv_2608_08616/`. Numbering follows the compiled LaTeX output of `arXiv:2608.08616v3` (shared section-reset counter), paired with the source `\label` keys.

| Source Section / Item | Source Label | Lean Module | Key Lean Declaration(s) |
| :--- | :--- | :--- | :--- |
| §1, Assumption 1 (Evaluation Oracle) | `assumption:evaluation-oracle` | `DeterministicCounting.lean` | `CSPEvalQuery`, `CSPFormula.evalOracle` |
| §1, Condition 1.1 ($4 e p (D+1)^2 \le 1$) | `cond:sym-counting-LLL` | `Basic.lean` | `CountingLLLCondition`, `CSPFormula.SatisfiesCountingLLL` |
| §1 & §4.2, Theorem 1.2 (Deterministic Counting) | `thm:fptas-counting-LLL` | `DeterministicCounting.lean` | `detCountAlg`, `deterministic_approximate_counting` |
| §1 & §5.3, Theorem 1.3 (Randomized Counting) | `thm:fpras-counting-LLL` | `RandomizedCounting.lean` | `randCountTruncPMF`, `randomized_approximate_counting` |
| §1 & §6.2, Theorem 1.4 (Exact Sampling) | `thm:fpaus-sampling-LLL` | `ExactSampling.lean` | `exactSamplerPMF`, `exact_sampling_near_linear_time` |
| §2.1 (CSPs & Product Measures) | `sec:preliminaries` | `Basic.lean` | `CSPFormula`, `Assignment`, `solSet`, `partitionFun`, `uniformProb`, `condProb`, `solMeasure` |
| §2.2, Theorem 2.1 (Lovász Local Lemma) | `thm:locallemma` | `Basic.lean` | `csp_lovasz_local_lemma`, `CSPFormula.partitionFun_pos_of_countingLLL` |
| §2.2, Theorem 2.2 (HSS Conditional LLL) | `thm:HSS` | `Basic.lean` | `csp_haeupler_saha_srinivasan`, `CSPFormula.condProb_le_of_countingLLL` |
| §2.3, Definition 2.3 (Dependency Graph) | `def:dependency-graph` | `Basic.lean` | `CSPFormula.depGraph`, `sqGraph`, `inclNbr`, `inclNbrTwo`, `depDeg` |
| §2.3, Definition 2.4 ($2$-Tree) | `definition:2-tree` | `Basic.lean` | `IsTwoTree`, `CSPFormula.twoTrees` |
| §2.3, Lemma 2.5 (Connected Subsets) | `lemma:number-of-component` | `Basic.lean` | `card_connected_subsets_le_exp_mul_pow` |
| §2.3, Corollary 2.6 ($2$-Tree Count) | `cor:num-2-tree` | `Basic.lean` | `card_twoTrees_size_le_exp` |
| §3.1, Lemma 3.1 (Marginal Bound) | `lem:marginal-bound` | `TwoTreeExpansion.lean` | `CSPFormula.marginalViolProb`, `CSPFormula.marginalViolProb_bounds` |
| §3.2, Algorithm 1 (`Tree`) & Lemma 3.2 | `Alg:gen-tree`, `lem:property-2-tree` | `TwoTreeExpansion.lean` | `canonicalTreeLoop`, `canonicalTree`, `canonicalTree_mem_twoTrees`, `canonicalTree_fixed_point` |
| §3.2, Definition 3.3 (Free Constraints) | `def:bad-and-free` | `TwoTreeExpansion.lean` | `freeConstraints` |
| §3.2, Lemma 3.4 (Canonical Inversion) | `lem:property-gen-tree` | `TwoTreeExpansion.lean` | `canonicalTree_eq_iff` |
| §3.3, Lemma 3.5 ($2$-Tree Recursion) | `lemma:2-tree-expansion-recursion` | `TwoTreeExpansion.lean` | `twoTree_pointwise_identity`, `twoTree_expansion_refined`, `twoTree_expansion_recursion` |
| §3.4, Lemma 3.6 (Correlation Decay) | `lem:2-tree-expansion-correlation-decay` | `TwoTreeExpansion.lean` | `twoTree_single_bound`, `twoTree_correlation_decay_sub`, `twoTree_correlation_decay` |
| §3.4, Claim 3.7 (Product Lipschitz) | `claim:product-lipshitz` | `TwoTreeExpansion.lean` | `product_reciprocal_lipschitz` |
| §4.1, Lemma 4.1 (Marginal Estimator Cost) | `lem:ratio-2-tree-efficiency` | `DeterministicCounting.lean` | `detMargEstAlg`, `run_detMargEstAlg`, `steps_detMargEstAlg_le` |
| §4.1, Lemma 4.2 (Boundary Free Reduction) | `lem:free-1-probability` | `TruncatedRecursion.lean` | `freeOne`, `freeConstraints_sdiff_freeOne`, `condProb_allViolSet_free_eq_freeOne`, `card_freeOne_le` |
| §4.1, Lemma 4.3 (Truncated Accuracy) | `lem:ratio-2-tree-correctness` | `TruncatedRecursion.lean` | `truncMargEst`, `truncMargEst_correctness` |
| §5–6 (Cost-Tracked Distributions) | — | `CostedPMF.lean` | `CostedPMF`, `HasFiniteMoments`, `pmf_markov`, `pmf_chebyshev`, `costIidAvg_moments` |
| §5.1, Lemma 5.1 (Alternate Recursion) | `lemma:2-tree-expansion-recursion-alternate` | `AlternateExpansion.lean` | `twoTree_expansion_alternate`, `selectTreePMF`, `selectTreePMF_prob_some` |
| §5.2, Algorithm 2 (`RandMargEst`) | `Alg:random-marginal-estimate` | `RandMargEst.lean` | `randMargEstPMF` |
| §5.2.1, Algorithm 3 (`RecipEst`) & Lemma 5.4 | `Alg:reciprocal-estimate`, `lem:reciprocal-correctness` | `RecipSeries.lean` | `recipSeriesPMF`, `recipSeriesPMF_correctness` |
| §5.2.2, Lemma 5.5 (Rooted Tree Coefficients) | `lem:rooted-tree-coefficients` | `Basic.lean`, `AlternateExpansion.lean` | `card_connected_subsets_le_upsilon`, `card_twoTrees_size_le_upsilon`, `tsum_upsilon_mul_exp_neg` |
| §5.2.2, Lemma 5.6 (Unbiasedness & 2nd Moment) | `lem:random-marginal-estimate-correctness` | `RandMargEst.lean` | `randMargEstPMF_correctness` |
| §5.2.3, Lemma 5.7 (Randomized Efficiency) | `lem:random-marginal-estimate-efficiency` | `RandomizedCounting.lean` | `expected_selectedTreeSize_le`, `randMargEstPMF_efficiency` |
| §6.1, Lemma 6.1 (Distributional Expansion) | `lem:distributional-2-tree-expansion` | `DistributionalExpansion.lean` | `treeWeight`, `distributional_twoTree_expansion`, `parity_balance_identity`, `sum_odd_sub_even_treeWeight` |
| §6.2, Loop & Local Transport Primitives | `sec:samp-algorithm` | `DynamicPass.lean` | `iterLoopPMF`, `iterLoopPMF_marginal`, `iterLoopPMF_exp_cost_le`, `localCondDrawPMF_spec`, `localUnifRedrawPMF_spec`, `seqKernel_transport` |
| §6.2, One-Pass Kernel & Loop Linearity | `sec:samp-algorithm` | `UpdatePass.lean` | `solMeasurePMF`, `iterLoopOrPure`, `iterLoopPMF_marginal_avg`, `iterLoopPMF_cost_avg_le`, `updatePostRoutePMF`, `updateTreeBranchPMF`, `updatePassPMF`, `updateTreeBranchPMF_avg` |
| §6.2, Algorithm 4 (`Update`) & Lemma 6.2 | `alg:samp-update`, `lem:samp-insert-erase-completed` | `ExactSampling.lean` | `updatePassPMF_spec`, `updatePMF`, `update_branching_factor_lt_quarter`, `updatePMF_correctness_and_efficiency` |
| §6.3, Tree Weights & Biased Proposals | `sec:samp-propose` | `TreeWeights.lean`, `BiasedSampling.lean`, `ProposeStage.lean` | `sum_treeWeight_bounds`, `sum_treeWeight_moments`, `initialPropPMF_prob_some`, `biased_selectedTreeSize_moments`, `proposeStage23_spec` |
| §6.3, Algorithm 5 (`Propose`) & Lemma 6.3 | `alg:samp-propose`, `lem:samp-tree-law` | `SamplingPropose.lean` | `proposePMF`, `proposePMF_correctness_and_efficiency` |
| §6.3.2, Algorithm 6 (`ReciprocalTest`) & Lemma 6.5 | `alg:samp-reciprocal-test`, `lem:samp-reciprocal-test` | `ReciprocalTest.lean`, `TreeWeights.lean` | `reciprocalTestPMF`, `reciprocalTest_correctness_and_calls`, `reciprocalTestCosted_spec` |
| §6.4, Algorithm 7 (`Route`) & Lemma 6.4 | `alg:samp-route`, `lem:samp-parity-pairing` | `SamplingRoute.lean` | `route_flip_invariance`, `routePMF`, `routePMF_correctness` |
| Appendix A (Hardness Threshold & Self-Reduction) | `app:known-lower-bound` | `Main.lean` | `appendixA_threshold_inequality`, `boolean_harris_fkg_real`, `boolean_harris_fkg_monotone`, `appendixA_self_reduction_marginal_ge` |
| Non-Degenerate Joint-Hypothesis Witnesses | — | `Main.lean` | `witnessCSP`, `witnessCSP_satisfiesCountingLLL`, `witnessCSP_nontrivial_twoTree`, `witnessCSP_partitionFun_bounds`, `witness_satisfies_main_theorems` |

## Formalization Notes

- **Foundations and upstream reuse:** All proofs are formalized under standard Lean axioms on top of Mathlib and PaperLib, reusing `PaperLib.Probability.Combinatorics.LocalLemmaDistribution` (LLL and HSS conditional LLL), `PaperLib.Combinatorics.LabeledTree.Cayley` (Cayley's formula for rooted connected-set and $2$-tree enumeration), `PaperLib.Computability.QueryComplexity.StepCountedOracle` (evaluation-oracle query and step accounting), and `PaperLib.Analysis.SpecialFunctions.LambertWSeries` (Lagrange inversion / Cayley–Lambert $W$ series).
- **Computational and oracle models:**
  - Deterministic algorithms in Section 4 are represented explicitly as step-counted evaluation-oracle decision trees (`QueryComplexity.OracleAlg`) over `CSPEvalQuery Φ`, yielding worst-case bounds on both oracle queries and computational steps for arbitrary oracles.
  - Randomized algorithms in Sections 5 and 6 are modeled as discrete cost-tracked probability distributions `CostedPMF α := PMF (α × ℕ × ℕ)` recording exact output distributions jointly with evaluation-oracle query counts and computational step counts.
- **Totalization guards:** Conditional probabilities (`condProb`) and uniform solution distributions (`solMeasure`) are guarded in all theorems by proved partition-function positivity (`CSPFormula.partitionFun_pos_of_countingLLL` under the Counting and Sampling LLL condition, and Harris–FKG positivity in Appendix A).
- **Non-vacuity witnesses:** `Main.lean` constructs an explicit 3-clause width-7 Boolean CSP `witnessCSP` on `Fin 19` ($q = 2$, $k = 7$, $D = 2$, $p = 1/128$) whose dependency graph is the nontrivial path $0 - 1 - 2$, containing the size-2 $2$-tree $\{0, 2\}$ and satisfying $0 < Z < 2^{19}$, and directly instantiates the headline theorems on it (`witness_satisfies_main_theorems`).
- **Appendix A hardness verification:** The strict bound $4(d/A)^2 < 4 e^2$ in `appendixA_threshold_inequality` includes an elementary self-contained Fourier irrationality proof that $e \cdot A \notin \mathbb{N}$ for every $A \ge 1$, and the positive-correlation step in the sampling self-reduction (`appendixA_self_reduction_marginal_ge`) is backed by a complete inductive proof of the Harris / FKG inequality on the Boolean cube (`boolean_harris_fkg_real`, `boolean_harris_fkg_monotone`).
