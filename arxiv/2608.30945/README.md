# Breaking the Exponential Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem (`arXiv:2608.30945`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This work package formalizes *Breaking the Exponential Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem* by Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, and Soheil Mohammadkhani (`arXiv:2608.30945v1`) in Lean 4 (`v4.36.0`). All declarations live in `namespace Papers.arxiv_2608_30945`. They depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and contain zero `sorry`s.

## Source & Attribution

- **Title:** *Breaking the Exponential Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*
- **Authors:** Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
- **Source:** <https://arxiv.org/abs/2608.30945v1> (`arXiv:2608.30945v1`)
- **Source license:** `LicenseRef-arXiv-nonexclusive-distrib-1.0` (contributed by the authors under the Google CLA)
- **Code license:** Apache-2.0 (see [`LICENSE`](LICENSE))
- **How this was made:** AI agents wrote this formalization, directed by Mahdi JafariRaviz, an
  author of the paper, who set its requirements (the models of computation, the form of the one
  added hypothesis, and faithfulness to the paper). Claude Opus 5.5 wrote the formal statements,
  planned and reviewed the work, and merged it. Gemini agents wrote most of the proofs. AI agents
  also audited the statements against the paper (see `formalization.yaml`, `automation`).

## What Is Formalized

All eight main theorems (`theorem_1` through `theorem_8`) and Corollary 6.1 (`corollary_6_1`) are proved unconditionally. The word-RAM running-time bounds of Propositions 3.2, 3.6, and 5.9 are proved from the single added hypothesis `MinCostFlowStatement`. All of them are collected in [`Theorems.lean`](Papers/arxiv_2608_30945/Theorems.lean) with each full statement written out in its signature:

- **Theorems 1 and 2 (unweighted polynomial-time algorithms):** Let `G` be a directed graph with terminals `T = {t_1, …, t_k}` and capacities summing to `|V \ T|`. The algorithm `Algorithm.glSolve` runs in polynomial time and partitions `V` into parts `V_1, …, V_k` with `t_i ∈ V_i`, `|V_i| = c_i + 1`, and `G[V_i]` connected to `t_i`. This holds when `G` is `k`-`T`-connected (Theorem 1) and under the weaker Flow-Essential Assignment Condition (Theorem 2).
- **Theorems 3 and 4 (weighted polynomial-time algorithms):** Assume non-terminals have positive integer weights. The algorithm `Algorithm.glWeightedSolve` (Algorithm 4, `GLWeightedPartition`) runs in polynomial time and returns a connected partition whose non-terminal weight in part `V_t` is at most `c_t + w_max - 1`. This holds under `k`-`T`-connectivity with `∑ w_v ≤ ∑ c_t` (Theorem 3) and under the Flow-Essential Split-Assignment Condition (Theorem 4).
- **Theorem 5 and Corollary 6.1 (near-linear DAG algorithms):** On a `k`-`T`-connected DAG, deterministic word-RAM programs (`glDAGProgram` and `glDAGUnweightedProgram`) compute the weighted and unweighted partitions in `O(1 + n + m log n)` instructions.
- **Theorem 6:** Starting from a flow-essential assignment, `Algorithm.glPartition` (Algorithm 2) stops within the proved step budgets in polynomial time and returns the required partition.
- **Theorems 7 and 8 (local connectivity):** Appendix B proves the incremental step (Theorem 8) and deduces the Győri–Lovász theorem under the local connectivity condition (Theorem 7) for any finite vertex type.
- **Supporting theory and Appendix A:** Every lemma, corollary, and definition of Sections 2–6 and Appendices A–B is proved unconditionally. This includes Menger's theorem for terminal connectivity (Lemma 2.4), tightest minimum cuts (Lemmas 2.6 and 2.9, Corollary 2.7), and essential-terminal properties (Lemmas 3.1 and 3.3). It also includes the flow reductions of Propositions 3.2 and 3.6, the polynomial-time compact connectivity test (Lemma A.12, Corollary A.15), the `9`-terminal all-edges-compact-critical graph (Lemma A.16), and the formal statement of Conjecture A.5 (`ConjectureA5`, for a nonempty terminal set; see slip 5 under Formalization Notes).
- **Propositions 3.2, 3.6, and 5.9 (almost-linear running times on the word RAM):** Assuming `MinCostFlowStatement` (Theorem 1.1 of `[BCKLPPSS23]`), deterministic word-RAM programs compute the essential terminals of one vertex (Proposition 3.2), compute a minimum-cost flow-essential split-assignment or report that none exists (Proposition 3.6), and run Algorithm 4 (Proposition 5.9) within the paper's running-time bounds. These are `proposition_3_2`, `proposition_3_6`, and `proposition_5_9` in `Theorems.lean`, proved in `RAM/Essential/Proposition.lean`, `RAM/SplitCost/Proposition.lean`, and `RAM/Step/Proposition.lean`. The programs follow the proofs in the paper: one maximum-flow call for Proposition 3.2, one minimum-cost flow call after `n` essential-terminal computations for Proposition 3.6, and one iteration of Algorithm 4 per step for Proposition 5.9, with flow calls only through the program that `MinCostFlowStatement` provides.

## Conditional Hypotheses

One published result is taken as a hypothesis. Nothing else is assumed.

- **`MinCostFlowStatement`** (namespace `Papers.arxiv_2608_30945.MinCostFlow`, defined in [`Statement/AlmostLinearFlow.lean`](Papers/arxiv_2608_30945/Statement/AlmostLinearFlow.lean) with its problem in [`Statement/MinCostFlow.lean`](Papers/arxiv_2608_30945/Statement/MinCostFlow.lean)).
  - **Source:** Theorem 1.1 of `[BCKLPPSS23]`: J. van den Brand, L. Chen, R. Kyng, Y. P. Liu, R. Peng, M. Probst Gutenberg, S. Sachdeva, A. Sidford, *A Deterministic Almost-Linear Time Algorithm for Minimum-Cost Flow*, FOCS 2023, DOI [10.1109/FOCS57990.2023.00037](https://doi.org/10.1109/FOCS57990.2023.00037), `arXiv:2309.16629v1`.
  - **Statement:** There is one `rand`-free `Cslib.WordRAM` program that, on every valid minimum-cost flow instance with `n` vertices, `m` edges, integer capacities and demands of absolute value at most `U`, and integer costs of absolute value at most `C`, returns an exact minimum-cost flow or reports that none is feasible. It does so within `K · n + (m + 2)^{1 + ε(m)} log(U + 2) log(C + 2)` instructions on words of `c` times the bit length of the input length plus its largest number (`wordSize`), for constants `c` and `K` and a function `ε` tending to `0`.
  - **Status:** Published and peer reviewed. `PaperLib` has no `megatheorem` for it, and a proof is far larger than this package: an example Lean formalization of Theorem 1.1, on a different word-RAM model, has about 1.7 million lines ([`MinCostFlowAlmostLinear`](https://github.com/mahdi-jfri/MinCostFlowAlmostLinear/tree/f9954ce0cef2b2c1e5b2d76822c95998e93c4177)).
  - **Results that assume it:** `proposition_3_2`, `proposition_3_6`, and `proposition_5_9` (`Theorems.lean`), through `Proposition32Statement`, `Proposition36Statement`, and `Proposition59Statement` (`Statement/RunningTime.lean`). None of Theorems 1–8, Corollary 6.1, or any polynomial-time or structural result assumes it.

## Model of Computation

This package builds only on `PaperLib`, which supplies Mathlib, TauCeti, cslib, and cslib-frontier.

- **Polynomial time (Theorems 1–4, Theorem 6, Lemma A.12, Corollary A.15):** Polynomial time is modeled by `Turing.MultiTapeTM.ComputableInPolyTime` from `cslib-frontier`. Inputs use binary encodings (`encInstance`, `encWeightedInstance`, `encAssignedInstance`), so weights and capacities may be exponentially large in the number of vertices. Outputs use `encList encNat` (Theorems 1–4 and Corollary A.15), `encOption (encList encNat)` (Theorem 6), and `encBool` (Lemma A.12). Each algorithm is one explicit function for all inputs. Its loops are written as `step^[budget]` using the paper's step bounds.
- **Word-RAM running times (Theorem 5, Corollary 6.1, Propositions 3.2, 3.6, and 5.9):** Finer time bounds use deterministic, `rand`-free programs (`Program.IsRandFree`) of `Cslib.WordRAM` over `Basis.standard`. Each run starts with the input list at address `0` (length followed by entries) and halts with the address of the output list (`ExecutesList` or `ComputesListInTime`). The time counts every executed instruction, including the final `halt`. Each run uses a word size `w ≥ k₀ (log N + 1)` bits (`Cslib.WordRAM.logWidth k₀ N ≤ w`) for a fixed constant `k₀ > 0`, where `N` is the number of input words. It also assumes `Cslib.WordRAM.InputFits w input`, so that the input length and every input word fit in `w` bits.

## Paper-to-Lean Map

Numbering follows the compiled `arXiv:2608.30945v1` PDF. Theorems 1–8 and Algorithms 1–9 are numbered globally; all other results are numbered per section.

| Paper item | Title / role | Lean declaration(s) | File | Status |
| :--- | :--- | :--- | :--- | :--- |
| Theorem 1 | Polynomial-time unweighted partition under `k`-`T`-connectivity | `theorem_1` | `Theorems.lean` | Proved |
| Theorem 2 | Polynomial-time unweighted partition under Flow-Essential Assignment Condition | `theorem_2` | `Theorems.lean` | Proved |
| Theorem 3 | Polynomial-time weighted partition under `k`-`T`-connectivity | `theorem_3` | `Theorems.lean` | Proved |
| Theorem 4 | Polynomial-time weighted partition under Flow-Essential Split-Assignment Condition | `theorem_4` | `Theorems.lean` | Proved |
| Theorem 5 | Weighted partition on a `k`-`T`-connected DAG in `O(m log n)` time | `theorem_5` | `Theorems.lean` | Proved |
| Theorem 6 | Correctness and polynomial time of `GLPartition` | `theorem_6` | `Theorems.lean` | Proved |
| Theorem 7 | Győri–Lovász theorem under local connectivity | `theorem_7` | `Theorems.lean` | Proved |
| Theorem 8 | Incremental step under local connectivity | `theorem_8` | `Theorems.lean` | Proved |
| Definition 1.1 | Flow-essential terminal | `IsEssential` | `Statement/Defs.lean` | Defined |
| Definition 1.2 | Flow-Essential Assignment Condition | `SatisfiesFlowEssentialAssignmentCondition` | `Statement/Defs.lean` | Defined |
| Definition 1.3 | Flow-Essential Split-Assignment Condition | `SatisfiesSplitAssignmentCondition` | `Statement/Defs.lean` | Defined |
| Definition 2.1 | Pre-terminals and contraction | `preTerminals`, `contract` | `Basic/Graph.lean`, `Statement/Relaxed.lean` | Defined |
| Definition 2.2 | Terminal connectivity and `k`-`T`-connectedness | `IsDisjointTerminalPaths`, `terminalConnectivity`, `IsKTConnected` | `Statement/Defs.lean` | Defined |
| Definition 2.3 | Cut and separator | `Cut`, `Cut.size`, `Cut.Separates`, `Cut.IsMinCut` | `Cuts/Basic.lean` | Defined |
| Lemma 2.4 | Menger's theorem for terminal connectivity | `lemma_2_4` | `Cuts/Menger.lean` | Proved |
| Definition 2.5 | Union and intersection of cuts | `Cut.union`, `Cut.inter` | `Cuts/Tightest.lean` | Defined |
| Lemma 2.6 | Submodularity of cut union and intersection | `lemma_2_6` | `Cuts/Tightest.lean` | Proved |
| Corollary 2.7 | Closure of minimum cuts under union and intersection | `corollary_2_7` | `Cuts/Tightest.lean` | Proved |
| Definition 2.8 | Tightest minimum cut | `tightestMinCut` | `Cuts/Tightest.lean` | Defined |
| Lemma 2.9 | Properties of the tightest minimum cut | `lemma_2_9` | `Cuts/Tightest.lean` | Proved |
| Lemma 3.1 | Essential if and only if in separator of tightest minimum cut | `lemma_3_1` | `Cuts/Essential.lean` | Proved |
| Proposition 3.2 | Essential terminals for one vertex via one max flow | `Algorithm.essentialTerminals_spec`, `proposition_3_2` | `Flow/EssentialSpec.lean`, `Theorems.lean` | Proved (word-RAM bound assumes `MinCostFlowStatement`) |
| Lemma 3.3 | Edge deletion changes connectivity by at most one | `lemma_3_3` | `Cuts/Essential.lean` | Proved |
| Definition 3.4 | Assignment | `assignedTo`, `IsFlowEssentialAssignment` | `Statement/Defs.lean` | Defined |
| Definition 3.5 | Flow-essential split-assignment | `IsSplitAssignment`, `IsSplitAssignmentWitness` | `Statement/Defs.lean` | Defined |
| Proposition 3.6 | Minimum-cost split-assignment via one min-cost flow | `Assign.proposition_3_6`, `proposition_3_6` | `Assign/MinCostSplit.lean`, `Theorems.lean` | Proved (word-RAM bound assumes `MinCostFlowStatement`) |
| Lemma 4.1 | Essentiality survives terminal removal | `lemma_4_1`, `lemma_4_1_deleteVertex` | `Unweighted/Removal.lean` | Proved |
| Lemma 4.2 | Removing a zero-capacity terminal | `lemma_4_2` | `Unweighted/Removal.lean` | Proved |
| Lemma 4.3 | Essentiality survives degree-one pre-terminal contraction | `lemma_4_3` | `Unweighted/Contraction.lean` | Proved |
| Lemma 4.4 | Contracting a degree-one pre-terminal | `lemma_4_4` | `Unweighted/Contraction.lean` | Proved |
| Lemma 4.5 | Existence of a non-critical edge (`ShiftAssignment`) | `lemma_4_5`, `lemma_4_5_removable` | `GL/ShiftAssignment.lean`, `Unweighted/Shift.lean` | Proved |
| Lemma 4.6 | Structure of a minimal Hall-deficient set | `lemma_4_6` | `Unweighted/Hall.lean` | Proved |
| Lemma 4.7 | Hall-deficient terminals are not essential outside their neighborhood | `lemma_4_7` | `Unweighted/Hall.lean` | Proved |
| Lemma 4.8 | Saturating pre-terminal matching | `lemma_4_8` | `Unweighted/Hall.lean` | Proved |
| Lemma 4.9 | Criticality implies assignability | `lemma_4_9` | `Unweighted/Critical.lean` | Proved |
| Definition 4.10 | Criticality cost | `criticalityCost` | `Unweighted/Shift.lean` | Defined |
| Definition 4.11 | Assignment potential | `assignmentPotential` | `Unweighted/Shift.lean` | Defined |
| Lemma 4.12 | Cycle shift decreases the potential | `lemma_4_12` | `Unweighted/Shift.lean` | Proved |
| Lemma 4.13 | Own secondary edge is not critical | `lemma_4_13` | `Unweighted/Critical.lean` | Proved |
| Lemma 4.14 | Transfer of criticality | `lemma_4_14` | `Unweighted/Transfer.lean` | Proved |
| Claim 4.14.1 | Equality of connectivities in transfer proof | `claim_4_14_1` | `Unweighted/Transfer.lean` | Proved |
| Lemma 5.1 | Removing a zero-capacity terminal (weighted) | `lemma_5_1` | `Weighted/DeleteTerminal.lean` | Proved |
| Lemma 5.2 | Contracting a degree-one pre-terminal (weighted) | `lemma_5_2` | `Weighted/Contraction.lean` | Proved |
| Definition 5.3 | Split-assignment potential | `splitAssignmentPotential` | `Weighted/Shift.lean` | Defined |
| Lemma 5.4 | Cycle shift decreases the weighted potential | `lemma_5_4` | `Weighted/Shift.lean` | Proved |
| Lemma 5.5 | A matching gives a removable edge | `lemma_5_5`, `lemma_5_5_removable` | `GLW/SafeEdge.lean`, `Weighted/Shift.lean` | Proved |
| Lemma 5.6 | Rounded parts are valid | `lemma_5_6` | `Weighted/Rounding.lean` | Proved |
| Lemma 5.7 | Essentiality survives rounding | `lemma_5_7` | `Weighted/RoundingEssential.lean` | Proved |
| Lemma 5.8 | Preservation after rounding | `lemma_5_8` | `Weighted/Rounding.lean` | Proved |
| Proposition 5.9 | Almost-linear running time of `GLWeightedPartition` | `proposition_5_9` | `Theorems.lean` | Proved (word-RAM bound assumes `MinCostFlowStatement`) |
| Corollary 6.1 | Unweighted DAG partition in `O(m log n)` time | `corollary_6_1` | `Theorems.lean` | Proved |
| Definition 6.2 | Canonical topological order | `IsTopoOrder`, `IsCanonicalTopoOrder` | `DAG/Structure.lean` | Defined |
| Lemma 6.3 | Time complexity of `GLDAGPartition` | `lemma_6_3` | `DAGProgram/Program.lean` | Proved |
| Lemma 6.4 | Characterization of `k`-`T`-connected DAGs | `lemma_6_4` | `DAG/Structure.lean` | Proved |
| Definition 6.5 | Common predecessor | `IsCommonPredecessor` | `DAG/Structure.lean` | Defined |
| Lemma 6.6 | Contractibility without a common predecessor | `lemma_6_6` | `DAG/Structure.lean` | Proved |
| Lemma 6.7 | Earliest pre-terminal is contractible | `lemma_6_7` | `DAG/Structure.lean` | Proved |
| Lemma 6.8 | Correctness of `GLDAGPartition` | `lemma_6_8` | `DAG/Correctness.lean` | Proved |
| Definition A.1 | Internally vertex-disjoint paths to terminals | `IsInternallyDisjointTerminalPaths` | `Statement/Relaxed.lean` | Defined |
| Definition A.2 | Local connectivity and local connected set | `IsLocallyConnected`, `localSet` | `Statement/Relaxed.lean` | Defined |
| Definition A.3 | Local connectivity condition | `SatisfiesLocalConnectivityCondition` | `Statement/Relaxed.lean` | Defined |
| Lemma A.4 | `k`-`T`-connectivity implies local connectivity | `lemma_A_4` | `Relaxed/Hierarchy.lean` | Proved |
| Conjecture A.5 | Contraction conjecture under local connectivity | `ConjectureA5`, `conjectureA5_fails_without_terminals` | `Statement/Relaxed.lean`, `Relaxed/EmptyGraph.lean` | Stated (for nonempty `T`) |
| Definition A.6 | Compact connectivity and compact-connected set | `IsCompactConnected`, `compactSet` | `Statement/Relaxed.lean` | Defined |
| Definition A.7 | Compact connectivity condition | `SatisfiesCompactConnectivityCondition` | `Statement/Relaxed.lean` | Defined |
| Lemma A.8 | Compact connectivity and witness assignment | `lemma_A_8` | `Relaxed/Hierarchy.lean` | Proved |
| Lemma A.9 | Compact connectivity implies local connectivity to subsets | `lemma_A_9` | `Relaxed/Hierarchy.lean` | Proved |
| Lemma A.10 | Hierarchy of `k`-`T`-, compact, and local connectivity | `lemma_A_10` | `Relaxed/Hierarchy.lean` | Proved |
| Corollary A.11 | Partition existence under compact connectivity | `corollary_A_11` | `Relaxed/Hierarchy.lean` | Proved |
| Lemma A.12 | Polynomial-time recognition of compact connectivity | `lemma_A_12` | `Compact/Recognition.lean` | Proved |
| Lemma A.13 | Compact connectivity implies essentiality | `lemma_A_13` | `Relaxed/Hierarchy.lean` | Proved |
| Lemma A.14 | Compact connectivity implies Flow-Essential Assignment Condition | `lemma_A_14` | `Relaxed/Hierarchy.lean` | Proved |
| Corollary A.15 | Polynomial-time partition under compact connectivity | `corollary_A_15` | `Compact/Recognition.lean` | Proved |
| Lemma A.16 | All-edges-compact-critical `9`-terminal graph | `lemma_A_16` | `Relaxed/Counterexample.lean` | Proved |
| Definition B.1 | Reservoir and cascade | `reservoir`, `IsCascade` | `LocalConnectivity/Configuration.lean` | Defined |
| Definition B.2 | Configuration, rank, and bridges | `Config`, `HasRank`, `IsValidConfig`, `IsBridge` | `LocalConnectivity/Configuration.lean` | Defined |
| Lemma B.3 | Reservoir monotonicity | `lemma_B_3` | `LocalConnectivity/Configuration.lean` | Proved |
| Lemma B.4 | Cascade extension | `lemma_B_4` | `LocalConnectivity/CascadeExtension.lean` | Proved |
| Lemma B.5 | Bridge shift | `lemma_B_5` | `LocalConnectivity/BridgeShift.lean` | Proved |
| Algorithm 1 | `MinCostSplitAssignment` | `Algorithm.GLWState.minCostSplitAssignment` | `Algorithm/GLWeightedPartition.lean` | Defined |
| Algorithm 2 | `GLPartition` | `Algorithm.glPartition` | `Algorithm/GLPartition.lean` | Defined |
| Algorithm 3 | `ShiftAssignment` | `Algorithm.GLState.shiftAssignment` | `Algorithm/GLPartition.lean` | Defined |
| Algorithm 4 | `GLWeightedPartition` | `Algorithm.glWeightedPartition`, `Algorithm.glWeightedSolve` | `Algorithm/GLWeightedPartition.lean` | Defined |
| Algorithm 5 | `RoundAndRemove` | `Algorithm.GLWState.roundAndRemove` | `Algorithm/GLWeightedPartition.lean` | Defined |
| Algorithm 6 | `GLDAGPartition` | `glDAGPartition`, `glDAGProgram` | `DAG/Algorithm.lean`, `DAGProgram/Program.lean` | Defined |
| Algorithm 7 | `GLIncremental` | `theorem_8` | `Theorems.lean` | Proved |
| Algorithm 8 | `CascadeExtension` | `cascadeExtension` | `LocalConnectivity/CascadeExtension.lean` | Defined |
| Algorithm 9 | `BridgeShift` | `bridgeReplace`, `lemma_B_5` | `LocalConnectivity/BridgeShift.lean` | Proved |

## Formalization Notes

Every departure from the wording of `arXiv:2608.30945v1`, every modelling choice, and every slip found in the paper is listed below.

### Divergences and Modelling Choices

- **Summand `n` in Theorem 5 and Corollary 6.1:** The paper states a running time of `O(m log n)`. In `Theorem5Statement` and `Corollary61Statement`, the proved bound is `C * (1 + n + m * Nat.log 2 n)` instructions (`C = 254` for Theorem 5 and `C = 261` for Corollary 6.1). When at least one vertex is not a terminal, every non-terminal has out-degree at least `k ≥ 1`. That gives `m ≥ n / 2` and `n ≥ 2`, so the bound matches `O(m log n)`. When every vertex is a terminal (`V = T`), there are `m = 0` edges while the output list still has `n` entries. A deterministic word-RAM program therefore needs the `1 + n` term there.
- **Shifts and single `ε` in Propositions 3.2, 3.6, and 5.9:** In `Proposition32Statement`, `Proposition36Statement`, and `Proposition59Statement`, the bases and logarithm arguments `n`, `m`, `n + m`, `nk`, and `n w_max` are shifted by `+ 2`. In Proposition 5.9, the leading factors `n`, `k`, and `m` are also shifted by `+ 1`. These shifts avoid `log 0`, `log 1 = 0`, and zero bounds on degenerate inputs such as `V = T` or `m = 0`, where the output still has `n` words. Whenever `n ≥ 2`, `k ≥ 1`, `m ≥ 1`, and `w_max ≥ 1`, every shifted bound matches the paper's bound up to a constant factor. Each statement also uses one function `ε : ℕ → ℝ` tending to `0` across all `x^{1+o(1)}` terms, which is equivalent to separate `o(1)` functions by taking their pointwise maximum.
- **Structural claims of Propositions 3.2 and 3.6:** The word-RAM statements `Proposition32Statement` and `Proposition36Statement` (`Statement/RunningTime.lean`) formalize the "in particular" running-time bounds given `MinCostFlowStatement`. The structural claims are proved separately as unconditional reductions. Proposition 3.2 reduces to one maximum flow on a network with `O(n)` vertices and `O(n + m)` edges plus linear-time postprocessing (`Flow/EssentialSpec.lean`, `RAM/Bridge/Instances.lean`, `RAM/Bridge/Essential.lean`). Proposition 3.6 reduces to one minimum-cost flow on a bipartite network with `O(nk)` edges (`Assign/MinCostSplit.lean`, `RAM/Bridge/Instances.lean`, `RAM/Bridge/SplitCostCore.lean`, `RAM/Bridge/SplitCost.lean`). The unconditional polynomial-time bounds are proved in `PolyTime/Essential.lean` and `PolyAlg/GLWeightedPartition.lean`.
- **Algorithm 4 output in Proposition 5.9:** Algorithm 4 (`GLWeightedPartition`) leaves two choices open: a matching saturating a set of terminals, and a minimum-cost flow-essential split-assignment. A black-box minimum-cost flow solver from `[BCKLPPSS23]` may pick different ones from the fixed deterministic `Algorithm.glWeightedSolve`. The statement `Proposition59Statement` therefore requires the program to return an output of Algorithm 4 (`IsAlgorithm4Output`), defined as `Algorithm.glWeightedSolveWith` run with some oracles meeting `IsMatchingOracle` (`GLW/Oracles.lean`) and `IsSplitAssignmentOracle` (`Assign/MinCostSplit.lean`). Every other choice of Algorithm 4 stays fixed, as in Theorems 3 and 4.
- **Value of `w_max` when `V = T`:** The function `maxWeight` takes the supremum of `w` over `V \ T`. When `V = T`, it returns `0` in `ℕ`. The bound `c_t + w_max - 1` is also computed in `ℕ`. This differs from integer subtraction only when `V = T` and `c_t = 0`. In that case the paper leaves `w_max` undefined as a maximum over the empty set, every part has non-terminal weight `0`, and both readings hold.
- **Graphs without terminal outgoing edges:** Section 2 assumes that the graph has no self-loops or parallel edges and that terminals have no outgoing edges. A Mathlib `Digraph` has no parallel edges, and simple directed paths (`Digraph.IsDipath`) never use self-loops. Theorems 1–8, Corollary 6.1, and `Proposition59Statement` allow any directed graph. They define a path from `v` to a terminal (`IsTerminalPath`) as a path meeting `T` only at its last vertex, which matches removing outgoing edges from terminals. By contrast, `EssentialInput.IsValid` (Proposition 3.2) and `SplitCostInput.IsValid` (Proposition 3.6) explicitly require `terminals_sink`, so terminals have no outgoing edges as in Section 2.
- **Essential terminals in `ℕ`:** Definition 1.1 writes `κ_{G \ {t}}(v) = κ_G(v) - 1`. In Lean, `IsEssential` writes `κ_{G \ {t}}(v) + 1 = κ_G(v)`. This avoids truncated `ℕ` subtraction making every terminal essential when `κ_G(v) = 0`. The graph `removeVertex G t` keeps the vertex type and deletes all arcs incident to `t`, while `t` is removed from `T`.
- **Explicit capacity sums in Definitions A.3 and A.7:** Both `SatisfiesLocalConnectivityCondition` and `SatisfiesCompactConnectivityCondition` include `∑_{t ∈ T} c_t = |V| - |T|`. This matches the paper, which states those definitions only for capacities with that sum. In `ConjectureA5`, the contraction branch includes `1 ≤ c t` to guard the `ℕ` decrement `c t - 1`.
- **Named algorithms and deterministic choices:** Theorems 1–4 and 6 are stated about explicit functions (`Algorithm.glSolve`, `Algorithm.glWeightedSolve`, `Algorithm.glPartition`) rather than bare existence claims. Each recursive procedure is written as `step^[budget]` using the paper's step bound. Where the pseudocode says "choose", the function takes the first candidate in list order.
- **Turing-machine encodings (Theorems 1–4, Theorem 6, Lemma A.12, Corollary A.15):** Vertices are `0, …, n - 1`, and graphs are given by out-neighbour lists. Terminals and capacities are lists of `ℕ`. Inputs use `encInstance`, `encWeightedInstance`, and `encAssignedInstance`. Outputs use `encList encNat` for partitions (`describesPartition`, in Theorems 1–4 and Corollary A.15), `encOption (encList encNat)` for `Algorithm.glPartition` (Theorem 6), and `encBool` for `Algorithm.compactConnectivityTest` (Lemma A.12). Every integer is encoded in binary (`encNat`), so weights and capacities may be exponentially large.
- **Flow subroutines and reuse of `cslib-frontier`:** `cslib-frontier` provides executable `edmondsKarp` (`CslibFrontier/Algorithms/Lean/MaxFlow/EdmondsKarp.lean`) and `cycleCancelInt` (`CslibFrontier/Algorithms/Lean/MaxFlow/MinCostFlow.lean`) solvers. Here `Algorithm/MaxFlow.lean` (`Flow/EdmondsKarp.lean`) and `Algorithm/MinCostFlow.lean` (`Flow/MinCostBellmanFord.lean`, `Flow/MinCostPhase.lean`, `Flow/MinCostFlow.lean`) implement list-based Edmonds–Karp and primal-dual minimum-cost flow solvers instead: `edmondsKarp` uses `Vector` matrices rather than binary-encoded list matrices with an explicit `step^[N ^ 3 + 1]` loop shape for `ComputableInPolyTime.iterate`, and `cycleCancelInt` is only pseudo-polynomial in the capacities (whereas Theorems 3 and 4 allow exponentially large binary-encoded weights with small arc costs `C ≤ k`). Both correctness proofs reuse `cslib-frontier`'s underlying network-flow theory (`Network`, `Network.Flow`, `resDist`, `shortestAugmentingSeq_length_le_card_mul_posArcs`, `CostNetwork`, `CompSlackness`, and `isMinCost_of_compSlackness`).
- **Word-RAM encodings and capacity capping (Theorem 5, Corollary 6.1, Propositions 3.2, 3.6, and 5.9):**
  - Every word-RAM statement requires a word size `w ≥ k₀ (log N + 1)` bits (`Cslib.WordRAM.logWidth k₀ N ≤ w`) together with `Cslib.WordRAM.InputFits w input`, so the input length and every input word fit in `w` bits.
  - For Theorem 5 and Corollary 6.1, inputs are flat lists of natural numbers (`WeightedInstance.words`, `Instance.words`) with `k₀ = 4`, one word per entry.
  - For Proposition 3.2, every number is a vertex or a count, so `EssentialInput.words` uses one word per entry.
  - For Proposition 3.6, capacities, weights, and costs in `SplitCostInput.words` are written in base `2 ^ ℓ` (`encodeNum`), where `ℓ = ⌊log₂ z⌋ + 1` is the bit-length width `SplitCostInput.limbWidth`. In `SplitCostInput.IsCorrectAnswer`, the encoded split-assignment lists a row for every vertex `v < n`, leaving rows at terminals as unused padding (matching `WeightedInstance.weights` and `AssignedInstance.assignment`).
  - For Proposition 5.9, capacities and weights in `WeightedInstance.limbWords` are written in base `2 ^ ℓ` (`WeightedInstance.limbWidth`). There is no cost field. Both multi-word formats match the integer convention of `[BCKLPPSS23]`.
  - In Proposition 3.6, the flow network (`RAM/Bridge/Instances.lean`) uses arc capacity `min(c_t, W)` on `(t, s_out)`, where `W = ∑_{v ∈ V \ T} w_v ≤ n w_max`. This keeps the same feasible flows while bounding all capacity bit lengths by `O(log(n w_max))`.
  - In Proposition 5.9, capacities are lowered to `min(c_t, W + 1)` by comparing digit counts without reading the extra digits of `c_t` (`RAM/Weighted/CapSim.lean`, `RAM/Weighted/CapInit.lean`). A capacity above the live non-terminal weight stays above it throughout Algorithm 4, so every branch and every flow call gives the same result as on the original input while keeping all capacity bit lengths `O(log(n w_max))`.
- **Single added hypothesis (`MinCostFlowStatement`):** Theorem 1.1 of van den Brand, Chen, Kyng, Liu, Peng, Probst Gutenberg, Sachdeva, and Sidford (FOCS 2023, `arXiv:2309.16629v1`) is stated once in `Statement/AlmostLinearFlow.lean` on `Cslib.WordRAM`. Its problem definitions (`Statement/MinCostFlow.lean`), `wordSize`, and `timeBound` match the Lean statement of Theorem 1.1 in [`MinCostFlowAlmostLinear`](https://github.com/mahdi-jfri/MinCostFlowAlmostLinear/tree/f9954ce0cef2b2c1e5b2d76822c95998e93c4177) (`MinCostFlow/Statement/Problem.lean`, `MinCostFlow/Statement/Main.lean`). Its time bound includes the `K · n` term needed to read all `n` vertex demands and `+ 2` shifts in `(m + 2)^{1 + ε(m)} log(U + 2) log(C + 2)`. Moving from the procedural word RAM of `MinCostFlowAlmostLinear` to `Cslib.WordRAM` introduces three model differences. First, programs are flat instruction lists over `Basis.standard` and may read the word size (`StandardOp.width`), so the hypothesis assumes less than a width-free model. Second, input and output are length-prefixed (`State.init` stores the length at address `0` and `ExecutesList` returns a pointer to a length-prefixed output list) instead of sitting at `0 .. len - 1`. Third, determinism is stated as `P.IsRandFree` under deterministic `step` instead of quantifying over all random tapes. Only `Proposition32Statement`, `Proposition36Statement`, and `Proposition59Statement` (proved as `proposition_3_2`, `proposition_3_6`, and `proposition_5_9`) take `MinCostFlowStatement` as a hypothesis. None of Theorems 1–8, Corollary 6.1, or any polynomial-time or structural theorem takes it.

### Slips Found in the Paper

Five minor slips were found in `arXiv:2608.30945v1` during formalization. None affects the truth of any theorem.

1. **Appendix B, Algorithm 8 (`CascadeExtension`):** Line 10 defines the rank `r ≥ 0` using only the single fixed endpoint `u` passed to `CascadeExtension`. By contrast, Lemma B.4 defines `r` as the minimum over all outgoing edges of `v`. As written, Algorithm 8 can break strict rank monotonicity along a cascade. For a counterexample, suppose `v ∈ V_i \ {t_i}` has an edge `(v, u_1)` with `u_1 ∈ V_1` and an edge `(v, u_2)` with `u_2 ∈ R(w)` where `rank(w) = 2`, while `V_i` already holds a rank-`1` cascade vertex. Calling `CascadeExtension(C, v, u_2)` picks `r = 2`, keeps the rank-`1` vertex, and appends `v`, whose true rank is `1`. Lemma B.4's own statement and proof are valid. The definition `cascadeExtension` in `LocalConnectivity/CascadeExtension.lean` follows Lemma B.4.
2. **Section 3, Proposition 3.2 proof:** The proof verifies that the partition is a cut by claiming that the arcs `(v_in, v_out)` and `(x_out, y_in)` carry at most `κ` units of flow. This fails when a maximum flow contains cycles. For example, when `κ = 0`, a unit flow cycle through `(x_out, y_in)` puts `1 > κ` units on that arc. The conclusion still holds without that claim. The network cut `(V(H) \ Reach, Reach)` has capacity `κ < K`, so no arc of capacity `K` enters `Reach`. The file `Flow/EssentialCut.lean` uses this corrected argument.
3. **Section 3, Proposition 3.6 running time:** The printed bound replaces `log U` from [BCKLPPSS23] with `log(n w_max)`. In the bipartite network as written, the arc `(t, s_out)` has capacity `c_t`, which is not bounded by `n w_max`. Since no feasible flow sends more than `W = ∑_{v ∈ V \ T} w_v ≤ n w_max` units on that arc, capping its capacity at `min(c_t, W)` allows the same flows and matches the stated bound.
4. **Section 5, Proposition 5.9 running time:** The printed bound has no term for the bit length of the capacities `c_t`. An input capacity `c_t` can have far more bits than `n w_max`. Algorithm 4 subtracts weights from `c_t` (where borrows can pass through all digits of `c_t`) and passes `c_t` to the flow calls of Proposition 3.6. Lowering every capacity to `min(c_t, W + 1)` with `W = ∑_{v ∈ V \ T} w_v ≤ n w_max` keeps all capacity bit lengths bounded by `O(log(n w_max))` (`RAM/Weighted/CapSim.lean`, `RAM/Weighted/CapInit.lean`). Comparing digit counts suffices, so the extra digits of `c_t` are never read. A capacity above the live non-terminal weight stays above it throughout the run. Every test of Algorithm 4 and every flow call therefore gives the same result as on the original input, and running Algorithm 4 on the lowered instance returns Algorithm 4's output on the input itself.
5. **Appendix A, Conjecture A.5:** As written, the conjecture fails on the empty graph. With `T = ∅`, the capacity sum `∑_{t ∈ T} c_t = n - k` forces `n = 0`, so the local connectivity condition holds, but both branches need a terminal in `T`. The theorem `conjectureA5_fails_without_terminals` (`Relaxed/EmptyGraph.lean`) proves this. The paper writes the terminal set as `T = {t_1, …, t_k}`, and both branches act on a terminal, so `ConjectureA5` asks `T` to be nonempty.

### Non-Vacuity Witnesses

Every main hypothesis and predicate is witnessed on concrete, non-degenerate instances:

- **Theorems 1–4 and Theorem 6:** The theorems `theorem1_nonvacuous`, `theorem2_nonvacuous`, `theorem3_nonvacuous`, `theorem4_nonvacuous`, and `theorem6_nonvacuous` live in [`Witness/NonVacuity.lean`](Papers/arxiv_2608_30945/Witness/NonVacuity.lean). They give `k ≥ 2` instances separating `k`-`T`-connectivity from the Flow-Essential Assignment and Split-Assignment Conditions, with unequal weights and genuine weight splitting. Extra witnesses appear in `GL/Theorems.lean` and `GLW/Correct.lean`.
- **Theorem 5 and Corollary 6.1:** Non-vacuity is witnessed by `theorem5Hypotheses_nonvacuous` (`DAG/Correctness.lean`, a `4`-vertex, `2`-terminal DAG), `corollary61_multiTerminal_nonvacuous` (`Examples/StatementWitnesses.lean`, a `4`-vertex, `2`-terminal `2`-`T`-connected DAG), and `theorem5Hypotheses_nonempty` and `corollary61Hypotheses_nonempty` (`DAGProgram/Program.lean`).
- **Theorems 7 and 8:** Both hypotheses are witnessed by `theorem_7_nonvacuous` and `theorem_8_nonvacuous` in [`LocalConnectivity/Partition.lean`](Papers/arxiv_2608_30945/LocalConnectivity/Partition.lean).
- **Propositions 3.2, 3.6, and 5.9 and `[BCKLPPSS23]` minimum-cost flow:** The witnesses `essentialInput_nonvacuous`, `splitCostInput_nonvacuous`, `minCostFlow_feasible_nonvacuous`, and `minCostFlow_infeasible_nonvacuous` live in [`Examples/StatementWitnesses.lean`](Papers/arxiv_2608_30945/Examples/StatementWitnesses.lean). Internal algorithm witnesses also appear in `Flow/EssentialSpec.lean`, `Flow/MinCostFlow.lean`, `Assign/FindAssignment.lean`, and `Assign/MinCostSplit.lean`. For Proposition 5.9, `proposition59_nonvacuous` (`RAM/Step/Proposition.lean`) gives, for every width constant `k₀`, an instance with two terminals and unequal weights and a word size that meet every hypothesis of `IsProposition59Program.runs`.
- **Compact connectivity (Lemma A.12, Corollary A.15) and Section 5 lemmas:** Concrete witnesses appear in `Compact/Recognition.lean` (`section NonVacuity`) and `Weighted/Examples.lean` (`nonvacuity_lemma_5_2`, `nonvacuity_lemma_5_6_and_5_8`, `nonvacuity_matchingWithSecondary`).

## References

- [BCKLPPSS23] J. van den Brand, L. Chen, R. Kyng, Y. P. Liu, R. Peng, M. Probst Gutenberg, S. Sachdeva, A. Sidford, *A Deterministic Almost-Linear Time Algorithm for Minimum-Cost Flow*, FOCS 2023, DOI 10.1109/FOCS57990.2023.00037; arXiv:2309.16629v1.
- [CLRS2009] T. H. Cormen, C. E. Leiserson, R. L. Rivest, C. Stein, *Introduction to Algorithms*, 3rd ed., MIT Press, 2009.
- [EdmondsKarp1972] J. Edmonds, R. M. Karp, *Theoretical improvements in algorithmic efficiency for network flow problems*, J. ACM 19(2) (1972), 248–264.
- [AhujaMagnantiOrlin1993] R. K. Ahuja, T. L. Magnanti, J. B. Orlin, *Network Flows: Theory, Algorithms, and Applications*, Prentice Hall, 1993.
- M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.

## Verification

Run the full verification suite (lint, build with warnings as errors, module-system check, standard-axiom check, Mathlib linters, source-option check, and manifest validation):

```sh
python3 .lake/packages/PaperLib/scripts/fix_lean_lint.py --check Papers/arxiv_2608_30945
lake build --no-ansi -q
lake exe module-system Papers.arxiv_2608_30945
lake exe axioms --root Papers
lake exe runLinter --no-build Papers.arxiv_2608_30945
python3 .lake/packages/PaperLib/scripts/check_source_options.py Papers/arxiv_2608_30945
python3 .lake/packages/PaperLib/scripts/formalization_yaml.py validate formalization.yaml
```
