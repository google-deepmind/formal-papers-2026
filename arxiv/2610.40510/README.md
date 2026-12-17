# Formalization of `arXiv:2610.40510v2`

Lean 4 formalization of *"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold"* by Zejia Chen, Chunyang Wang, and Xinyuan Zhang (`arXiv:2610.40510v2`).

## Source & Attribution

- **Title:** Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold
- **Authors:** Zejia Chen, Chunyang Wang, and Xinyuan Zhang
- **Source:** <https://arxiv.org/abs/2610.40510> (`arXiv:2610.40510v2`, submitted 2026-10-29, updated 2026-11-03)
- **Source License:** `LicenseRef-arXiv-nonexclusive-distrib-1.0` (author-contributed under the Google CLA)
- **Formalization License:** Apache-2.0

## Main Results

| Source Result | Lean Declaration (`Papers.arxiv_2610_40510.*`) | Module | External Hypotheses |
| :--- | :--- | :--- | :--- |
| Theorem 1.2 (Hardcore zero-free region) | `thm_hardcore_zero_free` | `ZeroFreenessCounting` | None (unconditional) |
| Corollary 1.3 (Hardcore FPTAS) | `cor_hardcore_counting` | `ZeroFreenessCounting` | None (unconditional) |
| Theorem 1.4 (Potts & coloring zero-free regions) | `thm_potts_zero_free`, `thm_coloring_zero_free`, `thm_potts_and_coloring_zero_free` | `ZeroFreenessCounting` | None (unconditional) |
| Corollary 1.5 (Potts & coloring FPTAS) | `cor_potts_counting`, `cor_coloring_counting`, `cor_potts_and_coloring_counting` | `ZeroFreenessCounting` | None (unconditional) |
| Corollary 1.6 (Antiferromagnetic Ising zero-free) | `cor_ising_zero_free` | `ZeroFreenessCounting` | None (unconditional) |
| Corollary 1.7 (Antiferromagnetic Ising FPTAS) | `cor_ising_counting` | `ZeroFreenessCounting` | None (unconditional) |
| Theorem 1.8 (Charting the RS phase) | `thm_charting_replica_symmetric_phase` | `PhaseTransitions` | Only Eq. (2) uses `GerencserHarangi2025Hyp`. |
| Theorem 3.2 (Reinforced small subgraph conditioning) | `reinforced_small_subgraph_conditioning` | `ReinforcedSSC` | None (unconditional) |
| Theorem 3.6 (Janson small subgraph conditioning) | `janson_small_subgraph_conditioning` | `JansonSSC` | None (unconditional) |
| Theorem 4.1 (Hardcore three RS characterizations) | `thm_hardcore_three_characterizations`, `thm_hardcore_three_characterizations_with_asymptotic` | `PhaseTransitions` | None for Theorem 4.1. Eq. (2) uses `GerencserHarangi2025Hyp`. |
| Theorem 4.2 (Potts three RS characterizations) | `thm_potts_three_characterizations`, `thm_ising_three_characterizations` | `PhaseTransitions` | None (unconditional) |
| Theorem 4.3 (Coloring three RS characterizations) | `thm_coloring_three_characterizations`, `thm_coloring_three_characterizations_with_asymptotic` | `PhaseTransitions` | None, including Eq. (3). |
| Remark 4.4 (Sharpness of zero-free regions) | `rem_hardcore_zero_free_sharpness`, `rem_potts_zero_free_sharpness`, `rem_ising_zero_free_sharpness` | `PhaseTransitions` | None (unconditional) |
| Theorem 5.1 (Variational zero-freeness) | `thm_variational_zero_free`, `thm_variational_zero_free_{hardcore,potts,coloring}` | `ZeroFreenessCounting` | None (unconditional) |

## Scope

All 82 labeled statements of `arXiv:2610.40510v2` (across Sections 1–5 and Appendices A–E) are formalized in the modules under `Papers.arxiv_2610_40510` with zero `sorry` and standard Lean axioms only:

- **100% Unconditional Core Results:** All headline zero-freeness and deterministic polynomial-time approximate counting results for hardcore, antiferromagnetic Potts, and proper `q`-colorings (**Theorems 1.2, 1.4, 5.1** and **Corollaries 1.3, 1.5–1.7**), the complete Reinforced Small Subgraph Conditioning and Janson SSC framework (**Theorems 3.2, 3.6**, Lemmas 3.3–3.5), the variational-to-geometric RS converse (**Lemmas 4.16, 4.26**), typical-graph truncation (**Lemma 4.21**), all variational conditions and unconditional threshold bounds (`0 < alphaRSB d < 1/2`, `0 ≤ betaRSB d q < 1`, `3 ≤ dRSB q < ∞`, sharp 2nd-order upper bounds, **Lemmas 4.17, 4.27**), replica-symmetry measure equivalences (**Lemmas A.1, 4.18**), hardcore two-root cavity coupling & Hoeffding slope analysis (**Lemmas 4.6–4.7, Facts 4.8–4.10, Fact A.2, Proposition 4.15**), entropy coercivity and hard-coloring edge-type concentration (**Lemmas B.1–B.2**), and **all of Appendices C, D, and E** (**Lemma C.1**, **Lemma C.2**, **Theorem C.3**, **Lemma C.4**, **Lemmas D.1–D.3**, **Proposition 5.3**, **Lemmas 5.5–5.9**, **Lemmas E.1–E.4**, **Lemma 4.20**).
- **Replica-symmetry implications.** Theorems 4.1–4.3 and all three sharpness statements in Remark 4.4 are unconditional. The coloring asymptotic in Eq. (3) is also unconditional. The remaining input to Theorem 1.8 concerns only the hardcore lower bound in Eq. (2).

## Conditional Hypotheses

The only remaining literature input is a `: Prop` definition passed explicitly to the theorems that use it. The zero-freeness and counting results are independent of this input.

| Hypothesis (module) | Source statement | Cited result and status | Theorems assuming it |
| :--- | :--- | :--- | :--- |
| `GerencserHarangi2025Hyp` (`ThresholdAsymptotics`) | Lemma 4.28, the boosted second-moment bound for independent sets | B. Gerencsér and V. Harangi, *Boosted second moment method in random regular graphs*, arXiv:2510.12600v3 (2026), Theorems 1.3 and 11.1. [Preprint](https://www.renyi.hu/~harangi/). | `alphaRSB_lower_asymptotic`, `alphaRSB_asymptotic`, `thm_hardcore_three_characterizations_with_asymptotic`, `thm_charting_replica_symmetric_phase` |

## Section-to-Module Map

All modules live under `Papers/arxiv_2610_40510/`.

- **Sections 1–2 (Models, Configuration Model, Bethe Canonical Form, RS Definitions & Thresholds):**
  - `SpinModels.lean`: Definitions 1.1, 2.1–2.2, 2.4–2.7, Lemma 2.3, Propositions 2.8–2.11, hardcore/Potts/Ising kernels and partition functions, `IsReplicaSymmetric`, `IsThermoRS`, `IsVariationalRS`, `UniqueVariationalMaximizer`, `StrictKS`, `alphaRSB`, `betaRSB`, `dRSB`.
- **Section 3 (Reinforced Small Subgraph Conditioning):**
  - `HolomorphicRSSC.lean`: `HoloSpace`, compact seminorms, Lemmas 3.3, 3.4, 3.5.
  - `JansonSSC.lean`: Theorem 3.6 (`janson_small_subgraph_conditioning`) and conditional lower-tail corollary (`janson_ssc_lower_tail_given_simple`).
  - `ReinforcedSSC.lean`: Theorem 3.2 (`reinforced_small_subgraph_conditioning`, `reinforced_small_subgraph_conditioning_zero_free`).
  - `ShortCycleFactors.lean`: Definition 3.1 short-cycle counts, `(B1)` via `BollobasWormaldShortCycles`, trace factors `δ_ℓ(z)`, `(B3)` summability, and `1 + δ_ℓ(z) ≠ 0` for `ℓ ≥ 3`.
- **Section 4.1 & Appendices A.1–A.3 (Geometric RS ⇒ Thermodynamic RS):**
  - `RSMeasureProperties.lean`: Lemma A.1 (`rs_measure_properties`), Lemma 4.18 (`rs_overlap_characterization`), and Gibbs/`rrgMeasure` bridges.
  - `HardcoreFiniteGraph.lean`, `HardcoreCavitySurgery.lean`, `HardcoreCavityCoupling.lean`, `HardcoreCavitySwitch.lean`, `HardcoreCavityMarginals.lean`, `HardcoreCavityFactorization.lean`, `HardcoreCavityRoot.lean`, `HardcoreCavityFacts.lean`, `HardcoreCavityBP.lean`, `HardcoreCavityHoeffding.lean`, `HardcoreCavitySlope.lean`, `HardcoreCavity.lean`: Two-root cavity coupling, Fact A.2, Lemma 4.7, Facts 4.8–4.10, Hoeffding decomposition & Eq. (22) strict slope, Lemma 4.6, and Lemma 4.11 (`hardcore_pointwise_rs_free_energy`).
  - `PottsCavityCore.lean`, `PottsCavityTransfer.lean` and `PottsCavity.lean` formalize the Appendix A.3 cavity estimates, the concentration upgrade and Lemma 4.12 (`potts_pointwise_rs_free_energy`).
  - `PottsEntropyLimit.lean` proves the mean limit in Lemma 4.12 directly. `PottsCorrelations` and `PottsEdgeLimit` use switches to prove concentration of the color and edge profiles. `PottsProfileRigidity` and `PottsProfileLimit` show that their weighted entropy rate converges to the Bethe value. `PottsEntropyBound` sums the conditional permutation entropy inequality over all profiles. `PottsSmoothing`, `PottsDefect` and `PottsDefectMean` control conditioning on simplicity. `PottsFreeEnergyUpper` supplies the other inequality from interpolation.
- **Section 4.2, Appendix A.4 & Section 4.4 Gap (Thermodynamic RS ⇒ Variational RS):**
  - `InterpolationKernel.lean`, `InterpolationStep.lean`, `InterpolationPath.lean`, `InterpolationOrder.lean`, `InterpolationPairings.lean`, and `InterpolationMeasures.lean` prove the fractional-moment interpolation inequality for arbitrary field laws. The finite-graph estimate averages paths with a reserve of unmatched half-edges and controls the boundary terms before passing to the limit.
  - `ConditionedFreeEnergy.lean` transfers the configuration-model estimate to simple and loop-free pairings by switching concentration.
  - `InterpolationHardcore.lean` and `VariationalBridges.lean` prove Lemma 4.5 (`hardcore_fractional_moment_bound`), Proposition 4.15, Lemma 4.13(i), and the hard-core part of Corollary 4.14. Softening the hard-core constraint gives a pointwise upper bound. Only the two field integrals require a limit.
  - `InterpolationPotts.lean` and `PottsVariationalBridges.lean` prove Lemma 4.25 (`potts_fractional_moment_bound`) for all `q ≥ 2`, Lemma A.4 (`bipartite_potts_free_energy_criterion`), Lemma A.3, Lemma 4.13(ii), the Potts part of Corollary 4.14, Lemma 4.24 and Corollary 4.23.
- **Section 4.3–4.5 (Variational Conditions, Thresholds, Sharpness & Asymptotics):**
  - `VariationalCore.lean`, `HardcoreVariational.lean`, `PottsColoringVariational.lean`, `VariationalConditions.lean`: Unified real-degree KS stability, Lemma 4.17 (hardcore & Potts), Lemma 4.27 (colorings), unconditional bounds `0 < alphaRSB d < 1/2`, `0 ≤ betaRSB d q < 1`, `3 ≤ dRSB q < ∞`, `ising_betaRSB_ge_ks`, and Section 4.5 upper bounds.
  - `BetheVariation.lean`, `IsingEdge.lean`, `IsingUpdate.lean`, `IsingVariational.lean`: First variation, positive entropy series, and contraction of the posterior second moment for binary messages. These prove `ising_variational_above_ks` directly.
  - `ColoringPoisson.lean` proves Lemma 4.29 (`coloring_poisson_bethe`). The maximum of the Poisson-averaged Bethe functional is zero, attained at the uniform message.
  - `ThresholdAsymptotics.lean` uses Lemma 4.28 (`GerencserHarangi2025Hyp`) for Eq. (2) (`alphaRSB_asymptotic`). It proves Eq. (3) (`dRSB_asymptotic`) and the Ising threshold in Eq. (5) (`ising_betaRSB_eq`) unconditionally.
  - `SharpnessZeroFree.lean`: Borel–Carathéodory theorem, holomorphic log branch on a disk, and Remark 4.4 (`hardcore_zero_free_sharpness`, `potts_zero_free_sharpness`, `ising_zero_free_sharpness`).
- **Appendix B & Lemma 4.22 (Hard-Coloring Entropy under Geometric RS):**
  - `HardColoringSwitch.lean`, `HardColoringEdgeType.lean`, `HardColoringProfile.lean`, `HardColoringLift.lean`, `StabilizerAverage.lean`, `GlobalEntropyCoercivity.lean`, `HardColoringCoercivity.lean`, `HardColoringEntropy.lean`: Lemma B.2 (`hard_coloring_edge_type`), Step 1 profile entropy, Lemma B.1 (`global_entropy_coercivity`), Steps 2–3 permutation lift & Dirichlet energy cancellation, and Lemma 4.22 (`coloring_pointwise_rs_free_energy`).
- **Appendix C (Analytic & Combinatorial Tools):**
  - `ComplexLaplaceCore.lean`, `ComplexLaplace.lean`: Lemma C.1 (`complex_discrete_laplace`).
  - `PairingCombinatorics.lean`: Theorem C.3 (`iterated_cauchy_coeff_formula`), Lemma C.2 (`pairing_enumeration_and_edge_prob`), Lemma C.4 (`polynomial_representation_fixed_density`).
- **Section 5.1 & Appendix D (Profile Rate Function & Local Moments):**
  - `MomentBoundsRateCore.lean`, `MomentBoundsRate.lean`: Definition 5.2, Lemma D.1 (`lem_gradient`), Lemma D.2 (`lem_local_gap`).
  - `MomentBoundsFourier.lean`, `MomentBoundsAsymp.lean`: Lemma D.3 (`lem_local_moments`).
  - `ProfileMomentsCore.lean`, `ProfileMoments.lean`: Proposition 5.3 (`prop_profile_moments_part1`, `profileBetheRate_le_neg_eighth_of_nonpos_eigenvalues`) and complex outer-box exponential cutoff.
  - `LocalMoments.lean`: Definition 5.4 and Lemma 5.5(1)–(2) (`lem_first_moment_asymp`, `lem_local_profile_moments_{hardcore,potts}`).
  - `LocalCycleComb.lean`, `LocalCycleMoments.lean`: Lemma 5.5(3) (`weighted_short_cycle_factorial_moments`, log-determinant series `(B4)`, and truncation transfer `(B2)`).
- **Section 5.2 & Appendix E (Planted Pinning, Revealed Entropy & Graph Truncation):**
  - `PlantedPinningCore.lean`, `PlantedPinningCond.lean`, `PlantedPinningLip.lean`, `PlantedPinningConc.lean`: Lemma E.1 (Eqs. 45–47, edit-Lipschitz concentration on planted profiles).
  - `PlantedPinningPartial.lean`, `PlantedPinningProfilesLower.lean`, `PlantedPinningProfiles.lean`, `PlantedPinningEntropy.lean`, `PlantedPinning.lean`: Definition 4.19 and Lemmas E.2, E.3, E.4.
  - `RevealedEntropyCore.lean`, `RevealedEntropyVar.lean`, `RevealedEntropyCompare.lean`, `RevealedEntropyOverlap.lean`, `RevealedEntropyCoupling.lean`, `RevealedEntropyEdgeInc.lean`, `RevealedEntropyVertexDecomp.lean`, `RevealedEntropyVertexProb.lean`, `RevealedEntropyVertexInc.lean`, `RevealedEntropySmoothed.lean`, `RevealedEntropyEmpirical.lean`, `RevealedEntropyCavity.lean`, `RevealedEntropy.lean`, `RevealedEntropyUniform.lean`: Lemma 4.20 (`lemma_4_20_revealed_entropy_bound`), Lemma 5.6 (`lemma_5_6_exponential_overlap`), and quantitative `x`-uniform overlap decay near `t = 0` (`potts_uniform_exponential_overlap`).
  - `VariationalRSConverse.lean`, `GraphTruncationCore.lean`, `GraphTruncationReal.lean`, `GraphTruncationAnalytic.lean`, `GraphTruncationPos.lean`, `GraphTruncationRSSC.lean`, `GraphTruncation.lean`: Unconditional Lemmas 4.16, 4.21, 4.26, and pointwise Theorem 5.1.
- **Sections 5.3–5.4 & Headline Assembly:**
  - `EndpointZeroFree.lean`, `BarvinokInterpolation.lean`, `PatelRegts.lean`: Lemmas 5.7, 5.8, and 5.9.
  - `BitData.lean`, `BitGraph.lean`, `BitEnumeration.lean`: Binary adjacency matrices, bounded enumeration of connected sets, and exact counts of independent sets and monochromatic edges.
  - `BitArithmetic.lean`, `BitPatelRegts.lean`: Integer convolution with intermediate bit-length bounds, formal logarithms, and executable Patel–Regts coefficients.
  - `BitCountingTime.lean`, `BitBarvinok.lean`: Turing-machine running time, the integer degree rule, and correctness of the rational interpolation algorithm.
  - `CountingFPTAS.lean`, `TruncationToZeroFree.lean`: Partition-function bridges, Heine–Borel sleeve gluing, deterministic polynomial-time FPTAS algorithms (`hardcoreCountAlg`, `pottsCountAlg`), and RSSC/Janson-SSC assembly.
  - `ZeroFreenessCounting.lean`: Theorems 1.2, 1.4, 5.1 and Corollaries 1.3, 1.5, 1.6, 1.7.
  - `PhaseTransitionsCore.lean`, `PhaseTransitions.lean`: Theorems 4.1, 4.2, 4.3, 1.8 and Remark 4.4.
  - `Main.lean`: Public re-exports and concrete non-degeneracy witnesses (`witness_hardcore_headline_d3`, `witness_potts_headline_d3_q3`, `witness_ising_headline_d3`, `witness_coloring_headline`).

## Formalization Notes

- **Unconditional Threshold Positivity/Finiteness:** Rather than invoking Weitz's strong spatial mixing or Dobrushin uniqueness to prove `0 < alphaRSB d` and `betaRSB d q < 1`, `VariationalConditions.lean` proves both bounds directly and unconditionally from elementary quadratic entropy inequalities: `v log v - (v - 1) ≤ (v - 1)^2` for `v ≥ 0` (`xlogx_sub_le_sq`) and `e log e - (e - 1) ≥ (1/4)(e - 1)^2` for `e ∈ [0, 2]` (`xlogx_sub_ge_quarter_sq`). The second bound fails for large `e`, for example at `e = 6`.
- **Geometric Replica Symmetry:** `gibbsProb` (`SpinModels.lean`) falls back to the uniform distribution on graphs with `Re 𝒵_G(t) = 0`, for example uncolorable graphs at `t = 0`. To keep that fallback from making replica symmetry hold vacuously, `IsReplicaSymmetric bk d t` conjoins `PartitionFnPosWHP bk d t` (`Re 𝒵_G(t) > 0` with probability `→ 1`) with `avgPairTV bk d n t → 0`, following Definition 1.1's colorability-w.h.p. requirement for proper colorings. For hardcore and Potts/Ising with `β > 0`, positivity holds on every graph (`SafeBetheKernel.normPartitionFn_re_pos`, `VariationalRSConverse.lean`). For colorings it comes from the truncated small-subgraph-conditioning argument in `coloring_rs_and_colorable_of_truncated_ssc` (`TruncationToZeroFree.lean`).
- **Lemma 4.29 (Poisson coloring bound).** The proof uses the explicit correction `-1000 / log q`. `ColorTilt` gives two coordinatewise edge bounds for every law with uniform barycenter. `ColorProductMoments` and `ColorAffinityBounds` control the likelihoods under the Poisson degree law. `ColorStrong` and `ColorWeak` separate nearly deterministic colors from the remaining block. `ColorEntropy.vertex_bound` in `ColorVertex` combines their entropy bounds using the sharp binary mixing inequality in `ColorEntropySplit`. `ColorBethe` identifies the resulting bound with Definition 2.7. `ColorPoissonOrder` extends the bound to smaller means by convexity in the degree and a comparison of Poisson weights.
- **Lemma B.1 (Global Entropy Coercivity):** `global_entropy_coercivity` proves Lemma B.1 by a route different from the source. The source uses the sharp hypercontractive inequalities of Keevash–Lifshitz (arXiv:2307.15030) and Keller–Lifshitz–Marcus (J. Eur. Math. Soc. 2026) together with the representation theory of the symmetric group. Here the truncated density is tested against averages over random point stabilizers. The restriction norms bound such an average pointwise, and a Cauchy–Schwarz recursion (`exists_stabAvg_norm_sq_ge`) shows that it retains the low-energy mass. The statement is the one in the source, without the unused assumption `K ≥ 0`, and the proof uses no cited theorem.
- **FPTAS Complexity Model:** Corollaries 1.3, 1.5, and 1.7 use `FPTASTime`, the `ComputableInPolyTime` predicate of CslibFrontier for multi-tape Turing machines. The algorithms `hardcoreCountAlg` and `pottsCountAlg` are executable Lean definitions. Their inputs are a row-major binary adjacency matrix, a binary rational model parameter, and a binary rational accuracy `ε` with unary precision `⌈1/ε⌉`. The output is a binary rational. The exact length formula `BitCounting.instance_length` gives polynomial time in the graph size, the bit lengths of both rationals, and `1/ε`. The precision can itself be computed in binary in polynomial time (`pt_precision_binary`). The running-time proofs apply to all input bit matrices. The relative error guarantee holds with high probability over the random regular graph.
- **Fixed data for interpolation:** For each fixed parameter interval, `exists_plan` proves the existence of one finite list of integer numerators, a common denominator, and an integer multiplier for the Taylor degree. The same data work throughout the interval and for all graph orders and accuracies. The program computes the degree from binary lengths. Only the existence proof uses the real zero-free width. The separate arithmetic operation counts in Lemmas 5.8 and 5.9 use `Costed`. The Turing-machine proofs `hardcore_time` and `potts_time` establish the bit bounds independently of those counts.
