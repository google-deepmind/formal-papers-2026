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
| Theorem 1.8 (Charting the RS phase) | `thm_charting_replica_symmetric_phase` | `PhaseTransitions` | None (unconditional) |
| Theorem 3.2 (Reinforced small subgraph conditioning) | `reinforced_small_subgraph_conditioning` | `ReinforcedSSC` | None (unconditional) |
| Theorem 3.6 (Janson small subgraph conditioning) | `janson_small_subgraph_conditioning` | `JansonSSC` | None (unconditional) |
| Theorem 4.1 (Hardcore three RS characterizations) | `thm_hardcore_three_characterizations`, `thm_hardcore_three_characterizations_with_asymptotic` | `PhaseTransitions` | None (unconditional) |
| Theorem 4.2 (Potts three RS characterizations) | `thm_potts_three_characterizations`, `thm_ising_three_characterizations` | `PhaseTransitions` | None (unconditional) |
| Theorem 4.3 (Coloring three RS characterizations) | `thm_coloring_three_characterizations`, `thm_coloring_three_characterizations_with_asymptotic` | `PhaseTransitions` | None (unconditional) |
| Remark 4.4 (Sharpness of zero-free regions) | `rem_hardcore_zero_free_sharpness`, `rem_potts_zero_free_sharpness`, `rem_ising_zero_free_sharpness` | `PhaseTransitions` | None (unconditional) |
| Theorem 5.1 (Variational zero-freeness) | `thm_variational_zero_free`, `thm_variational_zero_free_{hardcore,potts,coloring}` | `ZeroFreenessCounting` | None (unconditional) |

## Scope

The modules under `Papers.arxiv_2610_40510` cover the 82 labeled statements in Sections 1–5 and Appendices A–E of `arXiv:2610.40510v2`. This includes both directions of the replica-symmetry characterizations, the threshold asymptotics in Eqs. (2) and (3), the Ising threshold in Eq. (5), the zero-free regions and the deterministic approximate counting algorithms.

## Conditional Hypotheses

None. Theorems 1.8 and 4.1–4.3, the threshold asymptotics and the counting corollaries require no unproved literature inputs. The proofs use only the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`. The module map below identifies the direct proofs of the results used from the literature.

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
  - `PottsBetheState.lean` proves the Bethe-state decomposition and cavity formula used in Appendix A.3 under geometric replica symmetry (`potts_bethe_state_formula`). A single state has uniform messages after edge deletion. `PottsEdgeResponse` and `PottsEdgeTV` prove that the mean total variation of individual edge marginals from this prediction tends to zero.
  - `PottsEntropyLimit.lean` proves the mean limit in Lemma 4.12 directly. `PottsCorrelations` and `PottsEdgeLimit` use switches to prove concentration of the color and edge profiles. `PottsProfileRigidity` and `PottsProfileLimit` show that their weighted entropy rate converges to the Bethe value. `PottsEntropyBound` sums the conditional permutation entropy inequality over all profiles. `PottsSmoothing`, `PottsDefect` and `PottsDefectMean` control conditioning on simplicity. `PottsFreeEnergyUpper` supplies the other inequality from interpolation.
- **Section 4.2, Appendix A.4 & Section 4.4 Gap (Thermodynamic RS ⇒ Variational RS):**
  - `InterpolationKernel.lean`, `InterpolationStep.lean`, `InterpolationPath.lean`, `InterpolationOrder.lean`, `InterpolationPairings.lean`, and `InterpolationMeasures.lean` prove the fractional-moment interpolation inequality for arbitrary field laws. The finite-graph estimate averages paths with a reserve of unmatched half-edges and controls the boundary terms before passing to the limit.
  - `ConditionedFreeEnergy.lean` transfers the configuration-model estimate to simple and loop-free pairings by switching concentration.
  - `InterpolationHardcore.lean` and `VariationalBridges.lean` prove Lemma 4.5 (`hardcore_fractional_moment_bound`), Proposition 4.15, Lemma 4.13(i), and the hard-core part of Corollary 4.14. Softening the hard-core constraint gives a pointwise upper bound. Only the two field integrals require a limit.
  - `InterpolationPotts.lean` and `PottsVariationalBridges.lean` prove Lemma 4.25 (`potts_fractional_moment_bound`) for all `q ≥ 2`, the strict alternative of Lemma A.4 (`bipartite_potts_free_energy_criterion`), Lemma A.3, Lemma 4.13(ii), the Potts part of Corollary 4.14, Lemma 4.24 and Corollary 4.23.
  - `BipartitePotts.lean` proves all of Lemma A.4 (`bipartite_potts_free_energy`), including attainment of the maximum, the equivalence at equality and the strict limsup gap. The zero-reveal case of Lemma 4.20 gives sublinear relative entropy without uniqueness of the maximizer. Switching concentration transfers the normalized mean to the loop-free pairing law.
- **Section 4.3–4.5 (Variational Conditions, Thresholds, Sharpness & Asymptotics):**
  - `VariationalCore.lean`, `HardcoreVariational.lean`, `PottsColoringVariational.lean`, `VariationalConditions.lean`: Unified real-degree KS stability, Lemma 4.17 (hardcore & Potts), Lemma 4.27 (colorings), unconditional bounds `0 < alphaRSB d < 1/2`, `0 ≤ betaRSB d q < 1`, `3 ≤ dRSB q < ∞`, `ising_betaRSB_ge_ks`, and Section 4.5 upper bounds.
  - `BetheVariation.lean`, `IsingEdge.lean`, `IsingUpdate.lean`, `IsingVariational.lean`: First variation, positive entropy series, and contraction of the posterior second moment for binary messages. These prove `ising_variational_above_ks` directly.
  - `IndepSecondMoment.lean` proves Lemma 4.28 (`independent_set_second_moment`) for the configuration model, including the floor in the set size.
  - `ColoringPoisson.lean` proves Lemma 4.29 (`coloring_poisson_bethe`). The maximum of the Poisson-averaged Bethe functional is zero, attained at the uniform message.
  - `ThresholdAsymptotics.lean` proves Eq. (2) (`alphaRSB_asymptotic`), Eq. (3) (`dRSB_asymptotic`) and the Ising threshold in Eq. (5) (`ising_betaRSB_eq`).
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
  - `EndpointZeroFree.lean` proves Lemma 5.7. `BarvinokInterpolation.lean` and `PatelRegts.lean` prove the analytic estimate and the cumulant formulas for Lemmas 5.8 and 5.9.
  - `BitData.lean`, `BitGraph.lean`, `BitEnumeration.lean`: Binary adjacency matrices, bounded enumeration of connected sets, and exact counts of independent sets and monochromatic edges.
  - `BitArithmetic.lean`, `BitPatelRegts.lean`: Integer convolution with intermediate bit-length bounds, formal logarithms, and executable Patel–Regts coefficients.
  - `BitBudget.lean` proves the cost of generating a unary work budget internally. `BitTaylorTime.lean` proves Lemma 5.9 (`patel_regts_taylor_coeffs`) with time and space bounded by `C (n² + 1)^k B^m`.
  - `RationalSleeve.lean` constructs a rational polynomial mapping the disk into the zero-free neighborhood. `BitPlan.lean` computes its normalized coefficients and a sufficient Taylor multiplier from an integer bound on the reciprocal width.
  - `BitCountingTime.lean`, `BitFixedInput.lean` and `BitBarvinok.lean` prove the integer degree rule, Turing-machine bounds and correctness of the rational counting algorithms.
  - `BitRounding.lean`, `BitRoundingTime.lean` and `BitInterpolation.lean` give Lemma 5.8 (`barvinok_taylor_bits`) for binary rational data, using scientific notation. `BitTaylorOrder.lean` proves the binary version with the truncation order computed internally (`barvinok_taylor_binary`).
  - `CountingFPTAS.lean`, `TruncationToZeroFree.lean`: Partition-function bridges, Heine–Borel sleeve gluing, deterministic polynomial-time FPTAS algorithms (`hardcoreCountAlg`, `pottsCountAlg`), and RSSC/Janson-SSC assembly.
  - `ZeroFreenessCounting.lean`: Theorems 1.2, 1.4, 5.1 and Corollaries 1.3, 1.5, 1.6, 1.7.
  - `PhaseTransitionsCore.lean`, `PhaseTransitions.lean`: Theorems 4.1, 4.2, 4.3, 1.8 and Remark 4.4.
  - `Main.lean`: Public re-exports and concrete non-degeneracy witnesses (`witness_hardcore_headline_d3`, `witness_potts_headline_d3_q3`, `witness_ising_headline_d3`, `witness_coloring_headline`).

## Formalization Notes

- **Unconditional Threshold Positivity/Finiteness:** Rather than invoking Weitz's strong spatial mixing or Dobrushin uniqueness to prove `0 < alphaRSB d` and `betaRSB d q < 1`, `VariationalConditions.lean` proves both bounds directly and unconditionally from elementary quadratic entropy inequalities: `v log v - (v - 1) ≤ (v - 1)^2` for `v ≥ 0` (`xlogx_sub_le_sq`) and `e log e - (e - 1) ≥ (1/4)(e - 1)^2` for `e ∈ [0, 2]` (`xlogx_sub_ge_quarter_sq`). The second bound fails for large `e`, for example at `e = 6`.
- **Geometric Replica Symmetry:** `gibbsProb` (`SpinModels.lean`) falls back to the uniform distribution on graphs with `Re 𝒵_G(t) = 0`, for example uncolorable graphs at `t = 0`. To keep that fallback from making replica symmetry hold vacuously, `IsReplicaSymmetric bk d t` conjoins `PartitionFnPosWHP bk d t` (`Re 𝒵_G(t) > 0` with probability `→ 1`) with `avgPairTV bk d n t → 0`, following Definition 1.1's colorability-w.h.p. requirement for proper colorings. For hardcore and Potts/Ising with `β > 0`, positivity holds on every graph (`SafeBetheKernel.normPartitionFn_re_pos`, `VariationalRSConverse.lean`). For colorings it comes from the truncated small-subgraph-conditioning argument in `coloring_rs_and_colorable_of_truncated_ssc` (`TruncationToZeroFree.lean`).
- **Lemma 4.28 (Independent-set moments).** The proof takes `dα = 2(log d − log log d − log 2 + 1 − 1000/log d)`. For every density `0 < x ≤ α` and overlap `0 ≤ y ≤ x`, `IndepMoment.info_dominates` bounds the mutual information below by `d(y − x²)² / (2(1 − x)⁴)`. An entropy comparison with a tilted edge law then bounds the rate for a pair of independent sets by twice the single-set rate (`IndepMoment.pair_rate`). The profile counts give a first-moment lower bound and a second-moment upper bound. Nonnegativity of variance supplies the reverse bounds needed for both limits along the admissible graph orders.
- **Lemma 4.29 (Poisson coloring bound).** The proof uses the explicit correction `-1000 / log q`. `ColorTilt` gives two coordinatewise edge bounds for every law with uniform barycenter. `ColorProductMoments` and `ColorAffinityBounds` control the likelihoods under the Poisson degree law. `ColorStrong` and `ColorWeak` separate nearly deterministic colors from the remaining block. `ColorEntropy.vertex_bound` in `ColorVertex` combines their entropy bounds using the sharp binary mixing inequality in `ColorEntropySplit`. `ColorBethe` identifies the resulting bound with Definition 2.7. `ColorPoissonOrder` extends the bound to smaller means by convexity in the degree and a comparison of Poisson weights.
- **Lemma B.1 (Global Entropy Coercivity):** `global_entropy_coercivity` proves Lemma B.1 by a route different from the source. The source uses the sharp hypercontractive inequalities of Keevash–Lifshitz (arXiv:2307.15030) and Keller–Lifshitz–Marcus (J. Eur. Math. Soc. 2026) together with the representation theory of the symmetric group. Here the truncated density is tested against averages over random point stabilizers. The restriction norms bound such an average pointwise, and a Cauchy–Schwarz recursion (`exists_stabAvg_norm_sq_ge`) shows that it retains the low-energy mass. The statement is the one in the source, without the unused assumption `K ≥ 0`, and the proof uses no cited theorem.
- **FPTAS complexity model.** Corollaries 1.3, 1.5 and 1.7 use `FPTASTime`. It requires a multi-tape Turing machine in CslibFrontier's `ComputableInTimeAndSpace` model. The algorithms `hardcoreCountAlg` and `pottsCountAlg` read a row-major binary adjacency matrix, a binary rational parameter and a binary rational accuracy `ε`. They return a binary rational. By `hardcore_time`, `potts_time` and `instance_length`, time and space are polynomial in the graph order, the bit lengths of both rationals and `⌈1/ε⌉`. The machine computes the reciprocal precision and pays for expanding it to unary internally. The bounds hold on every input bit matrix. With high probability over the random regular graph, the relative error guarantee holds simultaneously for every rational parameter in the interval and every rational accuracy in `(0,1)`.
- **Fixed parameters in the paper.** `FPTASTime.fixed` specializes the machine to a fixed rational parameter, leaving only the graph and the accuracy as inputs. For error `1/R` requested by a binary integer `R`, `FPTASTime.fixed_reciprocal` bounds time and space by a polynomial in `n+R`.
- **Fixed data for interpolation.** For a positive rational lower bound `η` on the sleeve width, `rationalPlan η` computes `k = ⌈1/η⌉` and calls `makePlan k`. It produces integer numerators, a common denominator and an integer multiplier for the Taylor degree. The proof of `plan_correct` uses the same data for all graph orders, targets and accuracies. The zero-free theorems give existence of a suitable width for each fixed interval. Its value is not computed from the degree and the gap to the threshold. The construction has large constants, with a change of variables of degree `2^(8k+3)`.
- **Exact evaluation for small graphs.** The input routines are `hardcoreCountAlg d k A α ε` and `pottsCountAlg d q k A β ε`. Here `k` is the fixed reciprocal-width bound and `A` is the adjacency bit string. When the graph order `n` is at most the Taylor order `m`, the algorithms evaluate the partition functions directly, before constructing the interpolation polynomial. Enumerating subsets or colorings costs at most `2^m` or `q^m` terms, respectively. The proofs `pt_direct_bound`, `pt_hcDirect` and `pt_pottsDirect` account for this work. Theorems `hardcoreCountAlg_exact` and `pottsCountAlg_exact` prove exactness without assuming zero-freeness in this case. At `β = 1` the Potts algorithm returns `q^n` immediately for any graph order.
- **Output size in Lemma 5.8.** With arbitrary polynomial degree `N`, an exact power in the exponential approximation can take exponentially many bits in the Taylor order `m`. For exact rational input data, `interpolate` returns a rational significand and a signed binary exponent in time polynomial in `m` and the input bit lengths. Rounding after each square loses at most `1/(8 · 2^m)` in relative value over the whole computation (`Dyadic.run_bounds`). For the FPTAS, `pt_pow_degree` bounds the value of `2^m` polynomially in the allowed budget, so the algorithms can use exact rational powering and return ordinary binary fractions.
