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
| Corollary 1.6 (Antiferromagnetic Ising zero-free) | `cor_ising_zero_free` | `ZeroFreenessCounting` | `CojaOghlanNoeverPerkins2022IsingHyp` |
| Corollary 1.7 (Antiferromagnetic Ising FPTAS) | `cor_ising_counting` | `ZeroFreenessCounting` | `CojaOghlanNoeverPerkins2022IsingHyp` |
| Theorem 1.8 (Charting the RS phase) | `thm_charting_replica_symmetric_phase` | `PhaseTransitions` | 7 named `: Prop` literature hypotheses (see below) |
| Theorem 3.2 (Reinforced small subgraph conditioning) | `reinforced_small_subgraph_conditioning` | `ReinforcedSSC` | None (unconditional) |
| Theorem 3.6 (Janson small subgraph conditioning) | `janson_small_subgraph_conditioning` | `JansonSSC` | None (unconditional) |
| Theorem 4.1 (Hardcore three RS characterizations) | `thm_hardcore_three_characterizations`, `thm_hardcore_three_characterizations_with_asymptotic` | `PhaseTransitions` | `LelargeOulamara2018Hyp` (+ `GerencserHarangi2025Hyp` for Eq. 2) |
| Theorem 4.2 (Potts three RS characterizations) | `thm_potts_three_characterizations`, `thm_ising_three_characterizations` | `PhaseTransitions` | `CojaOghlanPerkins2019Hyp`, `CojaOghlanBipartitePottsHyp` (+ `CojaOghlanNoeverPerkins2022IsingHyp` for Ising) |
| Theorem 4.3 (Coloring three RS characterizations) | `thm_coloring_three_characterizations`, `thm_coloring_three_characterizations_with_asymptotic` | `PhaseTransitions` | `AyreCojaOghlanGreenhill2022Hyp`, `GlobalEntropyCoercivityHyp` (+ `CojaOghlanKrzakalaPerkinsZdeborova2018Hyp` for Eq. 3) |
| Remark 4.4 (Sharpness of zero-free regions) | `rem_hardcore_zero_free_sharpness`, `rem_potts_zero_free_sharpness`, `rem_ising_zero_free_sharpness` | `PhaseTransitions` | `LelargeOulamara2018Hyp` / `CojaOghlanBipartitePottsHyp` (+ Ising hyp) |
| Theorem 5.1 (Variational zero-freeness) | `thm_variational_zero_free`, `thm_variational_zero_free_{hardcore,potts,coloring}` | `ZeroFreenessCounting` | None (unconditional) |

## Scope

All 82 labeled statements of `arXiv:2610.40510v2` (across Sections 1–5 and Appendices A–E) are formalized across 86 leaf modules under `Papers.arxiv_2610_40510` with zero `sorry` and standard Lean axioms only:

- **100% Unconditional Core Results:** All headline zero-freeness and deterministic polynomial-time approximate counting results for hardcore, antiferromagnetic Potts, and proper `q`-colorings (**Theorems 1.2, 1.4, 5.1** and **Corollaries 1.3, 1.5**), the complete Reinforced Small Subgraph Conditioning and Janson SSC framework (**Theorems 3.2, 3.6**, Lemmas 3.3–3.5), the variational-to-geometric RS converse (**Lemmas 4.16, 4.26**), typical-graph truncation (**Lemma 4.21**), all variational conditions and unconditional threshold bounds (`0 < alphaRSB d < 1/2`, `0 ≤ betaRSB d q < 1`, `3 ≤ dRSB q < ∞`, sharp 2nd-order upper bounds, **Lemmas 4.17, 4.27**), replica-symmetry measure equivalences (**Lemmas A.1, 4.18**), hardcore two-root cavity coupling & Hoeffding slope analysis (**Lemmas 4.6–4.7, Facts 4.8–4.10, Fact A.2, Proposition 4.15**), hard-coloring edge-type concentration (**Lemma B.2**), and **all of Appendices C, D, and E** (**Lemma C.1**, **Lemma C.2**, **Theorem C.3**, **Lemma C.4**, **Lemmas D.1–D.3**, **Proposition 5.3**, **Lemmas 5.5–5.9**, **Lemmas E.1–E.4**, **Lemma 4.20**).
- **Parameterized Literature Inputs:** Eight deep external cited literature theorems used only in the converse arrows of Theorems 4.1–4.3 (`Geom RS ⇒ Therm RS`, `Therm RS ⇒ Var RS`), the asymptotic lower bounds of Eqs. (2)–(3), and the `q = 2` Ising threshold identification of Eq. (5) are passed as explicit named `: Prop` hypotheses rather than axioms (detailed under *Formalization Notes* below).

## Section-to-Module Map

All modules live under `Papers/arxiv_2610_40510/`.

- **Sections 1–2 (Models, Configuration Model, Bethe Canonical Form, RS Definitions & Thresholds):**
  - `SpinModels.lean`: Definitions 1.1, 2.1–2.2, 2.4–2.7, Lemma 2.3, hardcore/Potts/Ising kernels and partition functions, `IsReplicaSymmetric`, `IsThermoRS`, `IsVariationalRS`, `UniqueVariationalMaximizer`, `StrictKS`, `alphaRSB`, `betaRSB`, `dRSB`.
- **Section 3 (Reinforced Small Subgraph Conditioning):**
  - `HolomorphicRSSC.lean`: `HoloSpace`, compact seminorms, Propositions 2.8–2.11, Lemmas 3.3, 3.4, 3.5.
  - `JansonSSC.lean`: Theorem 3.6 (`janson_small_subgraph_conditioning`) and conditional lower-tail corollary (`janson_ssc_lower_tail_given_simple`).
  - `ReinforcedSSC.lean`: Theorem 3.2 (`reinforced_small_subgraph_conditioning`, `reinforced_small_subgraph_conditioning_zero_free`).
  - `ShortCycleFactors.lean`: Definition 3.1 short-cycle counts, `(B1)` via `BollobasWormaldShortCycles`, trace factors `δ_ℓ(z)`, `(B3)` summability, and `1 + δ_ℓ(z) ≠ 0` for `ℓ ≥ 3`.
- **Section 4.1 & Appendices A.1–A.3 (Geometric RS ⇒ Thermodynamic RS):**
  - `RSMeasureProperties.lean`: Lemma A.1 (`rs_measure_properties`), Lemma 4.18 (`rs_overlap_characterization`), and Gibbs/`rrgMeasure` bridges.
  - `HardcoreFiniteGraph.lean`, `HardcoreCavitySurgery.lean`, `HardcoreCavityCoupling.lean`, `HardcoreCavitySwitch.lean`, `HardcoreCavityMarginals.lean`, `HardcoreCavityFactorization.lean`, `HardcoreCavityRoot.lean`, `HardcoreCavityFacts.lean`, `HardcoreCavityBP.lean`, `HardcoreCavityHoeffding.lean`, `HardcoreCavitySlope.lean`, `HardcoreCavity.lean`: Two-root cavity coupling, Fact A.2, Lemma 4.7, Facts 4.8–4.10, Hoeffding decomposition & Eq. (22) strict slope, Lemma 4.6, and Lemma 4.11 (`hardcore_pointwise_rs_free_energy`).
  - `PottsCavityCore.lean`, `PottsCavityTransfer.lean`, `PottsCavity.lean`: Appendix A.3 three-step proof of Lemma 4.12 (`potts_pointwise_rs_free_energy`) under `CojaOghlanPerkins2019Hyp`.
- **Section 4.2, Appendix A.4 & Section 4.4 Gap (Thermodynamic RS ⇒ Variational RS):**
  - `VariationalBridges.lean`: Proposition 4.15 (Eqs. 23–24), `LelargeOulamara2018Hyp` (Lemma 4.5), Lemma 4.13(i), Corollary 4.14 (hardcore), and CM/RRG Gaussian-tail concentration bridge.
  - `PottsVariationalBridges.lean`: `CojaOghlanBipartitePottsHyp` (Lemma A.4), Lemma A.3, Lemma 4.13(ii), Corollary 4.14 (Potts), `AyreCojaOghlanGreenhill2022Hyp` (Lemma 4.25), Lemma 4.24, Corollary 4.23 (coloring).
- **Section 4.3–4.5 (Variational Conditions, Thresholds, Sharpness & Asymptotics):**
  - `VariationalCore.lean`, `HardcoreVariational.lean`, `PottsColoringVariational.lean`, `VariationalConditions.lean`: Unified real-degree KS stability, Lemma 4.17 (hardcore & Potts), Lemma 4.27 (colorings), unconditional bounds `0 < alphaRSB d < 1/2`, `0 ≤ betaRSB d q < 1`, `3 ≤ dRSB q < ∞`, `ising_betaRSB_ge_ks`, and Section 4.5 upper bounds.
  - `ThresholdAsymptotics.lean`: Lemma 4.28 (`GerencserHarangi2025Hyp`) & Eq. (2) (`alphaRSB_asymptotic`), Lemma 4.29 (`CojaOghlanKrzakalaPerkinsZdeborova2018Hyp`) & Eq. (3) (`dRSB_asymptotic`), and Eq. (5) Ising threshold (`ising_betaRSB_eq` under `CojaOghlanNoeverPerkins2022IsingHyp`).
  - `SharpnessZeroFree.lean`: Borel–Carathéodory theorem, holomorphic log branch on a disk, and Remark 4.4 (`hardcore_zero_free_sharpness`, `potts_zero_free_sharpness`, `ising_zero_free_sharpness`).
- **Appendix B & Lemma 4.22 (Hard-Coloring Entropy under Geometric RS):**
  - `HardColoringSwitch.lean`, `HardColoringEdgeType.lean`, `HardColoringProfile.lean`, `HardColoringLift.lean`, `HardColoringCoercivity.lean`, `HardColoringEntropy.lean`: Unconditional Lemma B.2 (`hard_coloring_edge_type`), Step 1 profile entropy, `GlobalEntropyCoercivityHyp` (Lemma B.1), Steps 2–3 permutation lift & Dirichlet energy cancellation, and Lemma 4.22 (`coloring_pointwise_rs_free_energy`).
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
  - `CountingFPTAS.lean`, `TruncationToZeroFree.lean`: Partition-function bridges, Heine–Borel sleeve gluing, deterministic polynomial-time FPTAS algorithms (`hardcoreCountAlg`, `pottsCountAlg`), and RSSC/Janson-SSC assembly.
  - `ZeroFreenessCounting.lean`: Theorems 1.2, 1.4, 5.1 and Corollaries 1.3, 1.5, 1.6, 1.7.
  - `PhaseTransitionsCore.lean`, `PhaseTransitions.lean`: Theorems 4.1, 4.2, 4.3, 1.8 and Remark 4.4.
  - `Main.lean`: Public re-exports and concrete non-degeneracy witnesses (`witness_hardcore_headline_d3`, `witness_potts_headline_d3_q3`, `witness_ising_headline_d3`, `witness_coloring_headline`).

## Formalization Notes

- **Explicit External Literature Hypotheses (`: Prop`):** Eight cited external theorems from the statistical physics / discrete analysis literature (not yet formalized in `PaperLib`) are factored out as explicit named `: Prop` hypotheses on the theorem signatures that invoke them:
  1. `LelargeOulamara2018Hyp` (`VariationalBridges.lean`) — Lemma 4.5 hardcore fractional-moment upper bound (Lelarge–Oulamara, 2018).
  2. `CojaOghlanPerkins2019Hyp` (`PottsCavityCore.lean`) — Potts Bethe-state decomposition and cavity free-energy formula used in Lemma 4.12 (Coja-Oghlan–Perkins, 2019).
  3. `CojaOghlanBipartitePottsHyp` (`PottsVariationalBridges.lean`) — Lemma A.4 bipartite factor-graph Potts free-energy criterion (Coja-Oghlan et al., 2020/2021).
  4. `AyreCojaOghlanGreenhill2022Hyp` (`PottsVariationalBridges.lean`) — Lemma 4.25 Potts fractional-moment upper bound (Ayre–Coja-Oghlan–Greenhill, 2022).
  5. `GlobalEntropyCoercivityHyp` (`HardColoringLift.lean`) — Lemma B.1 entropy coercivity for global permutation densities via `S_N` global hypercontractivity (Keevash–Lifshitz, 2023; Keller–Lifshitz–Marcus, 2026).
  6. `GerencserHarangi2025Hyp` (`ThresholdAsymptotics.lean`) — Lemma 4.28 boosted second-moment bound for independent sets in large-degree random regular graphs (Gerencsér–Harangi, `arXiv:2510.12600v3`, arXiv preprint).
  7. `CojaOghlanKrzakalaPerkinsZdeborova2018Hyp` (`ThresholdAsymptotics.lean`) — Lemma 4.29 Poisson-degree coloring Bethe functional bound (Coja-Oghlan–Krzakala–Perkins–Zdeborová, 2018).
  8. `CojaOghlanNoeverPerkins2022IsingHyp` (`ThresholdAsymptotics.lean`) — Antiferromagnetic Ising (`q = 2`) RSB threshold identification up to the Kesten–Stigum threshold (Eq. 5; Coja-Oghlan–Noever–Perkins, 2022).
- **Unconditional Threshold Positivity/Finiteness:** Rather than invoking Weitz's strong spatial mixing or Dobrushin uniqueness to prove `0 < alphaRSB d` and `betaRSB d q < 1`, `VariationalConditions.lean` proves both bounds directly and unconditionally from elementary quadratic entropy inequalities (`v log v - (v - 1) ≤ (v - 1)^2` vs. `e log e - (e - 1) ≥ (1/4)(e - 1)^2`).
- **FPTAS Complexity Model:** Polynomial-time bounds in Corollaries 1.3, 1.5, and 1.7 are formally tracked via the explicit step-counting monad `Costed` (`BarvinokInterpolation.lean`), proving uniform `≤ C * ((n + 1) / ε)^k` step bounds for `hardcoreCountAlg` and `pottsCountAlg`.
