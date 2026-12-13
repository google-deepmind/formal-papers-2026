# Formalization of `arXiv:2602.14668v2`

Lean 4 formalization of *Near-Optimal Best-of-Both-Worlds Fairness for Few Agents* by Moshe Babaioff and Gefen Frosh (`arXiv:2602.14668v2`).

## Source & Attribution

- **Title:** Near-Optimal Best-of-Both-Worlds Fairness for Few Agents
- **Authors:** Moshe Babaioff, Gefen Frosh
- **Source:** <https://arxiv.org/abs/2602.14668v2> (`arXiv:2602.14668v2`, submitted 2026-02-16, updated 2026-07-06)
- **Source License:** `LicenseRef-arXiv-nonexclusive-distrib-1.0` (<https://arxiv.org/licenses/nonexclusive-distrib/1.0/>)
- **Formalization License:** Apache-2.0 (see [LICENSE](LICENSE))

## Package Structure

All definitions and proofs live under `Papers/arxiv_2602_14668/` inside `namespace Papers.arxiv_2602_14668` and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `Papers/arxiv_2602_14668/Defs.lean`: Core definitions (PROP, MMS, EFX, `EFX_+`, EEFX, `EEFX_+`, MXS, `MXS_+`, IMMX, `(1 - ε)`-IMMX, `MMS-EFX` partitions, randomized allocations, ex-ante PROP/EF, RMMS, shared finite-weight valuation helper `finWeightVal`, and shared RMMS repartition lemma) building on `PaperLib.Optimization.GameTheory.FairDivision`.
- `Papers/arxiv_2602_14668/Realloc.lean`: Algorithm 3 (`Realloc` / `Chore-Realloc`) and monotonicity/EFX invariants for both goods (Appendix A) and chores (Appendix H).
- `Papers/arxiv_2602_14668/CoarseAtomic910.lean`: Self-contained first-principles proof of the Feige–Norkin `9/10`-MMS coarse-atomic bound for 3 agents (`max_mms2_union_ge_nine_tenths_mms3`).
- `Papers/arxiv_2602_14668/Chores.lean`: Explicit three-agent chores allocation (`choresThreeAgentAlloc`) and IMMX guarantees (Theorem H.1, Appendix H).
- `Papers/arxiv_2602_14668/Counterexamples.lean`: Five-item IMMX motivating example (Section 1.1.1) and MacKenzie–Shrestha EFX counterexample (`claim_mackenzie_shrestha_no_mms`, `claim_mackenzie_shrestha_has_immx`, plus unconditional witnesses on `msRankVal`, Appendix G).
- `Papers/arxiv_2602_14668/AkramiCounterexample.lean`: Concrete 3-agent, 8-good Akrami–Garg–Sharma–Taki (`arXiv:2604.18216v1`) monotone valuation tables (`akramiVals`) with unconditional kernel-verified proofs of no MMS (`claim_akrami_no_mms`) and existence of an IMMX allocation (`claim_akrami_has_immx`, Claim G.3).
- `Papers/arxiv_2602_14668/FPTAS.lean`: Self-contained explicit dynamic-programming FPTAS algorithms (`fptasMMS2`, `fptasMMS3`, `fptasChoresMMS3`) with proved polynomial DP table size bounds (`dpTable2_length_le`, `dpTable3_length_le`), Corollary H.2 (`corollary_chores_immx_fptas`), and integral exact MMS reduction (Appendix B.4).
- `Papers/arxiv_2602_14668/PTASAlg.lean`: Explicit `PTAS_ALG` enumeration (`ptasFamilyList`, `ptasBestPartition`) with size bound `≤ 2^k * (|M| + 1)` and Theorem C.2 (`theorem_min_ptas`).
- `Papers/arxiv_2602_14668/TwoAgents.lean`: Explicit `localSearch`, Algorithm 4 (`twoAgentBoBW`, `twoAgentBoBWLottery`, `twoAgentBoBWEfxPair`), FPTAS/PTAS wrappers (`twoAgentsFPTASLottery`, `twoAgentsPTASLottery`), Proposition 4.1, Theorem 1.2, Theorem C.1, and refined PTAS guarantee (`theorem_two_agents_ptas_refined`).
- `Papers/arxiv_2602_14668/TwoAgentCounterexamples.lean`: Two-agent lower-bound and failure counterexamples (Lemmas C.3–C.4 and Appendix E.1).
- `Papers/arxiv_2602_14668/ThreeAgentsCore.lean`: Lemma B.1 (`eefxCertOfProp`), Algorithm 2 (`mmsEfxImprovedRePartition`), deterministic non-divider repartition (`nondividerRepartition`), Lemmas 3.3–3.6, and deterministic per-divider Algorithm 1 (`alg1DividerRun`, `alg1DividerRun_spec`).
- `Papers/arxiv_2602_14668/ThreeAgentsExistence.lean`: Explicit 6-allocation assembly (`assembleSixLottery`), Theorem 1.1 (`theorem_three_agents_main`), oracle-driven Algorithm 1 (`alg1FromOracles`, Lemma 3.1 `lemma_poly_time_3`), verification (`fptasApproxMMS`, Theorem 3.1 `theorem_verification`), and FPTAS Algorithm 1 (`alg1FPTASLottery`, Theorem 3.2 `theorem_three_agents_fptas_approx`).
- `Papers/arxiv_2602_14668/RMMS.lean`: Remark B.1 tightness witness, Appendix E.2 counterexample, and Appendix F (`RMMS`).
- `Papers/arxiv_2602_14668/ThreeAgentsPolyStages.lean`: Explicit adoption construction (`adoptionConstruct`, Lemma D.2 & Observation D.1), Stage 3 cut-and-choose repair (`stage3FixPair`), and Stage 2–3 per-divider algorithm (`stage23DividerRun`, Lemma D.1).
- `Papers/arxiv_2602_14668/ThreeAgentsPoly.lean`: Explicit Stage 1 cross-evaluation (`polyStage1Partitions`), Stages 4–5 adoption rounds (`stage4AgentRun`, `stage5AgentRun`, `stagesFourFiveLottery`), end-to-end 5-stage algorithm `threeAgentsPolyBoBW`, and Theorem 5.1 (`theorem_three_agents_poly_bobw`).
- `Papers/arxiv_2602_14668/Main.lean`: Non-vacuity witnesses exercising the headline theorems on concrete non-degenerate instances.

## Source-to-Lean Correspondence

| Paper Reference | Description | Lean Declaration |
| :--- | :--- | :--- |
| Section 1.1.1 | 5-good IMMX example (neither EFX nor MMS) | `Papers.arxiv_2602_14668.motivating_five_item_immx_example` |
| Section 2 / Defs 2.1–2.4, Thm 2.1, Obs 2.1–2.3, Cor 2.1 | PROP, MMS, EFX/`EFX_+`, EEFX/`EEFX_+`, MXS/`MXS_+` & implications | `propShare`, `mmsVal`, `IsEFX`, `IsEEFXSatisfied`, `mxsVal`, `IsMXS`, `top_isEFXSatisfied`, `isEEFXPlus_imp_isMXSPlus`, `isEEFX_imp_isMXS`, `isEFX_imp_isEFXPlus`, `isEEFX_imp_isEEFXPlus` |
| Section 3.1 / Defs 3.1–3.2 | `MMS-EFX` partitions, `(1 - ε)`-IMMX, IMMX | `IsMMSEFXPartition`, `IsEpsIMMX`, `IsIMMX`, `IsAlphaIMMX` |
| Theorem 1.1 (`thm:three-agents-main`) | 3-agent exact ex-ante PROP, support 6, ex-post EFX+PROP / EFX+max(`9/10`-MMS, RMMS) / EEFX+MMS, IMMX | `Papers.arxiv_2602_14668.theorem_three_agents_main` |
| Theorem 1.2 (`cor:main`) | 2-agent poly-time ex-ante EF, ex-post EFX & `(1 - ε)`-MMS on `twoAgentsFPTASLottery` | `twoAgentsFPTASLottery`, `Papers.arxiv_2602_14668.theorem_two_agents_main` |
| Lemma 3.1 (`lem:poly-time-3`) | Explicit oracle-driven `alg1FromOracles` using `≤ 15` MMS oracle calls (`P3` + `alg1Stage2Queries`) | `alg1FromOracles`, `alg1Stage2Queries`, `alg1Stage2Queries_length_le`, `Papers.arxiv_2602_14668.lemma_poly_time_3` |
| Lemma 3.2 (`lem:main-lemma`) | Per-divider deterministic Algorithm 1 construction | `alg1DividerRun`, `alg1DividerRun_spec`, `Papers.arxiv_2602_14668.lemma_three_agent_main` |
| Lemma 3.3 (`lem:guarantee-value`) | Top-bundle value sum `≥ v(M) - MMS(v, 3)` | `Papers.arxiv_2602_14668.lemma_guarantee_value` |
| Lemma 3.4 (`lem:total-val-case-2`) | Subcase 2.B total value `≥ (1 - δ)(v(M) - MMS)` | `Papers.arxiv_2602_14668.lemma_total_val_case_2_approx` |
| Lemmas 3.5–3.6 & Obs B.1 | Subdivider EFX & `9/10`-MMS guarantee | `nondividerRepartition`, `nondividerRepartition_spec`, `max_mms2_union_ge_nine_tenths_mms3` |
| Theorem 3.1 (`lem:verification`) | Poly-time verifiability via explicit EEFX certificates & FPTAS estimates `fptasApproxMMS` | `fptasApproxMMS`, `Papers.arxiv_2602_14668.theorem_verification` |
| Theorem 3.2 & Remark 3.1 (`thm:bobw-poly-approx`) | Explicit 3-agent FPTAS `alg1FPTASLottery`: ex-ante `(1 - ε)`-PROP, ex-post `(9/10 - ε)`-MMS & `(1 - ε)`-IMMX | `alg1FPTASLottery`, `Papers.arxiv_2602_14668.theorem_three_agents_fptas_approx` |
| Proposition 4.1 (`the:main-2agents`) | Explicit 2-agent Algorithm 4 lottery `twoAgentBoBWLottery` seeded by arbitrary partitions | `twoAgentBoBWLottery`, `Papers.arxiv_2602_14668.proposition_main_two_agents` |
| Theorem 5.1 (`thm:bobw-poly`) | Explicit 5-stage FPTAS `threeAgentsPolyBoBW`: **exact** ex-ante PROP, ex-post `(9/10 - ε)`-MMS & `(1 - ε)`-IMMX | `threeAgentsPolyBoBW`, `Papers.arxiv_2602_14668.theorem_three_agents_poly_bobw` |
| Appendix A (Alg 3, Lemmas A.1–A.3, Cor A.1–A.2) | `Realloc` EFX and minimum-bundle monotonicity | `realloc`, `reallocStep_bundleMin_mono`, `realloc_isEFXSatisfied`, `realloc_bundleMin_ge`, `lemma_new_realloc`, `corollary_poly_mms_approx`, `corollary_poly_mms` |
| Appendix B.1 (`lem:bundle-at-least-prop-is-EEFX`) | Explicit EEFX certificate `eefxCertOfProp` for any bundle `v(X) ≥ PROP(v, 3)` | `eefxCertOfProp`, `eefxCertOfProp_spec`, `Papers.arxiv_2602_14668.lemma_bundle_ge_prop_is_eefx` |
| Appendix B.3 (`tightmms`, Remark B.1) | Tightness witness attaining exact `9/10`-MMS | `Papers.arxiv_2602_14668.remark_nine_tenths_tight` |
| Appendix B.4 (`sec:fptaspolynomial`) | Exact MMS via FPTAS for bounded integer valuations | `Papers.arxiv_2602_14668.exact_mms_of_integral_approx` |
| Appendix C (Thm C.1, Lemmas C.1–C.4, Thm C.2) | `LocalSearch`, Alg 4, refined `PTAS_ALG`, Bu et al. (`0.85`-MMS) & ECEG2 (`37/42`-MMS) lower bounds | `lemma_localSearch_spec`, `theorem_alg4_bobw`, `ptasBestPartition`, `theorem_min_ptas`, `theorem_two_agents_ptas_refined`, `lemma_bu_counterexample`, `lemma_eceg2_counterexample` |
| Appendix D (Lemmas D.1–D.3, Obs D.1) | Explicit Stage 2–3 (`stage23DividerRun`), adoption (`adoptionConstruct`), and Stages 4–5 (`stagesFourFiveLottery`) | `stage23DividerRun_spec`, `adoptionConstruct_spec`, `stagesFourFiveLottery_spec` |
| Appendix E.1–E.2 | Approximate cut-and-choose & identical-valuation failures | `theorem_cut_and_choose_approx_failure`, `theorem_three_agents_approx_identical_failure` |
| Appendix F (Def F.1, Lemma F.1, Sec F.2) | `RMMS` definition, `MXS ≤ RMMS ≤ MMS ≤ PROP`, Alg 1 RMMS guarantee & independence from `9/10`-MMS | `IsResidualSelfFeasible`, `rmmsVal`, `IsRMMS`, `mxsVal_le_rmmsVal`, `rmms_share_hierarchy`, `lemma_alg1_guarantees_rmms`, `theorem_rmms_gt_nine_tenths_mms`, `theorem_rmms_lt_nine_tenths_mms` |
| Appendix G (Claims G.1–G.3) | MacKenzie–Shrestha (no MMS, admits IMMX) & Akrami et al. 8-good tables (no MMS, admits IMMX) | `claim_mackenzie_shrestha_no_mms`, `claim_mackenzie_shrestha_has_immx`, `witness_mackenzie_shrestha_has_immx`, `claim_akrami_no_mms`, `claim_akrami_has_immx` |
| Appendix H (Defs H.1–H.4, Eq 2, Obs H.1–H.3, Lemmas H.1–H.2, Cors H.1–H.2, Thm H.1) | Three-agent IMMX & `(1 + ε)`-IMMX for chores via explicit `choresThreeAgentAlloc` and `fptasChoresMMS3` | `propShare_le_mmsChoresVal`, `lemma_chores_realloc`, `corollary_chores_mms_efx`, `obs_chores_dichotomy`, `obs_chores_B1`, `choresThreeAgentAlloc`, `theorem_chores_immx`, `corollary_chores_immx_fptas` |

## Formalization Notes

- **Self-contained FPTAS and 9/10-MMS proofs:** Rather than axiomatizing external results from Feige–Norkin (2022), Woeginger (1997), or Babaioff–Ezra–Feige (2022), both the `9/10`-MMS coarse-atomic bound (`CoarseAtomic910.lean`) and the rounded dynamic-programming FPTAS for 2-agent goods, 3-agent goods, and 3-agent chores (`FPTAS.lean`) are formalized completely from first principles as explicit algorithms with proved polynomial DP table bounds.
- **Stage 3 early-return companion partition (`TwoAgents.lean` / `ThreeAgentsPolyStages.lean`):** When Algorithm 4 triggers its early-return branch (`single cutter P`) during Stage 3 of Theorem 5.1, at most one additional `LocalSearch` call constructs a companion EFX partition for the non-cutting agent (`twoAgentBoBWEfxPair`, `twoAgentBoBW_efx_pair`), ensuring both Stage 3 certificates `C^i_r` and `C^i_l` are unconditionally adoption-safe for Stages 4–5.
- **Algorithmic complexity statements:** Polynomial-time algorithms (`Realloc`, `LocalSearch`, `twoAgentBoBW`, DP FPTAS tables, `PTAS_ALG`, and the 3-agent constructions `alg1FromOracles`, `alg1FPTASLottery`, `threeAgentsPolyBoBW`) are formalized as explicit finite recursive/fold constructions with proved structural size and termination bounds (`|M|` steps for `Realloc` and `LocalSearch`, `≤ 2|M| + 1` iterations for Algorithm 4, `≤ 15` MMS oracle calls for Algorithm 1, `≤ ⌈4|M|/δ⌉ + 2` and `≤ (⌈9|M|/δ⌉ + 2)²` DP table entries, and `≤ 2^k (|M| + 1)` PTAS candidates); asymptotic Turing-machine time bounds are not separately formalized.
