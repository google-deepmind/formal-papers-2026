# Cost-Benefit Analysis for PMU Placement in Power Grids (`arXiv:2601.19775v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the preprint *Cost-Benefit Analysis for PMU Placement in Power Grids*
(`arXiv:2601.19775v1`, 27 Jan 2026; compiled LaTeX source
`2025.12.08.BB.JK.SE.no.comments.tex`).

## Source & Attribution

- **Title**: *Cost-Benefit Analysis for PMU Placement in Power Grids*
- **Author(s)**: Beth Bjorkman, Sean English, Johnathan Koch
- **Copyright**: Copyright © 2026 Beth Bjorkman, Sean English, Johnathan Koch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.19775 (`arXiv:2601.19775v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `SimpleGraph.LargeMinFortMarginalObsConjecture` (`PaperLib.Combinatorics.PowerDomination.Forts`) — Section 4 open conjecture (`2025.12.08.BB.JK.SE.no.comments.tex:1447–1456`). Passed explicitly as a `Prop` hypothesis to `Papers.arxiv_2601_19775.largeMinFortMarginalObsConjecture_four_le_marginalObs` and `Papers.arxiv_2601_19775.section_4_conditional_isBetaBest`. **Resolved negatively**: `Papers.arxiv_2601_19775.not_largeMinFortMarginalObsConjecture` (`Section4Refutation.lean`) proves `¬ SimpleGraph.LargeMinFortMarginalObsConjecture` via the 24-vertex connected graph `g24Graph`, and `Papers.arxiv_2601_19775.not_section_4_beta_threshold_unconditional` refutes the unconditional Section 4 $\beta$-best threshold directly; see [Formalization Notes §6](#6-counterexample-to-the-section-4-conjecture-and-unconditional-beta-best-threshold-section-4).

## Scope & Notes

All formalized results live under `namespace Papers.arxiv_2601_19775` and are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on canonical shared
definitions in `Mathlib`, `TauCeti`, and paper-independent `PaperLib` modules
(`PaperLib.Combinatorics.GrundyDomination.StarForcing`,
`PaperLib.Combinatorics.Grid.CylindricalStarClosure`, and
`PaperLib.Combinatorics.PowerDomination.{Basic,MaxObservance,Forts}`).

Key notes on scope:
- **Repaired and witnessed minor source discrepancies**: Five minor discrepancies in the preprint
  (Lemma 2.3's cylindrical star-closure column bound, Lemma 2.4's missing `A.Nonempty` guard in
  the $s = 0$ empty-affix case, the Section 3.1 remark on strict monotonicity of $\mathrm{MObs}(G; k)$,
  the omitted $\mathrm{C}(G; 0, \beta)$ initial term in the Section 3.1 cost telescoping formula,
  and the $\gamma_P(G) = 1$ boundary case of Proposition 3.9 / Theorem 3.10 Case 3) are witnessed
  by explicit counterexample theorems under standard Lean axioms, and the structural statements are
  repaired cleanly so all downstream results (including Theorem 2.7 and Theorem 3.10) hold in full
  generality; see [Formalization Notes](#formalization-notes).
- **Section 4 conjecture (refuted)**: The Section 4 conjecture for $\underline{f}(G) \ge 4$ is
  defined in `PaperLib` as `SimpleGraph.LargeMinFortMarginalObsConjecture` and passed as an
  explicit `Prop` hypothesis (`hconj : SimpleGraph.LargeMinFortMarginalObsConjecture`) in
  `largeMinFortMarginalObsConjecture_four_le_marginalObs` and `section_4_conditional_isBetaBest`.
  In `G24Graph.lean` and `Section4Refutation.lean`, the 24-vertex connected graph `g24Graph`
  ($\delta = 4$, $\underline{f} = 6$, $\gamma_P = 3$, $\mathrm{maxObs} = (0, 15, 18, 24)$)
  refutes both `SimpleGraph.LargeMinFortMarginalObsConjecture` (`not_largeMinFortMarginalObsConjecture`)
  and the unconditional Section 4 $\beta$-best threshold (`not_section_4_beta_threshold_unconditional`),
  establishing that the conditional Section 4 implications have an unsatisfiable hypothesis
  (`section_4_conditional_hypothesis_vacuous`); see [Formalization Notes §6](#6-counterexample-to-the-section-4-conjecture-and-unconditional-beta-best-threshold-section-4).
- **Open Section 4 complexity question**: The tree complexity question at the end of Section 4
  (`Is it NP-complete to determine maxObs(T; k) for k < γ_P(T)?`) is an open question in the
  preprint rather than a claimed theorem and is not formalized.
- **Nordic32 Table 1 & Figure 2 (`k = 0..11`)**: For the 60-node, 72-edge Nordic32 system (Figure 1,
  Table 1, Figure 2), Lean verifies `nordic32Graph` (`Fin 60`), `γ_P(nordic32Graph) = 11`
  (via an 11-vertex witness and 11 forts with pairwise-disjoint fort closures), exact observed
  counts `(0, 10, 18, 26, 35, 41, 47, 50, 53, 56, 58, 60)` for all 12 tabulated sensor placements,
  exact `maxObs(nordic32Graph; k)` for every `0 ≤ k ≤ 11` (`k = 1..5` via core-dominance reduction
  plus verified branch-and-bound and dual-LP certificates over 1,118 verified forts; `k = 6..10`
  via an elementary 11-disjoint-fort-closure family), global $\beta$-best optimality across all 6
  intervals `[0, 1/10]`, `[1/10, 3/25]`, `[3/25, 1/6]`, `[1/6, 1/3]`, `[1/3, 1/2]`, `[1/2, ∞)`,
  the exact piecewise linear formula for `minC nordic32Graph β`, and the complete classification
  `IsUsefulSize nordic32Graph k ↔ k ∈ {0, 1, 4, 6, 9, 11}`.

## Module Structure

- [Papers/arxiv-2601.19775.lean](Papers/arxiv_2601_19775/) — Entrypoint importing all paper modules.
- [Basic.lean](Papers/arxiv_2601_19775/Basic.lean) — PMU cost function (`pmuCost`, `IsBetaBest`, `minC`, `pmuCostSize`,
  `IsUsefulSet`, `IsUsefulSize`), Observations 1.1–1.2, marginal observance/cost (`marginalObs`,
  `marginalCost`, `pmuCostSize_eq_zero_add_sum_Icc_marginalCost`), Propositions 3.1–3.3, slope
  criterion Lemma 2.6, and the Nordic32 grid setup (`nordic32Graph`, `γ_P = 11`, witness counts,
  and tabulated lower-envelope comparisons).
- [MinimumFort.lean](Papers/arxiv_2601_19775/MinimumFort.lean) — Marginal observance lower bounds for $\underline{f}(G) \ge 2$
  and $\ge 3$ (Lemmas 3.4–3.6), $2\gamma_P(G) \le |V(G)|$, sharpness families `disjointK2` and
  `case3Graph`, and minimal fort entrance cover (Theorem 3.11).
- [GridGadgets.lean](Papers/arxiv_2601_19775/GridGadgets.lean) — Grid gadget `⊞^a_{ℓ, 2m}`, affix operation `multiAffixGrid`
  (`G₀ ⊟_A ⊞`), Claim 2.5, and bounded-observance machinery (Lemmas 2.1–2.4, including
  `lemma_2_3_cols_counterexample`, `lemma_2_3_starClosure_cylinder_bound`, and
  `erratum_lemma_2_4_empty_affix`).
- [GammaThreshold.lean](Papers/arxiv_2601_19775/GammaThreshold.lean) — Propositions 3.8–3.9, repaired Theorem 3.10
  (`gammaThreshold`, `theorem_3_10_gamma_threshold`), sharpness cases 1–3, and Figure 4
  (`case3Graph 3`).
- [SquareGridBounds.lean](Papers/arxiv_2601_19775/SquareGridBounds.lean) — Conditional Section 4 corollary plus
  `grid_minFortNumber` and `grid_powerDomMaxObs_one` on $P_n \square P_n$ refuting
  $\mathrm{MObs}(G; i) \ge \underline{f}(G)$ (`7 ≤ n`).
- [G24Graph.lean](Papers/arxiv_2601_19775/G24Graph.lean) — Explicit 24-vertex connected graph
  `g24Graph` ($\delta = 4$, `Hub + AG(2, 3) + 2 parallel-class guards`) with kernel-verified
  observability invariants (`powerDomMaxObs` values `15, 18, 24`, `powerDomNumber = 3`, and
  `marginalObs g24Graph 2 = 3`).
- [Section4Refutation.lean](Papers/arxiv_2601_19775/Section4Refutation.lean) — Proof that
  `g24Graph.minFortNumber = 6`, formal disproof `not_largeMinFortMarginalObsConjecture` of
  `SimpleGraph.LargeMinFortMarginalObsConjecture`, vacuity corollary
  `section_4_conditional_hypothesis_vacuous`, and direct disproof
  `not_section_4_beta_threshold_unconditional` of the unconditional Section 4 $\beta$-best
  threshold.
- [ErrataWitnesses.lean](Papers/arxiv_2601_19775/ErrataWitnesses.lean) — Explicit counterexample witnesses for minor
  discrepancies in the preprint.
- [RealizabilityParams.lean](Papers/arxiv_2601_19775/RealizabilityParams.lean) — Isomorphism invariance of useful sizes,
  descending gadget parameters (`ceilDiv`, `realizabilityParam`, `halfParam`), inequalities
  (4)–(5), `baseStarClique`, `affixPrefix`, `realizabilityGraph`, and vertex bound (3).
- [Realizability.lean](Papers/arxiv_2601_19775/Realizability.lean) — Proof of `γ_P(realizabilityGraph s R) = s`,
  upper and lower `maxObs` bounds for `i ≤ s`, and Theorem 2.7 (`theorem_2_7_fin` and
  universe-polymorphic `theorem_2_7`).
- [Nordic32Masks.lean](Papers/arxiv_2601_19775/Nordic32Masks.lean), [Nordic32Cert.lean](Papers/arxiv_2601_19775/Nordic32Cert.lean),
  [Nordic32Forts.lean](Papers/arxiv_2601_19775/Nordic32Forts.lean) (`Nordic32Forts1`–`Nordic32Forts7`),
  [Nordic32Cert2.lean](Papers/arxiv_2601_19775/Nordic32Cert2.lean), [Nordic32Cert3.lean](Papers/arxiv_2601_19775/Nordic32Cert3.lean)
  (`Nordic32Cert3P1`), [Nordic32Cert4.lean](Papers/arxiv_2601_19775/Nordic32Cert4.lean) (`Nordic32Cert4P1`–`Nordic32Cert4P3`),
  [Nordic32Cert5.lean](Papers/arxiv_2601_19775/Nordic32Cert5.lean) (`Nordic32Cert5P1`–`Nordic32Cert5P15`), and
  [Nordic32Table.lean](Papers/arxiv_2601_19775/Nordic32Table.lean) — Full Table 1 and Figure 2 certification (`0 ≤ k ≤ 11`),
  global `IsBetaBest` intervals, piecewise `minC`, and exact `IsUsefulSize` classification.

## Source-to-Lean Declaration Map

| Source reference | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Observation 1.1 (`L234–236`) | `observation_1_1_empty`, `observation_1_1_minPDS` | `Basic.lean` |
| Observation 1.2 (`L245–247`) | `observation_1_2` | `Basic.lean` |
| Figure 1, Table 1, Figure 2 (`L278–466`) | `nordic32Graph`, `nordic32_powerDomNumber`, `nordic32TableSet_ncard_observed`, `nordic32_powerDomMaxObs_eq`, `nordic32_isBetaBest_{zero,one,four,six,nine,eleven}`, `nordic32_minC_eq_{zero,one,four,six,nine,eleven}`, `nordic32_isUsefulSize_iff` | `Basic.lean`, `Nordic32Cert{2..5}.lean`, `Nordic32Table.lean` |
| Constructions (`L539–564`, Figure 3 `L569–768`) | `gridGadget`, `gadgetBodyGraph`, `multiAffixGrid`, `affixGrid` | `GridGadgets.lean` |
| Lemma 2.1 (`L787–790`) | `lemma_2_1_zeroForcingClosure_bipartite` | `GridGadgets.lean` |
| Lemma 2.2 (`L815–821`) | `lemma_2_2_zeroForcingClosure_induce` | `GridGadgets.lean` |
| Lemma 2.3 (`L836–839`, repaired) | `lemma_2_3_cols_counterexample`, `lemma_2_3_starClosure_cols_bound`, `lemma_2_3_starClosure_cylinder_bound` | `GridGadgets.lean` |
| Lemma 2.4 & Claim 2.5 (`L843–871`, repaired) | `claim_2_5_multiAffixGrid`, `lemma_2_4_multiAffixGrid`, `lemma_2_4_bounded_observance_in_grid_gadget`, `erratum_lemma_2_4_empty_affix` | `GridGadgets.lean` |
| Lemma 2.6 (`L919–925`) | `lemma_2_6`, `lemma_2_6_iff_forall` | `Basic.lean` |
| Theorem 2.7 (`L473–477`, `L944–948`) | `theorem_2_7_fin`, `theorem_2_7` | `Realizability.lean` |
| Section 3.1 remark (`L1069`, erratum) | `erratum_marginalObs_not_strictMono` | `ErrataWitnesses.lean` |
| Section 3.1 cost telescoping (`L1076–1077`, repaired) | `pmuCostSize_eq_zero_add_sum_Icc_marginalCost`, `erratum_cost_telescoping_missing_zero_term` | `Basic.lean`, `ErrataWitnesses.lean` |
| Proposition 3.1 (`L1082–1086`) | `prop_3_1_{le,lt,ge,gt}` | `Basic.lean` |
| Proposition 3.2 (`L1095–1098`) | `prop_3_2` | `Basic.lean` |
| Proposition 3.3 (`L1109–1112`) | `prop_3_3` | `Basic.lean` |
| Lemma 3.4 (`L1137–1140`) | `two_le_powerDomMaxObs_sub_pred`, `lemma_3_4_two_le_marginalObs` | `MinimumFort.lean`, `GammaThreshold.lean` |
| Lemma 3.5 (`L1157–1160`) | `lemma_3_5_minFortNumber_ge_three_iff` | `MinimumFort.lean` |
| Lemma 3.6 (`L1169–1171`) | `three_le_powerDomMaxObs_sub_pred`, `lemma_3_6_three_le_marginalObs` | `MinimumFort.lean`, `GammaThreshold.lean` |
| Observation 3.7 (`L1206–1210`) | `observation_3_7_minFortNumber_le_marginalObs` | `GammaThreshold.lean` |
| Proposition 3.8 (`L1220–1223`) | `prop_3_8_isBetaBest_of_minFortNumber_eq_two` | `GammaThreshold.lean` |
| Proposition 3.9 (`L1240–1245`, repaired) | `prop_3_9_isBetaBest_of_minFortNumber_ge_three`, `isBetaBest_of_powerDomNumber_eq_one`, `erratum_prop_3_9_cycleGraph_five` | `GammaThreshold.lean`, `ErrataWitnesses.lean` |
| Theorem 3.10 (`L486–498`, `L1268–1280`, repaired) & Figure 4 (`L1305–1397`) | `theorem_3_10_gamma_threshold`, `theorem_3_10_sharp_case_{1,2,3}`, `figure_4_case3Graph_three`, `erratum_prop_3_9_case3Graph_one` | `GammaThreshold.lean`, `ErrataWitnesses.lean` |
| Theorem 3.11 (`L1408–1410`) | `theorem_3_11_pds_in_minimal_fort_entrances`, `theorem_3_11_pds_in_minimal_fort_entrances_list` | `MinimumFort.lean` |
| Section 4 Conjecture & $P_n \square P_n$ (`L1447–1456`) | `largeMinFortMarginalObsConjecture_four_le_marginalObs`, `section_4_conditional_isBetaBest`, `grid_powerDomMaxObs_one`, `grid_minFortNumber`, `section_4_grid_counterexample`, `section_4_not_forall_minFortNumber_le_marginalObs` | `SquareGridBounds.lean` |
| Section 4 Conjecture & $\beta$-threshold refutation (`L1447–1456`) | `g24Graph`, `g24Graph_connected`, `g24Graph_four_le_degree`, `g24Graph_powerDomNumber`, `g24Graph_marginalObs_two`, `g24Graph_minFortNumber`, `not_largeMinFortMarginalObsConjecture`, `section_4_conditional_hypothesis_vacuous`, `g24Graph_not_isBetaBest_at_section_4_threshold`, `not_section_4_beta_threshold_unconditional` | `G24Graph.lean`, `Section4Refutation.lean` |

## Formalization Notes

Recorded discrepancies between the compiled LaTeX source
(`2025.12.08.BB.JK.SE.no.comments.tex`, `arXiv:2601.19775v1`,
27 Jan 2026) and the Lean 4 formalization under `Papers.arxiv_2601_19775`, all verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Cylindrical Star-Closure Column Bound (Lemma 2.3)

- **Compiled source**: `2025.12.08.BB.JK.SE.no.comments.tex:836–839` (Lemma 2.3, citing Lemma 2 of Dorfling and Henning, 2006).
- **Discrepancy**: The stated claim asserts that in $G = P_n \square C_{2m}$ ($m \ge n \ge 2$) with bipartition $(U_1, U_2)$, for any $T \subseteq U_i$ with $|T| < n$, the star closure $C^*(T)$ intersects at most $|T|$ columns of $P_n \square C_{2m}$. On $P_3 \square C_6$ ($n = m = 3$) with $T = \{(0, 0), (0, 2)\} \subseteq U_1$, $|T| = 2 < 3$, yet $(1, 1)$ is forced adjacent to $(0, 1)$, so $C^*(T)$ contains vertices in columns $0$, $1$, and $2$ ($3 > 2$ columns).
- **Formalized counterexamples**:
  - `SimpleGraph.not_cols_card_le_of_starClosure_pathGraph_three_cycleGraph_six`
    (`PaperLib/Combinatorics/Grid/CylindricalStarClosure.lean`)
  - `Papers.arxiv_2601_19775.lemma_2_3_cols_counterexample` (`GridGadgets.lean`)
  - `Papers.arxiv_2601_19775.erratum_cylindrical_starClosure_cols_counterexample` (`ErrataWitnesses.lean`)
- **Repair & downstream impact**: On the same hypotheses ($2 \le n \le m$, $T \subseteq U_i$, $|T| < n$), the sharp column bound is at most $2|T| - 1$ columns (`lemma_2_3_starClosure_cols_bound`), and the full cylinder vertex bound used in Lemma 2.4 remains $|C^*(T)| \le n|T|$ (`lemma_2_3_starClosure_cylinder_bound`). Consequently, Lemma 2.4 and Theorem 2.7 hold unmodified.

### 2. Missing Nonemptiness Hypothesis $A \neq \emptyset$ in Lemma 2.4

- **Compiled source**: `2025.12.08.BB.JK.SE.no.comments.tex:843–853` (Lemma 2.4, `arXiv:2601.19775v1`, Section 2.2).
- **Discrepancy**: Lemma 2.4 takes $s \in \mathbb{N}$, a graph $G'$ with $A \subseteq V(G')$ such that each $a \in A$ has at least $s + 1$ leaves outside $A$, $m \ge \ell > 4s$, and $S \subseteq V(G)$ with $|S| = s$, and concludes that if $A \subseteq S$, then every vertex of $V(G) \setminus V(G')$ is observed by $S$. When $A = \emptyset$ and $s = 0$, the leaf condition and $A \subseteq S$ hold vacuously for $S = \emptyset$ (e.g., on $G' = K_1$, $\ell = m = 5$), yet $|A| = 0$ makes layer $L_3$ empty, so $\mathrm{Obs}(G; \emptyset) = \emptyset$ and no vertex of $V(G) \setminus V(G')$ is observed.
- **Formalized counterexample**:
  - `Papers.arxiv_2601_19775.erratum_lemma_2_4_empty_affix` (`GridGadgets.lean`)
- **Repair & downstream impact**: `gadgetBlock_subset_powerDomClosure_of_subset`, `lemma_2_4_multiAffixGrid`, `lemma_2_4_affixGrid_all_observed`, and `lemma_2_4_bounded_observance_in_grid_gadget` include the explicit hypothesis `A.Nonempty` (or `(A k₀).Nonempty`). In Theorem 2.7, every affixed set $A_i$ has index $i \in R \setminus \{0\}$ (`1 ≤ i`), so `A_i.Nonempty` holds unconditionally.

### 3. Marginal Observance Monotonicity Remark (Section 3.1)

- **Compiled source**: `2025.12.08.BB.JK.SE.no.comments.tex:1069` (`arXiv:2601.19775v1`, Section 3.1).
- **Discrepancy**: The remark states that for a fixed graph $G$, the marginal observance $\mathrm{MObs}(G; k)$ is strictly increasing in $k$. In general, $\mathrm{MObs}(G; k)$ is positive on $1 \le k \le \gamma_P(G)$ (`one_le_marginalObs`, equivalently $\mathrm{maxObs}(G; k)$ is strictly increasing by Observation 1.2), rather than strictly increasing itself; in fact, Proposition 3.2 and Proposition 3.3 immediately analyze graphs with non-increasing marginal observances. On `disjointK2 2` ($2K_2$, with $\gamma_P = 2$), $\mathrm{MObs}(2K_2; 1) = 2 = \mathrm{MObs}(2K_2; 2)$.
- **Formalized counterexample**:
  - `Papers.arxiv_2601_19775.erratum_marginalObs_not_strictMono` (`ErrataWitnesses.lean`)
- **Downstream impact**: None; Propositions 3.1–3.3 and Theorem 3.10 do not rely on monotonicity of $\mathrm{MObs}(G; \cdot)$.

### 4. Initial-Term Omission in Cost Telescoping Identity (Section 3.1)

- **Compiled source**: `2025.12.08.BB.JK.SE.no.comments.tex:1076–1077` (`arXiv:2601.19775v1`, Section 3.1).
- **Discrepancy**: The displayed cost telescoping identity writes $\mathrm{C}(G; k, \beta) = \sum_{i=1}^k \mathrm{MC}(G; i, \beta)$, omitting the initial zero-sensor term $\mathrm{C}(G; 0, \beta) = \beta |V(G)|$. Whenever $V(G) \ne \emptyset$ and $\beta > 0$, this equality fails (for example, on $P_2$ with $k = 1 \in [\gamma_P(P_2)]$ and $\beta = 1$, $\mathrm{C}(P_2; 1, 1) = 1 \ne -1 = \sum_{i=1}^1 \mathrm{MC}(P_2; i, 1)$).
- **Formalized counterexample**:
  - `Papers.arxiv_2601_19775.erratum_cost_telescoping_missing_zero_term` (`ErrataWitnesses.lean`)
- **Repair & downstream impact**: `pmuCostSize_eq_zero_add_sum_Icc_marginalCost` (`Basic.lean`) proves the exact identity `pmuCostSize G k β = pmuCostSize G 0 β + ∑ i ∈ Finset.Icc 1 k, marginalCost G i β` for all $k \le |V(G)|$ and $\beta \in \mathbb{R}$. Downstream propositions rely only on the one-step difference `pmuCostSize_succ_sub` and hold unmodified.

### 5. Boundary Case $\gamma_P(G) = 1$ in Proposition 3.9 and Theorem 3.10 Case 3

- **Compiled source**: `2025.12.08.BB.JK.SE.no.comments.tex:486–498` (Summary Theorem 3.10) and `L1240–1303` (Proposition 3.9 and Theorem 3.10).
- **Discrepancy**:
  1. When $\underline{f}(G) \ge 3$ and $\gamma_P(G) = 1$, the expression
     $\frac{1}{3} - \frac{\underline{f}(G) - 3}{3(\underline{f}(G) + 3\gamma_P(G) - 6)}$
     has vanishing denominator when $\underline{f}(G) = 3$ (e.g., `case3Graph 1` on $6$ vertices and `cycleGraph 5` on $5$ vertices, both satisfying $\underline{f}(G) = 3$ and $\gamma_P(G) = 1$), and for $k = 1$ in the proof of Proposition 3.9 no $k \in [1, \gamma_P(G) - 1]$ exists.
  2. In Theorem 3.10 Case 3 ($6 \mid n$, $k = n/6$), when $n = 6$ ($k = 1$), a single vertex $v \in K$ is already a minimum power dominating set, so $\mathrm{C}(G; \{v\}, \beta) = 1$ is not strictly less than $\gamma_P(G) = 1$ (and for $\beta = 1/4 < 1/3$, every minimum power dominating set is $\beta$-best).
- **Formalized counterexample witnesses**:
  - `Papers.arxiv_2601_19775.erratum_prop_3_9_case3Graph_one` (`ErrataWitnesses.lean`)
  - `Papers.arxiv_2601_19775.erratum_prop_3_9_cycleGraph_five` (`ErrataWitnesses.lean`)
- **Repair**:
  - When $\gamma_P(G) = 1$, the exact $\beta$-best threshold for minimum power dominating sets is simply $1 / |V(G)| \le \beta$ (`isBetaBest_of_powerDomNumber_eq_one` in `GammaThreshold.lean`).
  - `prop_3_9_isBetaBest_of_minFortNumber_ge_three` adds the explicit assumption `2 ≤ G.powerDomNumber` (ensuring $\underline{f}(G) + 3\gamma_P(G) - 6 \ge 3 > 0$).
  - `gammaThreshold` and `theorem_3_10_gamma_threshold` branch cleanly on `G.powerDomNumber ≤ 1`, and `theorem_3_10_sharp_case_3` takes `2 ≤ k` ($n = 6k \ge 12$).

### 6. Counterexample to the Section 4 Conjecture and Unconditional $\beta$-Best Threshold (Section 4)

- **Compiled source**: `2025.12.08.BB.JK.SE.no.comments.tex:1447–1456` (`arXiv:2601.19775v1`, Section 4).
- **Finding**: Section 4 conjectures that whenever $\underline{f}(G) \ge 4$, every marginal observance step $1 \le i \le \gamma_P(G)$ satisfies $\mathrm{MObs}(G; i) \ge 4$ (`SimpleGraph.LargeMinFortMarginalObsConjecture`), and notes that this would yield the minimum-PDS $\beta$-best threshold
  $$\max\left(\frac{1}{4} - \frac{\underline{f}(G) - 4}{4(\underline{f}(G) + 4\gamma_P(G) - 8)},\; \frac{\gamma_P(G)}{|V(G)|}\right) \le \beta.$$
  Both the conjecture and the unconditional $\beta$-best threshold are **false**, even for connected simple graphs of minimum degree at least $4$:
  - **Counterexample (`g24Graph` in `G24Graph.lean`, `Section4Refutation.lean`)**: Let `g24Graph` be the 24-vertex, 56-edge connected graph (`g24Graph_connected`) formed by taking the 21-vertex point-line incidence graph of the affine plane $\mathrm{AG}(2, 3)$ (12 lines `1..12` and 9 points `13..21`), adding a hub `0` adjacent to all 12 lines, and adding 2 parallel-class guard vertices `22` (adjacent to `0, 1, 2, 3`) and `23` (adjacent to `0, 4, 5, 6`). Every vertex has degree at least $4$ (`g24Graph_four_le_degree`, with $\delta = 4$).
  - **Verified invariants**:
    - Minimum fort number $\underline{f}(\mathrm{g24Graph}) = 6 \ge 4$ (`g24Graph_minFortNumber`, with upper bound witnessed by the 6-vertex fort `{0, 13, 14, 15, 22, 23}` and lower bound proved by structural decomposition and depth-$\le 12$ kernel verification).
    - Power domination number $\gamma_P(\mathrm{g24Graph}) = 3$ (`g24Graph_powerDomNumber`) and exact maximum observances $\mathrm{maxObs}(\mathrm{g24Graph}; k) = (0, 15, 18, 24)$ for $k = 0, 1, 2, 3$ (`g24Graph_powerDomMaxObs_one`, `g24Graph_powerDomMaxObs_two`, `g24Graph_powerDomMaxObs_three`).
    - Second marginal observance $\mathrm{MObs}(\mathrm{g24Graph}; 2) = 18 - 15 = 3 < 4$ (`g24Graph_marginalObs_two`), refuting `SimpleGraph.LargeMinFortMarginalObsConjecture` (`not_largeMinFortMarginalObsConjecture`) and making the conditional Section 4 theorems vacuously true (`section_4_conditional_hypothesis_vacuous`).
    - At the Section 4 threshold $\beta = \max(1/4 - (6-4)/(4(6+12-8)),\; 3/24) = 1/5$ (`g24Graph_section_4_beta_threshold_eq`), and indeed for all $\beta < 2/9$, the single-PMU placement `{0}` achieves $\mathrm{C}(\mathrm{g24Graph}; \{0\}, \beta) = 1 + 9\beta < 3 = \mathrm{C}(\mathrm{g24Graph}; S, \beta)$ for every minimum power dominating set $S$ (`g24Graph_pmuCost_zero_lt_minPDS`, `g24Graph_not_isBetaBest_at_section_4_threshold`), refuting the unconditional Section 4 $\beta$-best threshold (`not_section_4_beta_threshold_unconditional`).
