# Tropical $k$-means clustering for phylogenetic trees (`arXiv:2602.24095`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Tropical $k$-means clustering for phylogenetic trees*
- **Author(s)**: Fabian Lenzen, Lena Weis
- **Copyright**: Copyright © 2026 Fabian Lenzen, Lena Weis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.24095 (`arXiv:2602.24095v1`); arXiv math.CO (2026), staged source date 2026-02-27 (`notes.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `EpsBergmanThickeningQuestion` (`Papers/arxiv_2602_24095/ThickeningAndOutlook.lean`) and `CombinatorialTypeRecoveryQuestion` (`Papers/arxiv_2602_24095/ThickeningAndOutlook.lean`) formalize the open questions in Section 4.1 (`q:epsilon_ultra_metric`) and Section 5 (`sec:outlook`) as explicit `Prop` definitions rather than axioms.
- **Resolution of Section 4.1 (`q:epsilon_ultra_metric`):** `Papers/arxiv_2602_24095/ThickeningRefutation.lean` proves shift non-invariance of `IsRawEpsUltrametric` (`not_isRawEpsUltrametric_shift_invariant`), the positive small-set case (`epsBergmanThickeningQuestion_of_card_le_two`), and refutes BOTH Parts 1 and 2 of `EpsBergmanThickeningQuestion X` for every `X` with `4 ≤ Fintype.card X` (`not_epsBergmanThickeningQuestion_of_four_le_card`, `not_epsBergmanThickeningQuestion_fin_four`).

## Scope & Formalization Notes

This formalization covers all mathematical definitions, propositions, lemmas, theorems, corollaries, examples, and open questions from `notes.tex` (`arXiv:2602.24095v1`, 2026-02-27) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms.

- **Repaired statements**: A small number of inequalities and tabular/example assertions in `notes.tex` require corrections documented in [Formalization Notes](#formalization-notes); each repair is proved directly, and each discrepancy has a compiling counterexample or exact witness in `Papers/arxiv_2602_24095/Errata.lean`. In particular, the main coarse-type recovery theorem (`tropicalKMeansPP_recovery`) replaces the scale-sensitive $(\Omega - \omega)$ denominator in `eq:tropicalk-means-assumption` with the normalized $(2 + \log k)$ factor matching the proof's expectation inequality and establishes the positive Markov recovery probability bound $1 - E / L_{\min} \le \mathbb{P}(\text{output} = \mathcal{C})$.
- **Open questions & $\epsilon$-ultrametric gauge normalization**: The $\epsilon$-ultrametric thickening convexity question (`q:epsilon_ultra_metric`) and the Section 5 $\zeta$-binary combinatorial-type recovery question are formalized as `Prop` definitions (`EpsBergmanThickeningQuestion` and `CombinatorialTypeRecoveryQuestion`) rather than proven claims. Because the raw inequality $(1 - \epsilon)\max\{t_{ab}, t_{ac}, t_{bc}\} \le \mathrm{mid}(t_{ab}, t_{ac}, t_{bc})$ (`notes.tex`, L1420–1423) is not invariant under tropical scalar shifts $t \mapsto t + c\mathbf{1}$ for $\epsilon \neq 0$, `epsBergmanThickening` evaluates it on the canonical nonnegative zero-minimum representative `minZeroRep q` (which agrees with `bergmanFanKN X` at $\epsilon = 0$, `epsBergmanThickening_zero`).
- **Empirical and software sections**: Software implementation details in `OSCAR`/`polymake`/`MCF`, floating-point correction heuristics, and empirical experiments on the 268 apicomplexa gene trees (Section 4) are outside the scope of mathematical theorem proving, while the exact mathematical Pareto and co-Pareto properties for rooted triplets stated in Section 4.2 are proved in full (`ThickeningAndOutlook.lean`).

## Module Map

### Paper Modules (`Papers.arxiv_2602_24095`)

- [`Papers/arxiv_2602_24095.lean`](Papers/arxiv_2602_24095/): root export module.
- [`BergmanTrees.lean`](Papers/arxiv_2602_24095/BergmanTrees.lean): `TaxonPair`, equidistant tree distance vectors `treeVec`, the Semple–Steel quotient injection `treeVec_eq_iff`, the Bergman fan `bergmanFanKN`, Hampe's max-tropical convexity `isMaxTropConvex_bergmanFanKN`, consensus containment `tropicalMedian_mem_bergmanFanKN`, skewness sharpness `bergmanFanKN_skewness`, `bergmanFanKN_pseudo_triangle`, `bergmanFanKN_symDist_bounds`, and `exampleFourTaxonTree`.
- [`CoarseType.lean`](Papers/arxiv_2602_24095/CoarseType.lean): coarse-type cones `coarseTypeCone`, split characterization `mem_coarseTypeCone_iff_split`, max-tropical convexity of `coarseTypeCone` and `depthBoundedCoarseCone`, median closure `tropicalMedian_mem_coarseTypeCone`, within-coarse-type distance bounds (`sameCoarseType_tropicalAsymDist_le`, `sameCoarseType_two_parts_tropicalAsymDist_le`, `sameCoarseType_binary_tropicalAsymDist_le`), and the binary cross-coarse-type lower bound `diffCoarseType_binary_tropicalAsymDist_ge`.
- [`TropicalKMeans.lean`](Papers/arxiv_2602_24095/TropicalKMeans.lean): tropical multi-center/partition objectives, tie-preserving Lloyd iteration (`tropLloydStep`, `tropLloydRun`), monotone and strict descent, finite termination `tropicalKMeans_terminates`, `exampleLocalOptimum`, `exampleModifiedComaneciJoswig`, and the $2n(2 + \log k)$ competitive bound `tropicalKMeansPP_expected_loss_le` / `tropicalKMeansPP_competitive_factor_le`.
- [`CoarseTypeClusters.lean`](Papers/arxiv_2602_24095/CoarseTypeClusters.lean): `isWellBoundedBinaryTreeSet`, `torusCoarseType`, `coarseTypeClusters`, `coarseTypeClusters_finpartition`, fiber specification, and Claim 1 (`coarseTypeClusters_tropPartitionLoss_le`).
- [`Recovery.lean`](Papers/arxiv_2602_24095/Recovery.lean): Claim 2 (`fermatWeberScore_mixedCluster_gt`, `other_clustering_tropPartitionLoss_gt`), the main recovery theorem (`tropicalKMeansPP_recovery`, `tropicalKMeansPP_recovery_of_trees`), and the concrete joint non-vacuity witness `exists_thmTropicalKMeans_witness`.
- [`ThickeningAndOutlook.lean`](Papers/arxiv_2602_24095/ThickeningAndOutlook.lean): $\epsilon$-ultrametrics (`midThree`, `IsRawEpsUltrametric`, `epsBergmanThickening`, `EpsBergmanThickeningQuestion`), rooted-triplet Pareto and co-Pareto properties (`HasRootedTriplet`, `hasRootedTriplet_tropConvexHull`, `hasRootedTriplet_tropicalMedian`, `exists_hasRootedTriplet_of_tropConvexHull`, `exists_hasRootedTriplet_of_tropicalMedian`), and Section 5 max-tropical convexity of combinatorial-type cones (`combinatorialTypeCone`, `isMaxTropConvex_combinatorialTypeCone`, `CombinatorialTypeRecoveryQuestion`).
- [`Errata.lean`](Papers/arxiv_2602_24095/Errata.lean): compiling counterexamples and exact calculations corresponding to [Formalization Notes](#formalization-notes).

### Reusable Library Modules Used

- `PaperLib.Algebra.Tropical.TropicalTorus`: tropical torus quotient $\mathbb{R}^\iota / \mathbb{R}\mathbf{1}$, asymmetric and symmetric tropical distances, skewness, pseudo-triangle inequality, max-tropical convexity, and tropical convex hulls.
- `PaperLib.Algebra.Tropical.FermatWeber`: Fermat–Weber scores and sets, tropical vertices, and the tropical median consensus point.
- `PaperLib.Combinatorics.PhylogeneticTree.Equidistant`: three-point condition, equidistant phylogenetic trees, Semple–Steel equivalence, height shifts, inner node depths $\nu(t), \eta(t)$, binary trees, and coarse types.
- `PaperLib.Statistics.Clustering.LloydSeeding`: generalized Voronoi assignments, tie-preserving Lloyd iteration, and $k$-means++ seeding distributions on finite sets.
- `PaperLib.Statistics.Clustering.CompetitiveRatio`: directed quasi-metric $k$-means++ competitive ratio bound and Markov recovery inequality.

## Formalization Notes

This document records mathematical statement discrepancies and proof typos encountered while formalizing Fabian Lenzen and Lena Weis, *Tropical $k$-means clustering for phylogenetic trees* (`arXiv:2602.24095v1`, 2026-02-27, `notes.tex`). Every discrepancy is backed by a compiling witness or counterexample in [`Errata.lean`](Papers/arxiv_2602_24095/Errata.lean) under standard Lean axioms, together with the corresponding repaired statement in the main formalization.

### 1. Argument Order in the Skewness Remark (`notes.tex`, L549–551)

- **Source text**: In the remark following equation `(eq:skewness)` (Section 2.2), for $t = 0$ and $t' = -e_1$ in $B(K_N)$, the text writes $d_\Delta(t', t) = n - 1$, whereas line 555 describes the same configuration for $N = 4$ ($n = 6$) as points "at distance $1$ to $0$ and distance $5$ from $0$."
- **Mathematical fact**: Under `eq:def-tropdist`,
  $$d_\Delta(x, y) = \sum_{i=1}^n (y_i - x_i) + n \max_{1 \le i \le n} (x_i - y_i),$$
  evaluating at $t = 0$ and $t' = -e_p$ gives $d_\Delta(t', t) = 1$ and $d_\Delta(t, t') = n - 1$.
- **Formalization & witness**: [`BergmanTrees.lean`](Papers/arxiv_2602_24095/BergmanTrees.lean) proves `bergmanFanKN_skewness` with $d_\Delta(t_1, t_0) = 1$ and $d_\Delta(t_0, t_1) = n - 1$; [`Errata.lean`](Papers/arxiv_2602_24095/Errata.lean) (`counterexample_skewness_arg_order`) constructs $t = 0$ and $t' = -e_{p_0}$ in `bergmanFanKN (Fin 4)` and verifies $d_\Delta(t', t) = 1 \neq 5$ and $d_\Delta(t, t') = 5$.

### 2. Pairwise Distance Entries in `fig:local-optimum` (`notes.tex`, L993–999)

- **Source text**: For $v_1 = (1, 3, 0)^\top$, $v_2 = (0, 3, 1)^\top$, $v_3 = (0, 0, 1)^\top$, $v_4 = (1, 0, 0)^\top$ and optimal medians $c_1^* = (0, 2, 0)^\top$, $c_2^* = (1, 0, 1)^\top$ in $\mathbb{R}^3 / \mathbb{R}\mathbf{1}$ (`ex:local-optimum`), the table in `fig:local-optimum` reports $d_\Delta(v_2, v_1) = 6$, $d_\Delta(v_2, c_1^*) = 2$, and $d_\Delta(v_1, c_2^*) = 4$.
- **Mathematical fact**: Evaluating `eq:def-tropdist` gives $d_\Delta(v_2, v_1) = 3 \neq 6$, $d_\Delta(v_2, c_1^*) = 1 \neq 2$, and $d_\Delta(v_1, c_2^*) = 7 \neq 4$. The clustering assertions in `ex:local-optimum`—initial clusters $\{v_1, v_4\}, \{v_2, v_3\}$ of loss $6$ vs. optimal clusters $\{v_1, v_2\}, \{v_3, v_4\}$ with centroids $c_1^*, c_2^*$ of loss $4$—all hold verbatim.
- **Formalization & witness**: `exampleLocalOptimum` ([`TropicalKMeans.lean`](Papers/arxiv_2602_24095/TropicalKMeans.lean)) proves the clustering and optimality assertions; `counterexample_localOptimum_table` ([`Errata.lean`](Papers/arxiv_2602_24095/Errata.lean)) establishes all exact distances in the table.

### 3. Modified Comăneci–Joswig Second Assignment Step and $\alpha$-Threshold (`notes.tex`, L1024–1033)

- **Source text**: For the columns $v_1, \dots, v_6$ of $V_\alpha$ ($\alpha \ge 2$) initialized at $\{v_4, v_6\}$:
  1. For tropical $2$-means, L1025 states that after replacing the centroids by the tropical medians $\{(9, -6, -3)^\top, v_6\}$ of $\{v_1, \dots, v_5\}$ and $\{v_6\}$, "the partitioning remains unchanged after the second A-step."
  2. For coordinatewise maxima, L1020/L1024 specify $\alpha \ge 2$ and L1032 states that "after the second assignment step the sets will be partitioned into $\{v_3\}$ and $\{v_1, v_2, v_4, v_5, v_6\}$."
- **Mathematical fact**:
  1. For every $\alpha \ge 2$, $d_\Delta(v_4, (9, -6, -3)^\top) = 21 > 12 = d_\Delta(v_4, v_6)$, so $v_4$ moves from the first cluster to the second at the second A-step, producing $\{v_1, v_2, v_3, v_5\}$ and $\{v_4, v_6\}$ with strictly smaller loss.
  2. Under coordinatewise maxima $\mu_1^{\max} = (14, 1, 2 + \alpha)^\top$ and $\mu_2^{\max} = v_6$, we have $d_\Delta(v_5, \mu_1^{\max}) = 5 + \alpha$ and $d_\Delta(v_5, v_6) = 45$, so for $2 \le \alpha \le 40$ the site $v_5$ stays in the first cluster; $\{v_3\}$ is isolated precisely for $\alpha > 40$.
- **Formalization & witness**: `exampleModifiedComaneciJoswig` ([`TropicalKMeans.lean`](Papers/arxiv_2602_24095/TropicalKMeans.lean)) proves step-1 clustering and the unique median $(9, -6, -3)^\top$ for $\alpha \ge 2$, and isolation of $\{v_3\}$ under coordinatewise maxima for $\alpha > 40$. `counterexample_modifiedComaneciJoswig_step2` ([`Errata.lean`](Papers/arxiv_2602_24095/Errata.lean)) proves both the cluster switch of $v_4$ at the second A-step for all $\alpha \ge 2$ and the retention of $v_5$ in cluster $0$ for $2 \le \alpha \le 40$.

### 4. Inline $\iota$ Bound in Lemma `lem:upper-bound` (`notes.tex`, L1148)

- **Source text**: Lemma `lem:upper-bound` states $d_\Delta(t, t') \le (n + \iota) 2(\Omega - \omega)$ with the inline display $\iota \coloneqq \sum_{i \in I} \binom{|X_i|}{2} \le (2n - N + 1)2(\Omega - \omega)$.
- **Mathematical fact**: The proof at L1178 shows $\iota \le \binom{N-1}{2} = n - N + 1$ for binary trees (when $|I| = 2$), which makes $n + \iota \le 2n - N + 1$ and yields the binary distance bound $d_\Delta(t, t') \le (2n - N + 1)2(\Omega - \omega)$. The inline inequality comparing $\iota$ directly to $(2n - N + 1)2(\Omega - \omega)$ fails when $\Omega - \omega$ is small.
- **Formalization & witness**: [`CoarseType.lean`](Papers/arxiv_2602_24095/CoarseType.lean) proves `withinCoarsePairs_le_of_card_two` ($\iota \le \binom{N-1}{2} = n - N + 1$) and the full distance upper bounds (`sameCoarseType_tropicalAsymDist_le`, `sameCoarseType_binary_tropicalAsymDist_le`). [`Errata.lean`](Papers/arxiv_2602_24095/Errata.lean) (`counterexample_withinCoarsePairs_inline_bound`) constructs a binary 4-taxon caterpillar tree with $\omega = 1$, $\Omega = 11/10$, and $\iota = 3 > 9/5 = (2n - N + 1)2(\Omega - \omega)$.

### 5. Cross-Coarse-Type Lower Bound Prose Remark (`notes.tex`, L1182)

- **Source text**: Before `lem:lower-bound`, the prose states: "On the other hand, if the two trees $t$ and $t'$ have different coarse type, then $d_\Delta(t, t') \ge 2(\eta(t) - \nu(t'))$."
- **Mathematical fact**: This unquantified prose bound fails even on 4-taxon equidistant trees with strictly positive inner-node depths, both when one tree is non-binary and when both trees are binary. The formal binary cross-coarse-type lower bound `lem:lower-bound` (L1185–1195) holds as stated.
- **Formalization & witness**: `diffCoarseType_binary_tropicalAsymDist_ge` ([`CoarseType.lean`](Papers/arxiv_2602_24095/CoarseType.lean)) proves `lem:lower-bound` for all binary trees. `counterexample_nonbinary_diffCoarseType_lb` ([`Errata.lean`](Papers/arxiv_2602_24095/Errata.lean)) exhibits both a non-binary/binary pair with $d_\Delta(t, t') = 10 < 18 = 2(\eta(t) - \nu(t'))$ and a binary/binary pair with $d_\Delta(t, t') = 14 < 18 = 2(\eta(t) - \nu(t'))$.

### 6. Recovery Hypothesis `eq:tropicalk-means-assumption`, Proof Typos, and Markov Recovery Formulation in `thm:tropicalk-means` (`notes.tex`, L1293–1365)

- **Hypothesis `eq:tropicalk-means-assumption` (L1301)**: The display writes
  $$\frac{\Omega}{\omega} < 1 + \frac{n + N - 1}{4n(2n - N + 1)(n - 1)(\Omega - \omega)|\mathcal{S}|},$$
  placing $(\Omega - \omega)$ in the denominator instead of $(2 + \log k)$ (cf. `eq:exp-value-ineq` at L1360). Because $\Omega / \omega$ is invariant under uniform edge-length scaling $(t \mapsto c \cdot t, \omega \mapsto c\omega, \Omega \mapsto c\Omega)$ while $1/(\Omega - \omega)$ scales as $c^{-1}$, every dataset with $\Omega > \omega$ satisfies L1301 for sufficiently small $c > 0$. Using L1301 literally fails to imply either Claim 2 or expected-loss separation, and allows the alternative partition to have lower loss than the coarse-type clustering.
- **Proof algebra typos (L1347, L1352, L1361)**:
  - Line 1347 writes $N - 2 \ge 1 > \frac{n - N + 1}{2n(n-1)(2 + \log k)|\mathcal{S}|}$; the derivation of $\frac{\Omega}{\omega} - 1 < \frac{N - 2}{4n}$ from the normalized hypothesis uses
    $$\frac{n + N - 1}{4n(2n - N + 1)(n - 1)(2 + \log k)|\mathcal{S}|} < \frac{N - 2}{4n},$$
    requiring $n + N - 1$ in the numerator and the factor $(2n - N + 1)$ in the denominator (`gap_inequality_of_assumption`).
  - Lines 1352 and 1361 write $\frac{\omega(n - N + 1)}{n - 1}$ in place of $\frac{\omega(n + N - 1)}{n - 1}$ (matching `claim:other-clustering` at L1327 and L1363).
- **Conclusion formulation (L1303–1304, L1364)**: While the text concludes "in expectation, the tropical $k$-means++ clustering algorithm yields the clustering $\mathcal{C}$," the proof shows $\mathbb{E}[\ell(\mathcal{C}_{\mathrm{out}})] < L_{\min}$ whereas every $\mathcal{C}' \neq \mathcal{C}$ satisfies $\ell(\mathcal{C}') > L_{\min}$; by Markov's inequality, this implies positive recovery probability $\mathbb{P}(\mathcal{C}_{\mathrm{out}} = \mathcal{C}) \ge 1 - \mathbb{E}[\ell(\mathcal{C}_{\mathrm{out}})] / L_{\min} > 0$.
- **Formalization & witness**:
  - [`Recovery.lean`](Papers/arxiv_2602_24095/Recovery.lean) formalizes `other_clustering_tropPartitionLoss_gt` (Claim 2) and `tropicalKMeansPP_recovery` (`thm:tropicalk-means`) using the normalized $(2 + \log k)$ denominator in place of $(\Omega - \omega)$, proving both the loss bounds and the Markov recovery bound `1 - E / Lmin ≤ (ν (coarseTypeClusters S)).toReal` (`0 < ν (coarseTypeClusters S)`), accompanied by the concrete four-taxon witness `exists_thmTropicalKMeans_witness`.
  - [`Errata.lean`](Papers/arxiv_2602_24095/Errata.lean) (`counterexample_raw_thm_tropicalkmeans`) constructs a 3-tree binary dataset on `Fin 4` rescaled by $10^{-9}$ satisfying the literal inequality L1301 with $(\Omega - \omega)$ in the denominator for which the intermediate lower-bound expression is negative, an alternative partition has strictly smaller loss than the coarse-type partition, the expected tropical $2$-means++ loss is strictly less than the coarse-type loss, and tropical $2$-means++ outputs the coarse-type partition with probability strictly less than $1 / 8$.
