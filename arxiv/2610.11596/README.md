# Formalization of `arXiv:2610.11596v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of *On the Graph Corresponding to Center of
Distances of Metric Space* by Oleksiy Dovgoshey and Olga Rovenska.

## Formalization Notes

The notes below record two statement observations encountered while formalizing Oleksiy Dovgoshey
and Olga Rovenska, *"On the Graph Corresponding to Center of Distances of Metric Space"*,
`arXiv:2610.11596v1`
(`On_the_Graph_Corresponding_to_Center_of_Distances_of_Metric_Space.tex`).

---

### 1. Theorem 3.12 (Section 3, lines 1425–1439) — Odd-Order Copy Count $k P_2$ vs. $(k - 1) P_2$

#### Compiled Source Location
- **Version**: `arXiv:2610.11596v1`
- **Location**: Section 3, Theorem 3.12,
  `On_the_Graph_Corresponding_to_Center_of_Distances_of_Metric_Space.tex`, lines 1433–1438:
  > If $n$ is an odd number, $n = 2k + 1$, then the equality $|E(CG_X)| = k + 1$ holds if and only
  > if $CG_X$ is isomorphic to the disjoint union of $P_3$ and $k P_2$.

#### Note
For a finite metric space $(X, d)$ of odd cardinality $n = 2k + 1 \ge 2$ (so $k \ge 1$), the
central graph $CG_X$ has vertex set $X$ of order $2k + 1$, whereas the disjoint union of $P_3$ and
$k P_2$ has $3 + 2k = 2k + 3 = n + 2$ vertices and $2 + k = k + 2$ edges. Consequently, no graph of
order $2k + 1$ can be isomorphic to $P_3 \sqcup k P_2$.

This is a typographical slip when transcribing the odd-order case from the proof of Theorem 3.10:
at lines 1365–1376 of the compiled `.tex` source, the component decomposition in the odd case is
explicitly written as $P_3 \cup (m - 1) P_2$, with vertex count $3 + 2(m - 1) = 2m + 1$ and edge
count $2 + (m - 1) = m + 1$.

#### Formal Counterexamples (`Papers/arxiv_2610_11596/Extremal.lean`)
1. **Concrete three-point Euclidean subspace ($n = 3 = 2 \cdot 1 + 1$, $k = 1$)**:
   On $X = \{0, 1, 2\} \subseteq \mathbb{R}$ with the standard Euclidean metric (and isometrically
   on the finite type `Papers.arxiv_2610_11596.CollinearThreeSpace`), $|X| = 3 \ge 2$,
   $C(X) = \{0, 1\}$, $CG_X \cong P_3$, and $|E(CG_X)| = 2 = 1 + 1$, while $P_3 \sqcup 1 P_2$ has
   $5$ vertices and is therefore not isomorphic to $CG_X$:
   - `Papers.arxiv_2610_11596.not_iso_pathGraph_three_sum_copiesGraph_one_threePointReal`
   - `Papers.arxiv_2610_11596.not_iso_pathGraph_three_sum_copiesGraph_one_collinearThreeSpace`
2. **Concrete five-point bicentral space ($n = 5 = 2 \cdot 2 + 1$, $k = 2$)**:
   On `Papers.arxiv_2610_11596.ExtremalOddFin5`, $|X| = 5 \ge 2$, $C(X) = \{0, 2\}$,
   $|E(CG_X)| = 3 = 2 + 1$, and $CG_X \cong P_3 \sqcup 1 P_2$, whereas $CG_X \not\cong P_3 \sqcup
   2 P_2$:
   - `Papers.arxiv_2610_11596.not_iso_printed_odd_branch_extremalOddFin5`
3. **Universal order obstruction for all odd $n = 2k + 1$**:
   - `Papers.arxiv_2610_11596.isEmpty_centralGraph_iso_pathGraph_three_sum_copiesGraph_self`

#### Sharp Amended Statement (`Papers/arxiv_2610_11596/Extremal.lean`)
Replacing $k P_2$ by $(k - 1) P_2$ matches line 1365 of the proof of Theorem 3.10 and gives the
exact biconditional for all odd $n = 2k + 1 \ge 2$:
- `Papers.arxiv_2610_11596.ncard_edgeSet_centralGraph_eq_iff_iso_pathGraph_three_sum_copiesGraph`:
  for every finite metric space $(X, d)$ with $2 \le |X|$ and $|X| = 2k + 1$,
  $$|E(CG_X)| = k + 1 \iff CG_X \cong P_3 \sqcup (k - 1) P_2.$$

---

### 2. Conjecture 4.2 (Section 4) — Unrestricted Metric Competitors vs. Ultrametric Competitors

#### Compiled Source Location
- **Version**: `arXiv:2610.11596v1`
- **Location**: Section 4, Conjecture 4.2,
  `On_the_Graph_Corresponding_to_Center_of_Distances_of_Metric_Space.tex`:
  > Let $(X, d)$ be a finite ultrametric space with $|X| \ge 4$, let the central graph $CG_X$ be
  > $3$-central, and let $G_X$ be the diametrical graph of $(X, d)$. Then the following statements
  > are equivalent.
  > (i) The diametrical graph $G_X$ is complete bipartite with parts $X_1, X_2$ satisfying
  > $\min\{|X_1|, |X_2|\} = 2$, and the central graph $CG_X$ is the union $G_X \cup S_1 \cup S_2$
  > with star graphs $S_1, S_2$ such that $V(S_1) = X_1$ and $V(S_2) = X_2$.
  > (ii) The inequality $|E(CG_X)| \le |E(CG_Y)|$ holds for all metric spaces $(Y, \rho)$ which
  > have $3$-central $CG_Y$ and satisfy $|Y| = |X|$.

#### Note
In the literal wording of condition (ii), the competitor space $(Y, \rho)$ ranges over all general
metric spaces of cardinality $|X|$ with $3$-central $CG_Y$, rather than being restricted to
ultrametric spaces. Under this unrestricted metric-competitor quantification, condition (i) does
not imply condition (ii) at $|X| = 4$.

#### Formal Refutation and Ultrametric-Restricted Formulation (`Papers/arxiv_2610_11596/Conjectures.lean`)
- **Unrestricted formulation**: `Papers.arxiv_2610_11596.UltrametricThreeCentralMinConjecture`
  (with per-order predicate `Papers.arxiv_2610_11596.UltrametricThreeCentralMinConjectureFor` and
  structural predicate `Papers.arxiv_2610_11596.IsBipartiteDiametricalStarUnion`, whose edge count
  is computed by `Papers.arxiv_2610_11596.ncard_edgeSet_centralGraph_of_isBipartiteDiametricalStarUnion`).
- **Four-point counterexample**:
  - `Papers.arxiv_2610_11596.fin4BalancedUltrametric` is a $4$-point $3$-central ultrametric space
    satisfying condition (i) with $|X_1| = |X_2| = 2$ and $|E(CG_X)| = 6$.
  - `Papers.arxiv_2610_11596.fin4CycleThreeCentralMetric` is a $4$-point non-ultrametric space
    with center of distances $\{0, 2, 3\}$ (hence $3$-central) whose central graph is a $4$-cycle
    with $|E(CG_Y)| = 4 < 6 = |E(CG_X)|$.
- **Formal refutation**: `Papers.arxiv_2610_11596.not_ultrametricThreeCentralMinConjecture`.
- **Ultrametric-restricted variant**:
  `Papers.arxiv_2610_11596.UltrametricThreeCentralMinAmongUltrametricConjecture` records the
  natural open version in which the competitor space $(Y, \rho)$ in condition (ii) is also assumed
  to be an ultrametric space.

## Source & Attribution

- **Title**: *On the Graph Corresponding to Center of Distances of Metric Space*
- **Authors / Creators**: Oleksiy Dovgoshey and Olga Rovenska
- **Source**: [https://arxiv.org/abs/2610.11596](https://arxiv.org/abs/2610.11596) (`arXiv:2610.11596v1`, 2026-10-08)
- **Copyright**: Copyright © 2026 Oleksiy Dovgoshey and Olga Rovenska (retained under the source license)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/),
  legal code [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided on an "as-is" and "as-available" basis
  without warranties or conditions of any kind, as set forth in Section 5 of `CC BY 4.0`.
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2610_11596.lean`
  and `Papers/arxiv_2610_11596/*.lean`, together with `README.md`, constitute an
  AI-generated formalization adapted from `arXiv:2610.11596v1`.
- **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies any assertion or
  suggestion that the original authors endorse this adaptation or its use.

## Mathematical Scope

- **Coverage**:
  - Every definition, remark, lemma, proposition, corollary, theorem, figure classification, and
    example in Sections 1–3 of `arXiv:2610.11596v1` (including the cited ultrametric diametrical
    graph theorem `Theorem 2.15`, the finite ultrametric bound
    $2^{\lvert C(Y)\rvert - 1} \le \lvert Y\rvert$, and the equality completeness result in
    `Example 3.7`) is proved unconditionally under standard Lean axioms.
  - In Theorem 3.12, the printed odd-order branch $n = 2k + 1$ writes $P_3 \cup k P_2$
    ($2k + 3$ vertices) instead of $P_3 \cup (k - 1) P_2$ ($2k + 1$ vertices, as established in the
    proof of Theorem 3.10 at line 1365). Both compiling counterexamples to the printed wording and
    the sharp $(k - 1) P_2$ biconditional are proved in `Extremal.lean` and documented in
    `## Formalization Notes`.
  - Section 4 formulates two open conjectures (`Conjecture 4.1`, `Conjecture 4.2`) and one open
    extremal problem (`Problem 4.3`, alongside `Problem 1.3`). Following standard practice for
    unproved statements, the conjectures are formalized as `Prop` definitions and the extremal
    quantities as guarded `sInf` functions in `Conjectures.lean`, accompanied by unconditional
    proofs of the $n \in \{1, 2, 4\}$ realizations and odd-$n \ge 3$ parity impossibility for
    `Conjecture 4.1`, exact values of `Problem 4.3` for $1 \le k \le 4$, and a four-point
    counterexample refuting the unrestricted metric-competitor reading of `Conjecture 4.2`
    alongside its ultrametric-competitor formulation (documented in `## Formalization Notes`).

## Section-to-Module Mapping

| Module | Lines | Paper Sections & Items |
|:--- | ---: |:--- |
| `Papers/arxiv_2610_11596.lean` | 78 | Umbrella module re-exporting all formalization submodules |
| `Papers/arxiv_2610_11596/Defs.lean` | 916 | Section 1 (`Definitions 1.1–1.2`), Section 2 (`Definitions 2.1–2.4, 2.6–2.7, 2.9, 2.12–2.13`, `Remark 2.5`, `Propositions 2.8, 2.10`, `Theorem 2.11`), Section 3 (`Lemma 3.1`) |
| `Papers/arxiv_2610_11596/Diametrical.lean` | 616 | Section 2 (`Definition 2.14`, `Theorem 2.15`, `Remark 2.16`), Section 3 (`Propositions 3.2, 3.4`, `Corollary 3.5`) |
| `Papers/arxiv_2610_11596/Examples.lean` | 1,364 | Section 3 (`Figure 1`, `Example 3.3`, `Figure 2`, `Example 3.6`, `Example 3.7`) and finite ultrametric bound $2^{\lvert C(Y)\rvert - 1} \le \lvert Y\rvert$ |
| `Papers/arxiv_2610_11596/Bicentral.lean` | 488 | Section 3 (`Theorem 3.8`, `Corollary 3.9`) |
| `Papers/arxiv_2610_11596/Extremal.lean` | 1,372 | Section 3 (`Theorem 3.10`, `Corollary 3.11`, `Theorem 3.12` + odd-branch counterexamples & adjusted formulation, `Theorem 3.13`, and concrete $n = 4, 5$ witnesses) |
| `Papers/arxiv_2610_11596/Conjectures.lean` | 1,419 | Section 1 (`Problem 1.3`) and Section 4 (`Conjecture 4.1`, `Conjecture 4.2`, `Problem 4.3`, proved partial results, and four-point analysis) |
| `Papers/arxiv_2610_11596/CompleteSelfCentralRefutation.lean` | 273 | Section 4 (`Conjecture 4.1`): explicit 64-point XOR metric counterexample (`xor64MetricSpace`) disproving `CompleteSelfCentralConjecture` |

## Source Correspondence

| Source Item (`arXiv:2610.11596v1`) | Lean Declaration(s) (`namespace Papers.arxiv_2610_11596`) |
|:--- |:--- |
| Definition 1.1 | `centerOfDistances`, `mem_centerOfDistances_iff` |
| Definition 1.2 | `centralGraph`, `centralGraph_adj`, `IsKCentral`, `IsBicentral` |
| Problem 1.3 | `minCentralGraphEdgeCount`, `exists_metricSpace_ncard_edgeSet_eq_minCentralGraphEdgeCount` |
| Definition 2.2 | `distanceSet`, `mem_distanceSet_iff` |
| Remark 2.5 | `eq_top_iff_compl_eq_bot`, `eq_bot_iff_compl_eq_top` |
| Definition 2.7 | `copiesGraph`, `copiesGraphSigmaIso`, `copiesGraphSuccIso` |
| Proposition 2.8 | `connectedComponent_decomposition`, `ncard_edgeSet_eq_sum_connectedComponents` |
| Proposition 2.10 | `isTree_tfae_of_connected`, `isTree_tfae_of_connected_fintype` |
| Theorem 2.11 | `exists_spanning_tree_of_connected` |
| Definition 2.12 | `isStar_iff_exists_eq_starGraph`, `isStar_iff_exists_center_all_adj_no_noncenter_adj` |
| Definition 2.13 | `IsCompleteKPartite`, `exists_isCompleteKPartite_iff` |
| Definition 2.14 | `diametricalGraph`, `diametricalGraph_adj` |
| Theorem 2.15 | `isCompleteMultipartite_diametricalGraph`, `exists_isCompleteKPartite_diametricalGraph`, `diam_univ_mem_centerOfDistances`, `diametricalGraph_le_centralGraph`, `connected_diametricalGraph` |
| Remark 2.16 | `IsIntrinsicDiametricalGraph`, `isIntrinsicDiametricalGraph_cycleGraph_four`, `not_connected_diametricalGraph_threePointReal`, `not_isIntrinsicDiametricalGraph_pathGraph_three` |
| Lemma 3.1 | `zero_mem_centerOfDistances`, `singleton_zero_subset_centerOfDistances` |
| Proposition 3.2 | `centralGraph_eq_bot_tfae_of_nonempty`, `centralGraph_eq_bot_tfae`, `centralGraph_eq_bot_tfae_fintype`, `one_le_ncard_neighborSet_centralGraph_of_ne_bot` |
| Figure 1 & Example 3.3 | `fig1Graph1`–`fig1Graph4`, `fig1_classification`, `three_point_centralGraph_iso_pathGraph_or_cycleGraph` |
| Proposition 3.4 | `centralGraph_eq_top_iff` |
| Corollary 3.5 | `centralGraph_eq_top_tfae_of_finite_distanceSet`, `centralGraph_eq_top_tfae_of_finite` |
| Figure 2 & Example 3.6 | `Fig2Space`, `centralGraph_fig2Space_eq_top`, `isKCentral_fig2Space_four`, `enatCard_fig2Space_le_of_isKCentral_four`, `card_fig2Space_le_of_isKCentral_four` |
| Example 3.7 | `two_pow_ncard_centerOfDistances_sub_one_le_card`, `distanceSet_eq_centerOfDistances_of_card_eq_two_pow`, `centralGraph_eq_top_of_card_eq_two_pow`, `ncard_distanceSet_eq_of_card_eq_two_pow` |
| Theorem 3.8 | `bicentral_characterization_tfae`, `bicentral_characterization_tfae_degree`, `exists_metricSpace_eq_diametricalGraph_eq_centralGraph_of_one_le_ncard_neighborSet` |
| Corollary 3.9 | `exists_metricSpace_centralGraph_eq_ne_bot_iff_isBicentral` |
| Theorem 3.10 | `ceil_half_card_le_ncard_edgeSet_centralGraph`, `ceil_half_le_ncard_edgeSet_centralGraph`, `exists_metricSpace_card_and_ncard_edgeSet_eq_ceil_half` |
| Corollary 3.11 | `ceil_half_card_le_ncard_edgeSet_of_isBicentral`, `exists_isBicentral_card_and_ncard_edgeSet_eq_ceil_half` |
| Theorem 3.12 | `ncard_edgeSet_centralGraph_eq_iff_iso_copiesGraph_pathGraph_two` (even), `not_iso_pathGraph_three_sum_copiesGraph_one_threePointReal` (odd printed counterexample), `ncard_edgeSet_centralGraph_eq_iff_iso_pathGraph_three_sum_copiesGraph` (odd adjusted formulation) |
| Theorem 3.13 | `card_sub_one_le_ncard_edgeSet_centralGraph_ultrametric`, `ncard_edgeSet_centralGraph_eq_card_sub_one_iff_isStar`, `ultrametric_centralGraph_size_ge_and_eq_iff_isStar` |
| Conjecture 4.1 | `CompleteSelfCentralConjectureFor`, `CompleteSelfCentralConjecture`, `even_card_of_isKCentral_card`, `completeSelfCentralConjectureFor_of_card_le_five`, `admitsCompleteKCentralOfOrder_sixtyFour`, `not_completeSelfCentralConjectureFor_fin_sixtyFour`, `not_completeSelfCentralConjecture` |
| Conjecture 4.2 | `IsBipartiteDiametricalStarUnion`, `UltrametricThreeCentralMinConjectureFor`, `UltrametricThreeCentralMinConjecture`, `not_ultrametricThreeCentralMinConjecture`, `UltrametricThreeCentralMinAmongUltrametricConjecture` |
| Problem 4.3 | `minCardKCentral`, `le_minCardKCentral`, `minCardKCentral_le_two_pow`, `minCardKCentral_one`–`minCardKCentral_four`, `two_pow_sub_one_le_card_of_isKCentral_ultrametric`, `BinaryCubeUltrametric` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2610_11596
lake exe axioms --module Papers.arxiv_2610_11596
```
