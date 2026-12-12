# Approximate Colorwise Tensorization of Entropy and Optimal Mixing of the Wang–Swendsen–Kotecký Dynamics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Authors** Chunyang Wang, Yuichi Yoshida, and Zihan Zhang.
- **Source** [arXiv:2607.10119v1](https://arxiv.org/abs/2607.10119v1).
- **License** The manuscript uses the [arXiv non-exclusive distribution license](https://arxiv.org/licenses/nonexclusive-distrib/1.0/). Chunyang Wang contributes the AI-assisted Lean formalization under Apache-2.0 and the Google CLA.

## Results

Identifiers in the table are in the namespace `Papers.arxiv_2607_10119`.

| Source | Lean declarations |
| --- | --- |
| Definition 1.1, WSK moves | `wskKernel`, `kempeSwapEquiv`, `wskColorPairKernel_eq_kempeFlipKernel` |
| Definitions 1.2 and 1.4 | `ACTE`, `ACSE` |
| Theorem 1.3 | `wsk_modifiedLogSobolev_of_tensorization`, `wsk_strictMixingTime_le` |
| Theorem 1.5 | `acse_induced_implies_acte`, `localizationConstant_eq` |
| Theorem 1.8 | `wsk_strictMixingTime_chordal` |
| Corollaries 1.9 and 1.10 | `wsk_strictMixingTime_tree`, `wsk_strictMixingTime_tree_edge` |
| Theorem 1.12 | `wsk_strictMixingTime_outerplanar` |
| Theorem 1.13 | `wsk_path_strictMixingTime_log_lower` |
| Fact 2.1, chordal graphs | `SimpleGraph.IsChordal.induce`, `SimpleGraph.IsChordal.exists_isSimplicial`, `exists_simplicial_outside_clique` |
| Fact 2.2, line graphs of trees | `SimpleGraph.IsTree.isChordal_lineGraph`, `SimpleGraph.IsTree.cliqueNum_lineGraph` |
| Corollary 2.4, outerplanar decomposition | `outerplanar_structural_decomposition_subgraphs` |
| Section 2.3, entropy and variance identities | `law_total_entropy`, `law_total_variance` |
| Lemma 2.10, entropy conservation with finite observations | `posteriorDownUp_modifiedLogSobolev` |
| Lemma 3.2, ordered colorwise localization at time `q - 2` | `orderedColorwiseDownUpKernel_eq_wskKernel` |
| Lemmas 4.1 and 4.2, chordal entropy inequalities | `acte_chordal_of_cliqueNum_le`, `acse_chordal_of_cliqueNum_le` |
| Lemma 4.8, pinned chordal graphs | `acse_pinned_chordal_of_cliqueNum_le` |
| Lemmas 4.3 and 4.4, sharp singleton and complement bounds | `acse_singleton_coloring_sharp_of_card`, `wrongColorRelativeEntropy_le` |
| Lemma 4.5, outerplanar tensorization | `acte_outerplanar` |
| Lemmas 4.6, 4.7 and 4.11, pinned cycle entropy inequalities | `acse_pinnedCycle_of_iso`, `entropy_le_refined_pinnedCycle_of_iso`, `acte_pinned_cycle_of_iso` |
| Claims 4.9 and 4.10, cycle-to-path comparison | `klFun_dilution`, `cycleMeanComparisonWeight_bound` |
| Section 5, path statistic and its one-step mean | `expectation_uniform_pathEdgeColorFrequency`, `pathEdgeColorFrequency_pathAlternatingColoring`, `expectation_wskColorPairKernel_edgeColorPair` |
| Section 5, dyadic bias in Equation (44) | `choose_two_dyadic_gap`, `wskColorPairHistory_pathFrequency_dyadic`, `wskColorPairHistory_pathFrequency_gap` |
| Lemma 5.1, distinguishing statistics | `totalVariation_lower_bound` (repaired), `totalVariation_lower_bound_of_conditional_gaps` (used for Theorem 1.13) |
| Lemmas 5.2 and 5.3, path concentration | `variance_wskColorPairHistory_pathEdgeColorFrequency`, `variance_uniform_pathEdgeColorFrequency` |

## Formalization Notes

The statement audit used the numbered environments from the compiled arXiv v1 TeX. The source and compilation artifacts were staged locally. The table maps the active theorems, lemmas, corollaries, and claims to their Lean counterparts.

The WSK transition independently flips the Kempe components with fair bits. Lemma 3.2 samples a uniform order of the colors and conditions on the classes in the first `q - 2` positions. The distribution of the remaining pair is uniform, and the observed classes determine the uniform posterior on compatible colorings.

Corollary 2.4 now states the unions and intersections as identities of subgraphs. The proof constructs the decomposition from noncrossing Hamiltonian orderings. Fact 2.3, the weak-dual tree fact, is covered by the source citation. Lemma 2.10 is formalized for finite observations, which covers the color reveals in the WSK construction. In Theorem 1.3 and Lemma 2.10, the real-valued modified log-Sobolev inequality uses strictly positive test functions so that every logarithm in the Dirichlet form is defined.

The mixing-time declarations in the table use the strict total variation threshold from Section 2.3. The upper bounds use explicit integer ceilings and `max 1 n` to cover the empty graph. The two-color chordal case reaches stationarity within one update. Theorem 1.13 uses paths with `n + 2` vertices and a base-16 integer logarithm to select a time at which total variation is at least one half.

Claim 4.10 bounds the comparison weight for a color class realized by a proper pinned cycle coloring. The Lean definition counts edges incident to that class. The count starts with two edges per vertex and omits the pinned edge when the class contains one of its endpoints.

The printed Lemma 5.1 requires `r ≥ 0`. For positive `r` it also requires a nonzero mean gap or positive total variance. Lean checks the degeneracy with identical point masses in `totalVariation_lower_bound_degenerate_counterexample`, and the sign error with identical nondegenerate laws in `totalVariation_lower_bound_negative_counterexample`. The proof of Theorem 1.13 uses `totalVariation_lower_bound_of_conditional_gaps` to apply the distinguishing event with a strict mean gap.
