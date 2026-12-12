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
| Definition 1.1 and Section 3, WSK moves | `wskKernel`, `kempeSwapEquiv`, `wskColorPairKernel_eq_kempeFlipKernel`, `colorwiseDownUpKernel_eq_wskKernel` |
| Definitions 1.2 and 1.4 | `ACTE`, `ACSE` |
| Theorem 1.3 | `wsk_modifiedLogSobolev_of_tensorization`, `wsk_mixingTime_le` |
| Theorem 1.5 | `acse_induced_implies_acte`, `localizationConstant_eq` |
| Theorem 1.8 | `wsk_mixingTime_chordal` |
| Corollaries 1.9 and 1.10 | `wsk_mixingTime_tree`, `wsk_mixingTime_tree_edge` |
| Theorem 1.12 | `wsk_mixingTime_outerplanar` |
| Theorem 1.13 | `wsk_path_mixingTime_log_lower` |
| Section 2.1, outerplanar graph decomposition | `outerplanar_structural_decomposition_sequence`, `OuterplanarExtension.exists_piece` |
| Section 2.3, entropy and variance identities | `law_total_entropy`, `law_total_variance` |
| Section 2.4, entropy conservation for finite down-up chains | `posteriorDownUp_modifiedLogSobolev` |
| Lemmas 4.1, 4.2 and 4.8, chordal entropy inequalities | `acte_chordal`, `acse_chordal`, `acse_pinned_chordal` |
| Lemmas 4.3 and 4.4, sharp singleton and complement bounds | `acse_singleton_coloring_sharp`, `wrongColorRelativeEntropy_le` |
| Lemma 4.5, outerplanar tensorization | `acte_outerplanar` |
| Lemmas 4.6, 4.7 and 4.11, pinned cycle entropy inequalities | `acse_pinnedCycle_of_iso`, `refined_entropy_pinnedCycle_of_iso`, `acte_pinned_cycle_of_iso` |
| Claims 4.9 and 4.10, cycle-to-path comparison | `klFun_dilution`, `cycleMeanComparisonWeight_bound` |
| Section 5, path statistic and its one-step mean | `expectation_uniform_pathEdgeColorFrequency`, `pathEdgeColorFrequency_pathAlternatingColoring`, `expectation_wskColorPairKernel_edgeColorPair` |
| Section 5, dyadic bias in Equation (44) | `choose_two_dyadic_gap`, `wskColorPairHistory_pathFrequency_dyadic`, `wskColorPairHistory_pathFrequency_gap` |
| Lemma 5.1, distinguishing statistics | `totalVariation_lower_bound`, `totalVariation_lower_bound_of_conditional_gaps` |
| Lemmas 5.2 and 5.3, path concentration | `variance_wskColorPairHistory_pathEdgeColorFrequency`, `variance_uniform_pathEdgeColorFrequency` |

## Formalization Notes

The WSK transition is a probability mass function on proper colorings. The Kempe-component choices are independent fair bits. Each assignment of those bits corresponds to exactly one proper coloring consistent with the revealed classes. The proof of Theorem 1.5 counts the unrevealed pairs and uses a coloring equivalence for each pinned induced subgraph.

The outerplanar proofs use PaperLib's forbidden-minor characterization. The decomposition uses noncrossing Hamiltonian orderings in place of the cited weak-dual fact; the exact vertex, edge, and cycle attachments follow from the resulting strict sequence.

The mixing-time upper bounds give explicit integer ceilings at total variation threshold `1/4`. They use `max 1 n` to cover the empty graph. The path lower bound uses a base-16 integer logarithm to choose a time at which the distinguishing statistic still separates the two laws. The modified log-Sobolev inequality uses strictly positive test functions, as required by the logarithm in the Dirichlet form.

For positive `r`, Lemma 5.1 needs a nonzero mean gap or positive total variance. Both vanish for identical point masses. The printed hypothesis then holds for positive `r`, while the claimed positive lower bound fails. Lean checks this example in `totalVariation_lower_bound_degenerate_counterexample`. The repaired two-law form, `totalVariation_lower_bound`, adds this nondegeneracy hypothesis and holds whenever the mean gap is nonzero. The proof of Theorem 1.13, `totalVariation_wskPath_lower`, does not use it. It applies `totalVariation_lower_bound_of_conditional_gaps` to the paper's distinguishing event, which bounds a mixture of conditional laws using a strict mean gap `δ > 0`.
