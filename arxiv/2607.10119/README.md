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
| Section 2.3, entropy and variance identities | `law_total_entropy`, `law_total_variance` |
| Section 4.1, simplicial-vertex induction ingredients | `uniformOfFintype_map_deleteVertexColoring`, `colorClass_entropy_delete_vertex`, `acse_singleton_coloring` |
| Section 4.2, entropy of extension by one in Equation (18) | `entropy_extend_one` |
| Section 5, path statistic and its one-step mean | `expectation_uniform_pathEdgeColorFrequency`, `pathEdgeColorFrequency_pathAlternatingColoring`, `expectation_wskColorPairKernel_edgeColorPair` |
| Section 5, dyadic bias in Equation (44) | `wskColorPairHistory_pathFrequency_dyadic`, `wskColorPairHistory_pathFrequency_gap` |
| Section 5, Lemma 5.1 and lower-bound ingredients | `totalVariation_lower_bound`, `choose_two_dyadic_gap`, `totalVariation_lower_bound_of_conditional_gaps` |

## Formalization Notes

The package covers the two general mixing criteria in Theorems 1.3 and 1.5. A one-vertex, three-color example with distinct proper colorings verifies the induced-subgraph hypotheses in `singletonThreeColorACTE`. The chordal and outerplanar mixing results and the path mixing-time lower bound still need formalization.

The singleton ACSE proof gives the weaker constant `1 / (q - 2)` used in Section 4.1. The sharper constant in Lemma 4.3 still needs formalization.

The WSK transition is a probability mass function on proper colorings. The Kempe-component choices are independent fair bits. Each assignment of those bits corresponds to exactly one proper coloring consistent with the revealed classes. The proof of Theorem 1.5 counts the unrevealed pairs and uses a coloring equivalence for each pinned induced subgraph.

The mixing-time statement gives an explicit integer ceiling at total variation threshold `1/4`. It uses `max 1 n` in the bound to cover the empty graph. The modified log-Sobolev inequality uses strictly positive test functions, as required by the logarithm in the Dirichlet form.

For positive `r`, Lemma 5.1 needs a nonzero mean gap or positive total variance. Both vanish for identical point masses. The printed hypothesis then holds for positive `r`, while the claimed positive lower bound fails. Lean checks this example in `totalVariation_lower_bound_degenerate_counterexample`. The repaired form applies to the paper's distinguishing event, which has a strict mean gap.
