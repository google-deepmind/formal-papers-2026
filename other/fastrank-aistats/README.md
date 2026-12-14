# Formalization of `fastrank-aistats`

> This formalization is of the published version of the paper — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *FastRank: Fast Tensor Rank Approximation Based on Spectral Energy*
- **Author(s)**: Konstantinos Bougiatiotis, Georgios Paliouras
- **Venue**: Proceedings of Machine Learning Research (PMLR), Vol. 300, pp. 1873–1881 (AISTATS 2026)
- **Canonical URL**: <https://proceedings.mlr.press/v300/bougiatiotis26a.html> (OpenReview: <https://openreview.net/forum?id=KJSycglzzT>)
- **Copyright**: Copyright © Konstantinos Bougiatiotis, Georgios Paliouras (retained under CC BY 4.0).
- **Source**: `fastrank-aistats` (local `.source/sample_paper.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>) — Lean 4 formalization licensed under Apache-2.0.
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are a Lean 4 mathematical formalization adapted from the source paper (with author participation noted in [`formalization.yaml`](formalization.yaml)).

## Main Results

| Source Result | Lean Declaration |
| :--- | :--- |
| Background / Problem (3-D CP rank) | `Papers.fastrank_aistats.cpRank3D`, `Papers.fastrank_aistats.cpRank3D_eq_cpRank` |
| Eq. (5), (9)–(10) (3-D sum-reduction & factor form) | `Papers.fastrank_aistats.sumReduce3D`, `Papers.fastrank_aistats.sumReduce3D_eq_sum_smul_vecMulVec` |
| Claim 1 & Claim 2 (3-D rank bound `rank(M) ≤ R_T`) | `Papers.fastrank_aistats.rank_sumReduce3D_le_cpRank3D`, `Papers.fastrank_aistats.rank_sumReduce3D_le_of_isCPDecomp3D` |
| Appendix Sec. B.1 (strict inequality witnesses) | `Papers.fastrank_aistats.exists_rank_sumReduce3D_eq_cpRank3D`, `Papers.fastrank_aistats.exists_rank_sumReduce3D_lt_of_zero_weight`, `Papers.fastrank_aistats.exists_rank_sumReduce3D_lt_of_linear_dep` |
| Claim 3 (N-D extension `rank(M) ≤ R_T`) | `Papers.fastrank_aistats.sumReduceToTwoModes`, `Papers.fastrank_aistats.rank_sumReduceToTwoModes_le_cpRank` |
| Sec. 3 & Algo. 1–2 (CSE & noiseless exact recovery) | `Papers.fastrank_aistats.cumulativeSpectralEnergy`, `Papers.fastrank_aistats.cumulativeSpectralEnergy_eq_one_iff`, `Papers.fastrank_aistats.noiselessCSERank_eq_rank` |
| Appendix Sec. C.3 (noisy sum-reduction vs. unfolding) | `Papers.fastrank_aistats.rank_sumReduce3D_add_le`, `Papers.fastrank_aistats.rank_modeUnfold_add_le` |

## Formalization Notes

- **Indexing conventions:** Source indices `1..I` are represented in Lean using 0-based `Fin I`. An order-`d` tensor of shape `n : Fin d → ℕ` is represented as `((k : Fin d) → Fin (n k)) → ℝ` matching `PaperLib.LinearAlgebra.TensorProduct.Rank` (`Matrix.cpRank`, `Matrix.IsCPDecomp`), while 3-D tensors are also given directly as `Fin I → Fin J → Fin K → ℝ` with an explicit rank equivalence `cpRank3D_eq_cpRank`.
- **Totalization guard on Cumulative Spectral Energy (CSE):** In Section 3 and Algorithms 1–2, $\sigma_{\mathrm{normal}} = \sigma^2 / \sum \sigma^2$ divides by the squared Frobenius norm $\|\mathbf{M}\|_F^2$. All CSE-reach-1 and noiseless recovery theorems are guarded with `M ≠ 0` (proving `0 < totalSpectralEnergy M` from `CompactSVD.sum_sq_eq_sum_sq_entries`), preventing division-by-zero collapse.
- **Boundary conditions in Algorithm 1–2:**
  - In Algorithm 1 (`|\mathrm{CSE}_i - \mathrm{CSE}_{i-1}| \leq 0.01`), if $\mathbf{M}$ has full rank $R_M = \min(I, J)$ and its smallest singular value accounts for more than $1\%$ of $\|\mathbf{M}\|_F^2$, no index $i \le \min(I, J)$ satisfies the plateau condition (witnessed on $\mathbf{M} = \mathbf{I}_2$ in `not_exists_fastRankElbow_id_fin_two`). In the low-rank regime $R_M < \min(I, J)$ with $t \le 1$, nonemptiness is guaranteed at $\le R_M + 1$ (`exists_fastRankElbow_of_rank_lt_min`).
  - In Algorithm 2 pseudocode, the loop guard is written `order(M) ≥ 2`, which would execute one reduction too many starting from a 2-D matrix; the accompanying prose specifies reducing until a 2-D matrix remains (`order(M) > 2`), which is how `sumReduceToTwoModes` and `fastRankEstimateND` are formalized.
