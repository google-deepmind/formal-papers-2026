# Formalization of `arxiv:2612.31391`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jasem Hamoud, *Sharp Bounds for the Reduced Sigma Index of Trees*,
`arXiv:2612.31391v1`. For a tree `T` the Sigma index is `σ(T) = ∑_{uv ∈ E} (d(u) - d(v))²` and
the reduced Sigma index is `σ_red(T) = ∑_{uv ∈ E} [(d(u) - 1)² + (d(v) - 1)²]`. The paper proves
the identities linking `σ`, `σ_red` and the Zagreb and forgotten indices (Lemma 2.1), the exact
range of `σ_red` over trees of a given order (Theorem 3.1) and of a given order and maximum
degree (Theorem 3.2), the bounds `σ ≤ σ_red` (Proposition 4.1) and
`max{2, Δ} ≤ n₁ ≤ σ(T) ≤ (n - 1)(n - 2)²` (Theorem 4.2), the lower bound
`σ(T) ≥ Δ²(Δ - 1)² / (n - 1)` with the star and the spider `S_{2,2,2}` as the only extremal
trees (Theorem 4.3), and formulas for `σ` and `σ_red` of caterpillars (Proposition 5.1,
Corollary 5.2). Every numbered result of Sections 1–5 is formalized, with all equality
characterizations. Section 6 (computer verification) is not formalized.

## Source & Attribution

- **Title**: *Sharp Bounds for the Reduced Sigma Index of Trees*
- **Author(s)**: Jasem Hamoud
- **Copyright**: Copyright © 2026 Jasem Hamoud (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2612.31391 (`arXiv:2612.31391v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Lean 4 formalization license:** Apache-2.0.

## Main Results

| Source Result | Lean Declaration |
| :--- | :--- |
| Lemma 2.1 (Eqs. (4)–(6)) | `Papers.arxiv_2612_31391.lemma_2_1` |
| Lemma 2.2 | `Papers.arxiv_2612_31391.lemma_2_2_int`, `Papers.arxiv_2612_31391.lemma_2_2_rpow` |
| Lemma 2.3 | `Papers.arxiv_2612_31391.lemma_2_3` |
| Theorem 3.1 (Eq. (9)) | `Papers.arxiv_2612_31391.theorem_3_1` |
| Theorem 3.2 (Eq. (11)) | `Papers.arxiv_2612_31391.theorem_3_2` |
| Proposition 4.1 | `Papers.arxiv_2612_31391.proposition_4_1` |
| Theorem 4.2 (Eq. (12)) | `Papers.arxiv_2612_31391.theorem_4_2` |
| Theorem 4.3 (Eq. (13)) | `Papers.arxiv_2612_31391.theorem_4_3`, `Papers.arxiv_2612_31391.theorem_4_3_int` |
| Proposition 5.1 (Eqs. (15), (16)) | `Papers.arxiv_2612_31391.proposition_5_1` |
| Corollary 5.2 (Eqs. (17), (18)) | `Papers.arxiv_2612_31391.corollary_5_2` |

## Section Map

| Module | Content |
| :--- | :--- |
| `Papers/arxiv_2612_31391/Defs.lean` | Eqs. (1)–(3) (`irr`, `sigma`, `sigmaRed`), the indices `F`, `M₁`, `M₂` of Section 2, the number of leaves `n₁`, paths, stars, spiders `S_{k₁,…,k_r}`, double stars, caterpillars and the spine of Section 5 |
| `Papers/arxiv_2612_31391/Identities.lean` | Section 2: Eq. (7), Lemma 2.1 (Eqs. (4)–(6)), Eq. (8), the remark after Lemma 2.1, Lemma 2.2 |
| `Papers/arxiv_2612_31391/Rooted.lean` | Proof infrastructure: parents and branches of a rooted tree; every edge is `w — parent(w)` for exactly one non-root `w` |
| `Papers/arxiv_2612_31391/Structure.lean` | Lemma 2.3; `n₁ = 2 + ∑_v max(d(v) - 2, 0)`; characterizations of paths and stars by degrees |
| `Papers/arxiv_2612_31391/Spider.lean` | Spiders: a tree with at most one vertex of degree above two is a path or a spider; `σ` is an isomorphism invariant; the spider `S_{2,2,2}` of Figure 1 |
| `Papers/arxiv_2612_31391/Reduced.lean` | Section 3: Theorems 3.1 and 3.2 and the remark after Theorem 3.2 |
| `Papers/arxiv_2612_31391/Sigma.lean` | Section 4: Proposition 4.1 and Theorem 4.2 |
| `Papers/arxiv_2612_31391/SigmaDelta.lean` | Section 4: Theorem 4.3 (Eqs. (13), (14)) |
| `Papers/arxiv_2612_31391/Caterpillar.lean` | Section 5: the spine of a caterpillar, Proposition 5.1, Corollary 5.2 |
| `Papers/arxiv_2612_31391/Examples.lean` | Non-vacuity witnesses (`P₄`, the star `S_4`, the spider `S_{2,2,2}`, the caterpillar `T_{2,1} = P₄`) |

## Paper-to-Lean Correspondence

All declarations are in namespace `Papers.arxiv_2612_31391`. Equation numbers are those of the
compiled paper.

| Paper item | Lean declaration | Faithful? / Notes |
| :--- | :--- | :--- |
| Section 1, graphs `G = (V, E)`, `n`, `m`, `d_G(u)`, trees | `SimpleGraph V` with `[Fintype V]`, `Fintype.card V`, `#G.edgeFinset`, `G.degree`, `SimpleGraph.IsTree` | Yes; all indices are integer-valued (`ℤ`). |
| Section 1, degree sequences and graphical sequences | — | Not formalized (background terminology; "determined by the degree sequence" is `sigmaRed_eq_of_degree_eq`). |
| Eq. (1), the Albertson index | `irr` | Yes (definition only; the paper proves nothing about it). |
| Eq. (2), the Sigma index | `sigma` | Yes, a sum over `G.edgeFinset` of the symmetric edge function. |
| Eq. (3), the reduced Sigma index | `sigmaRed` | Yes. |
| Section 1, caterpillars | `IsCaterpillar` | Yes: a tree whose vertices of degree at least two induce a path (see Notes). |
| Section 2, `F(G)`, `M₁(G)`, `M₂(G)` | `forgotten`, `zagreb₁`, `zagreb₂` | Yes. |
| Lemma 2.1, Eq. (4) | `sigma_eq` (in `lemma_2_1`) | Yes, for every finite simple graph. |
| Lemma 2.1, Eq. (5) | `sigmaRed_eq` (in `lemma_2_1`) | Yes, both equalities. |
| Lemma 2.1, Eq. (6) | `sigmaRed_sub_sigma` (in `lemma_2_1`) | Yes, both equalities. |
| Proof of Lemma 2.1, Eq. (7) | `sum_edges_add_eq` | Yes, for every `g : ℤ → ℤ`. |
| Proof of Lemma 2.1, Eq. (8) | `eq_8` | Yes. |
| Remark after Lemma 2.1: `σ_red` is determined by the degree sequence | `sigmaRed_eq_of_degree_eq` | Yes: a degree-preserving bijection preserves `σ_red`. |
| Remark after Lemma 2.1: `σ_red = n r (r - 1)² > 0` for `r`-regular graphs, `r ≥ 2` | `sigmaRed_of_isRegular` | Yes (positivity for a nonempty vertex set). |
| Lemma 2.2, first part | `lemma_2_2_int` | Yes, for every integer `d ≥ 1`, with the equality case `d ∈ {1, 2}`. |
| Lemma 2.2, second part | `lemma_2_2_rpow` (`sum_rpow_le_pow_sum` for any finite index set) | Yes: `e : Fin k → ℝ` nonnegative with `s > 0`, real `p > 1` (`Real.rpow`), equality iff exactly one `e_i ≠ 0`. |
| Lemma 2.3 | `lemma_2_3` | Yes; "induce a connected subtree" is proved as `(T.induce {v | 2 ≤ d(v)}).IsTree`. |
| Section 2, spiders and double stars | `spiderGraph`, `IsSpider`, `IsDoubleStar` | Yes: `IsSpider G` means `G ≅ S_{k₁,…,k_r}` with `r ≥ 3` and all `k_i ≥ 1`. |
| Theorem 3.1 (Eq. (9)) | `theorem_3_1` | Yes, for trees of order `n ≥ 3`, both bounds and both equality cases (path `P_n`: `IsPathGraph`; star `S_n`: `IsStarGraph`). |
| Proof of Theorem 3.1, Eq. (10) | `sigmaRed_upper`, `sum_cube_add_sq_le` | Yes (via superadditivity of `x³ + x²`, see Notes). |
| Theorem 3.2 (Eq. (11)) | `theorem_3_2` | Yes: both bounds; left equality iff at most one vertex has degree `> 2`, iff `T` is a path or a spider; right equality iff at most two vertices have degree `> 1`, iff `T` is a star or a double star. |
| Remark after Theorem 3.2: the two bounds coincide exactly when `Δ = n - 1` | `theorem_3_2_bounds_eq_iff`, `theorem_3_2_bounds_pathGraph_four` | Corrected: they coincide iff `Δ = n - 1` or `Δ = n - 2` (see Notes). |
| Proposition 4.1 | `proposition_4_1` | Yes, for trees of order `n ≥ 2`. |
| Theorem 4.2 (Eq. (12)) | `theorem_4_2` | Yes, `max{2, Δ} ≤ n₁ ≤ σ(T) ≤ (n - 1)(n - 2)²` and both equality cases. |
| Theorem 4.3 (Eq. (13)) | `theorem_4_3`, `theorem_4_3_int` | Yes: the real inequality with `n - 1 > 0`, and the equivalent inequality `Δ²(Δ - 1)² ≤ (n - 1) σ(T)` over `ℤ`; equality iff `IsStarGraph T` or `T ≅ S_{2,2,2}`. |
| Proof of Theorem 4.3, Eq. (14) | `branch_bound`, `sum_branch_ge`, `sigma_bound_root` | Yes; the second Cauchy–Schwarz step is replaced by a tangent-line bound (see Notes). |
| Figure 1 and the text before it: `S_{2,2,2}` has order 7, `Δ = 3`, `σ = 6 = 3² · 2² / 6` | `card_spider222`, `maxDegree_spider222`, `sigma_spider222`, `isTree_spider222`, `theorem_4_3_eq_spider222` | Yes. |
| Section 5, setting: a caterpillar of order `n ≥ 3` that is not a star has a spine `v₁ ⋯ v_k`, `k ≥ 2`, and every leaf is adjacent to a spine vertex | `IsSpine`, `exists_spine`, `exists_adj_spine`, `isCaterpillar_of_isSpine` | Yes; `v : Fin k → V` is 0-based (`v₁ = v 0`). |
| Proposition 5.1 (Eqs. (15), (16)) | `proposition_5_1` | Yes, with `d : ℕ → ℤ`, `d i = d_T(v_i)` for `1 ≤ i ≤ k`, so the sums keep the paper's index ranges. |
| Corollary 5.2 (Eqs. (17), (18)) | `corollary_5_2` | Yes: for a caterpillar with spine `v₁ ⋯ v_k`, `k ≥ 2`, and exactly `p` pendant leaves at every spine vertex, `n = k(p + 1)` and Eqs. (17), (18); the hypothesis `p ≥ 1` is not needed (see Notes). |
| Section 6, Table 1 (exhaustive computation for `3 ≤ n ≤ 16`) | — | Not formalized (computer verification; the minimum and maximum columns are the bounds of Theorems 3.1 and 4.2). |
| Section "Conclusion", open problems | — | Not formalized (no claims). |
| Non-vacuity | `pathGraph_four_isTree`, `theorem_4_3_eq_starGraph`, `theorem_4_3_eq_spider222`, `isSpine_pathGraph_four`, `isCaterpillar_pathGraph_four`, `leaves_pathGraph_four`, `corollary_5_2_pathGraph_four` | `P₄` is a tree of order `4 ≥ 3` (hypotheses of Theorems 3.1–4.3 and Proposition 4.1); the star `S_4` and `S_{2,2,2}` attain equality in Eq. (13); `P₄` is the caterpillar `T_{2,1}` with spine `1 2`, and Corollary 5.2 gives `n = 4`, `σ = 2`, `σ_red = 4`. |

## Formalization Notes

- **Carriers.** Graphs are `SimpleGraph V` on a finite type `V` with decidable adjacency; trees
  are `SimpleGraph.IsTree`, paths are graphs isomorphic to `pathGraph n`, stars are
  `starGraph c` (Mathlib), and `S_{k₁,…,k_r}` is the concrete graph `spiderGraph k` on
  `Option (Σ i, Fin (k i))` (centre `none`). Lemma 2.1 and the remark after it hold for every
  finite simple graph (connectedness is not needed).
- **Caterpillars and spines.** `IsCaterpillar T` says that `T` is a tree and the vertices of
  degree at least two induce a graph isomorphic to a path `pathGraph k` (this is the paper's
  "deleting all pendant vertices results in a path"; for `n ≤ 2` the induced graph is empty,
  i.e. `pathGraph 0`). `IsSpine T v` says that `v : Fin k → V` is injective, its range is the set
  of vertices of degree at least two, and `v i ~ v j` iff `|i - j| = 1`. `exists_spine` proves
  that every caterpillar that is not a star has a spine with `k ≥ 2`, which is the setting of
  Section 5.
- **The caterpillar `T_{k,p}`.** Corollary 5.2 is stated for every caterpillar with a spine of
  `k ≥ 2` vertices each adjacent to exactly `p` leaves, without constructing `T_{k,p}`; the order
  `n = k(p + 1)` is proved, not assumed. The paper's hypothesis `p ≥ 1` is dropped: it follows
  from the other hypotheses, since an end of the spine has degree at least two but only one
  spine neighbour. `tkpDeg k p i` (`p + 1` at the ends, `p + 2` inside) is a helper for the spine
  degrees.
- **Theorem 4.3.** The bound is stated over `ℝ` exactly as in Eq. (13) (with `n ≥ 3`, so the
  denominator `n - 1` is positive) and, equivalently, over `ℤ` with the denominator cleared
  (`theorem_4_3_int`). The proof follows the paper: for a vertex `ρ` of maximum degree and each
  neighbour `u`, a deepest vertex of the branch at `u` is a leaf, and Cauchy–Schwarz along the
  path to it gives `|B_u| · A_u ≥ (Δ - 1)²`, where `A_u` is the part of `σ(T)` carried by the
  branch. The second step of Eq. (14), `∑_i 1/k_i ≥ Δ² / ∑_i k_i`, is carried out with the
  equivalent tangent-line bound `(n - 1)² A_u ≥ (Δ - 1)² (2 (n - 1) Δ - Δ² |B_u|)`, summed over
  the `Δ` branches; the equality analysis is the paper's (equal branch sizes, branches are
  paths, `Δ = 3` and legs of length two for `S_{2,2,2}`).
- **Lemma 2.2 in Section 3.** In the proofs of Theorems 3.1 and 3.2 the paper applies the second
  part of Lemma 2.2 with `p = 3` and `p = 2` to the integers `e_v = d(v) - 1`. The Lean proofs
  use the same statement in its integer form, the superadditivity of `x ↦ x³ + x²` on `ℕ`
  (`sum_cube_add_sq_le`) with its equality case (`sum_cube_add_sq_eq_iff`); the real-exponent
  statement is proved separately as `lemma_2_2_rpow`.
- **Equality characterizations of Theorem 3.2.** Each equality case is stated in the paper's two
  steps ("if and only if `T` has at most one vertex of degree greater than two, that is, if and
  only if `T` is a path or a spider"), as two equivalences.
- **Source discrepancy (remark after Theorem 3.2).** The paper states that the two bounds of
  Eq. (11) "coincide exactly when `Δ = n - 1`". With `s = n - 1 - Δ`, the bounds differ by
  `s³ + s² - 2s = s(s - 1)(s + 2)`, so they coincide iff `Δ = n - 1` or `Δ = n - 2`
  (`theorem_3_2_bounds_eq_iff`). For example the path `P₄` has `Δ = 2 = n - 2` and both bounds
  equal `σ_red(P₄) = 4` (`theorem_3_2_bounds_pathGraph_four`). This affects only the remark, not
  Theorem 3.2.
- **Not formalized.** Section 6 and Table 1 (exhaustive computer verification over all trees of
  order at most sixteen), the background on degree sequences in Section 1, and the open
  problems of the Conclusion.
- **Axioms.** No `sorry`, no `native_decide`; only the standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`). Small explicit graphs are evaluated with `decide`.
