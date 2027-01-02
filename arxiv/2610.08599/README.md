# The Distance Laplacian and Distance Signless Laplacian Spectra of $\mathcal{C}$-Graphs (`arXiv:2610.08599`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the spectra, eigenvalue-free intervals, characteristic polynomials,
distinct-eigenvalue bounds, and Dilworth multiplicity relations for the distance Laplacian
$D^L(G)$ and distance signless Laplacian $D^Q(G)$ of $\mathcal{C}$-graphs $C(\alpha_1, \dots,
\alpha_m)$.

## Source & Attribution

- **Title**: *The Distance Laplacian and Distance Signless Laplacian Spectra of $\mathcal{C}$-Graphs*
- **Author(s)**: Santanu Mandal, Pallabi Manna
- **Copyright**: Copyright © 2026 Santanu Mandal, Pallabi Manna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.08599 (`arXiv:2610.08599v1`, submitted 2026-10-06, unversioned LaTeX source `ArXiv.tex`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Namespace & Isolation**: All declarations are placed strictly inside
  `namespace Papers.arxiv_2610_08599`.
- **Coverage**:
  - Sections 1–5 of `ArXiv.tex` are completely formalized,
    including all worked numerical and parametric examples (`C(4, 3, 2, 2)`, `C(3, 5)`,
    `C(5, 1, 1, 1)`, `C(5, 2, 3, 4, 2, 8)`, `C(1, 3, 1, 2)`, and the sharpness families
    `C(a, 1, ..., 1)`, `C(1, 2, ..., 2^{m-1})`, and `C(p, ..., p)`).
  - The cited **Lou–Lin Theorem** (`Theorem 5.2`) on distance eigenvalue multiplicities and the
    forbidden interval `(-2, -1)` for connected cographs is proved directly from cograph cotree
    induction and Sylvester inertia under standard Lean axioms (`DilworthAndConjecture.lean`).
  - **Open Conjecture** (`Conjecture 5.5`, `ArXiv.tex:534–536`): formalized as an explicit `Prop`
    definition `ConjDQDilworth` (`DilworthAndConjecture.lean`) rather than assumed, together with
    the equality-attainment theorem `ex_1_3_1_2_attains_conjDQDilworth` on `C(1, 3, 1, 2)`.
  - **Conjecture 5.5 Refutation** (`ConjectureRefutation.lean`): disproves `ConjDQDilworth` on the
    8-vertex threshold $\mathcal{C}$-graph $C(1, 1, 1, 1, 1, 1, 1, 1)$ (`not_conjDQDilworth`),
    where $\nabla(G) = 1$, $\mathcal{T}^Q(G) = \emptyset$, and $\theta = 8$ has multiplicity $\ge 2$.
  - **Source Discrepancies**: Three compiled statement discrepancies in `ArXiv.tex` (`Theorem 3.9` at
    `θ = 2n`, `Example 3.14` in Section 3.4 at `α₂ = 1`, and `Theorem 3.16`'s product
    indexing) are disproved on genuine connected $\mathcal{C}$-graphs and repaired sharply in
    `DistanceLaplacianPoly.lean`; see [Formalization Notes](#formalization-notes).

## Conditional Hypotheses

- **`Papers.arxiv_2610_08599.ConjDQDilworth`** (`Conjecture 5.5`, `ArXiv.tex:534–536`): The open
  Dilworth multiplicity conjecture for $D^Q(G)$ ($\mathrm{mult}_{D^Q(G)}(\theta) \le \nabla(G)$
  for every connected $\mathcal{C}$-graph $G$ and every $\theta \notin \mathcal{T}^Q(G)$) is
  formalized as an explicit `Prop` predicate in
  [DilworthAndConjecture.lean](Papers/arxiv_2610_08599/DilworthAndConjecture.lean) rather than
  assumed as an axiom; equality attainment on $C(1, 3, 1, 2)$ is proved unconditionally in
  `ex_1_3_1_2_attains_conjDQDilworth`.

## Canonical Carriers & Reused Mathematical Results

Statements are formulated directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` types and
theorems:

- **Graph structure & decompositions**: `SimpleGraph`, `SimpleGraph.join`, `SimpleGraph.IsCograph`,
  `SimpleGraph.IsCotree`, `SimpleGraph.NeighborDominates`, `SimpleGraph.diam`
  (`PaperLib.Combinatorics.StructuralDecomposition.Cograph`,
  `PaperLib.NumberTheory.PseudoCographsPolar.Cograph`,
  `PaperLib.Combinatorics.SpectralGraph.LaplacianZero`).
- **Graph matrices & spectra**: `SimpleGraph.lapMatrix`, `SimpleGraph.signlessLapMatrix`,
  `SimpleGraph.distanceMatrix`, `SimpleGraph.transmission`, `SimpleGraph.maxTransmission`,
  `SimpleGraph.distLapMatrix`, `SimpleGraph.distSignlessLapMatrix`,
  `SimpleGraph.distSignlessLapSpectralRadius`, `SimpleGraph.maxLapEigenvalue`
  (`PaperLib.Combinatorics.DistanceSpectrum.{NormalizedLaplacian,SignlessLaplacian}`,
  `PaperLib.Combinatorics.SpectralGraph.{SignlessLaplacian,LaplacianRayleigh,LaplacianMoments,ConnectivityBounds}`,
  `PaperLib.Combinatorics.SimpleGraph.DistinctEigenvalues`).
- **Equitable partitions, spectral bounds, & posets**: `Matrix.shiftedBlockEquitableMatrix`,
  `Matrix.shiftedBlockEquitableQuotient`, `Matrix.IsEquitablePartition`,
  `LinearMap.charpoly_eq_mul_of_isCompl_invariant`, `Matrix.gershgorinDisc`, Perron–Frobenius for
  nonnegative matrices, and Dilworth's theorem (`Order.antichainWidth`, `Order.minChainCover`)
  (`PaperLib.LinearAlgebra.Matrix.{EquitablePartition,GershgorinDisc}`,
  `PaperLib.Combinatorics.WeightedSpectrum.Equitable`,
  `TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative`,
  `PaperLib.Order.UpperLower.Dilworth`).

## Module Map

| Module | Paper Section / Labels | Key Declarations |
| :--- | :--- | :--- |
| [CGraph.lean](Papers/arxiv_2610_08599/CGraph.lean) | Sec. 1, Sec. 2, Proposition 4.2, Sec. 4 (`d_i`) | `cGraph`, `cGraphSuccIso`, `cGraphSuccJoinIso`, `isCograph_cGraph`, `connected_cGraph`, `cGraph_block_adj_iff`, `blockDegree`, `degree_cGraph` |
| [DiameterAndMaster.lean](Papers/arxiv_2610_08599/DiameterAndMaster.lean) | Sec. 2 (Lemmas 2.1–2.2), Sec. 3.1, Sec. 4 (`Tr_i`, `Tr_min`) | `partialSum`, `minBlockSize`, `blockTransmission`, `minTransmission`, `diam_le_two_of_connected_isCograph`, `distanceMatrix_cGraph`, `distLapMatrix_eq_master`, `roots_charpoly_distLapMatrix_of_diam_le_two` |
| [LaplacianSpectrum.lean](Papers/arxiv_2610_08599/LaplacianSpectrum.lean) | Sec. 3.1–3.2 (Theorems 3.1–3.7, Example 3.4) | `roots_charpoly_lapMatrix_join`, `roots_charpoly_lapMatrix_cGraph_succ`, `propagatedLapEig`, `roots_charpoly_lapMatrix_cGraph_eq_closedForm`, `roots_charpoly_distLapMatrix_cGraph_mem_nat`, `maxLapEigenvalue_cGraph`, `lapMatrix_eigenvalues_cGraph_mem_Icc`, `distLapMatrix_eigenvalues_cGraph_spec` |
| [DistanceLaplacianPoly.lean](Papers/arxiv_2610_08599/DistanceLaplacianPoly.lean) | Sec. 3.3–3.5 (Theorems 3.9–3.16) | `distLapMult_eq_sum_births`, `distLapMult_card_vertices`, `card_distinctDistLapEigenvalues_bounds`, `charpoly_distLapMatrix_eq_psi_comp`, `distLapMatrix_charpoly_eq_iff_lapMatrix_charpoly_eq`, `charpoly_distLapMatrix_cGraph`, statement-discrepancy counterexamples |
| [DistanceSignlessLaplacian.lean](Papers/arxiv_2610_08599/DistanceSignlessLaplacian.lean) | Sec. 4.1–4.4 (Theorems 4.1–4.6, Example 4.4) | `distSignlessLapMatrix_eq_sub_signlessLapMatrix`, `distSignlessLocalEig`, `sub_one_le_count_roots_distSignlessLocalEig`, `distSignlessQuotient`, `isEquitablePartition_distSignlessLapMatrix_cGraph`, `roots_charpoly_distSignlessLapMatrix_cGraph`, `card_distinctDistSignlessLapEigenvalues_le`, `charpoly_distSignlessLapMatrix_cGraph` |
| [DistanceSignlessLaplacianGap.lean](Papers/arxiv_2610_08599/DistanceSignlessLaplacianGap.lean) | Sec. 4.5 (Theorems 4.7–4.11, Lemma 4.9, Prop. 4.10) | `distSignlessLap_eigenvalues_cGraph_mem_Icc`, `two_mul_minTransmission_le_distSignlessLapSpectralRadius`, `maxTransmission_le_two_mul_minTransmission`, `distSignlessLocalEig_lt_two_mul_minTransmission`, `count_distSignlessLapSpectralRadius_eq_one`, `distSignlessLap_eigenvalue_free_Ioo` |
| [DilworthAndConjecture.lean](Papers/arxiv_2610_08599/DilworthAndConjecture.lean) | Sec. 5 (Def. 5.1, Theorems 5.2–5.3, Ex. 5.4, Conj. 5.5) | `vicinalLE`, `VicinalPoset`, `dilworthNumber`, `louLin_distanceMatrix`, `distLapTrivialSet`, `distSignlessLapTrivialSet`, `distLap_nonTrivial_multiplicity_eq_one`, `ex_1_3_1_2_dilworth`, `ConjDQDilworth`, `ex_1_3_1_2_attains_conjDQDilworth` |

## Conventions

- **0-based block indexing**: The paper's 1-based block index $b \in \{1, \dots, m\}$ corresponds to
  `i : Fin m` with `b = i.1 + 1`. Thus odd blocks $b$ (cliques, when $m$ is even) correspond to
  `Even i.1`, and even blocks $b$ (independent sets, when $m$ is even) correspond to `Odd i.1`.
- **Vertex type**: `cGraph α` is realized on `Σ i : Fin m, Fin (α i)` with order
  `n = ∑ i : Fin m, α i`.

## Formalization Notes

Source analyzed: `ArXiv.tex` (`arXiv:2610.08599`, submitted
2026-10-06, unversioned LaTeX source; compiled scope up to `\end{document}` at line 626).

This document records statement discrepancies encountered during formalization, together with
compiling Lean 4 counterexamples on connected $\mathcal{C}$-graphs satisfying every standing
assumption of the paper and sharp repaired theorems in
[DistanceLaplacianPoly.lean](Papers/arxiv_2610_08599/DistanceLaplacianPoly.lean).

### 1. Multiplicity formula (Theorem 3.9, `ArXiv.tex:244–250`)

- **Compiled statement (`ArXiv.tex:245–248`)**: For a connected $\mathcal{C}$-graph $G =
  C(\alpha_1, \dots, \alpha_m)$ on $n$ vertices and any $\theta \in \mathbb{R}$, the paper states
  $\mathrm{mult}_{D^L(G)}(0) = 1$, and for **all** $\theta \ne 0$, writing $\mu = 2n - \theta$,
  $$\mathrm{mult}_{D^L(G)}(\theta) = \sum_{(b, v) : \lambda(b, v) = \mu} \mathrm{mult}(b, v),$$
  ranging over all births $(b, v, \mathrm{mult}(b, v))$ of Theorem 3.2.
- **Statement discrepancy**: By Theorem 3.2, the birth $(b, v) = (m, 0)$ has multiplicity $1$
  and propagated Laplacian eigenvalue $\lambda(m, 0) = 0$. In the master reflection identity
  (Lemma 2.2), $\mathrm{spec}(D^L(G)) = \{0\} \cup \{2n - \mu : \mu \in \mathrm{spec}^*(L(G))\}$
  removes one copy of $0$ from $\mathrm{spec}(L(G))$. Because $G$ is connected, $0$ has
  multiplicity $1$ in $L(G)$, so $2n \notin \mathrm{spec}(D^L(G))$ and
  $\mathrm{mult}_{D^L(G)}(2n) = 0$. Evaluating the unrestricted birth sum at $\theta = 2n \ne 0$
  ($\mu = 0$) counts the $(m, 0)$ birth and yields $1 \ne 0$.
- **Compiling Lean counterexamples** (`DistanceLaplacianPoly.lean`):
  - `printedMultSum_ne_distLapMult_at_two_mul`: proves for *every* connected $\mathcal{C}$-graph
    `cGraph α` (`2 ≤ m`, `Even m`, `∀ i, 1 ≤ α i`) that `2 * n ≠ 0`,
    `((cGraph α).distLapMatrix ℝ).charpoly.roots.count (2 * n) = 0`, and the unrestricted birth sum
    at `θ = 2 * n` equals `1`.
  - `ex_4_3_2_2_multformula_at_twenty_two`: explicit instance on $C(4, 3, 2, 2)$ ($n = 11$) at
    `θ = 22` (`0 ≠ 1`).
- **Repaired Lean theorems**:
  - `distLapMult_eq_sum_births`: holds for all `θ ≠ 0` by restricting the $v = 0$ birth term to
    `i.1 + 1 < m` (omitting `(m, 0)`).
  - `distLapMult_eq_sum_births_of_ne_two_mul`: keeps the unrestricted birth sum under the
    additional hypothesis `θ ≠ 2n` (`θ ∉ {0, 2n}`).

### 2. Distinct $D^L$-eigenvalues of $C(\alpha_1, \alpha_2)$ (Example 3.14, Section 3.4, `ArXiv.tex:292`)

- **Compiled statement (`ArXiv.tex:292`)**: The example following Theorem 3.13 asserts that
  the upper bound $s(D^L(G)) \le 2m - 1$ is *"attained by any complete split graph
  $C(\alpha_1, \alpha_2)$ ($m = 2$, giving $s(D^L(G)) = 3 = 2m - 1$ always)"*.
- **Statement discrepancy**: When $\alpha_2 = 1$, $C(\alpha_1, 1) \cong K_{\alpha_1} \vee K_1 \cong
  K_{\alpha_1 + 1}$ is a complete graph rather than a non-complete split graph. Its combinatorial
  and distance Laplacian spectra are both $\{0, (\alpha_1 + 1)^{(\alpha_1)}\}$, so
  $s(D^L(C(\alpha_1, 1))) = 2 \ne 3$. The count $s(D^L(C(\alpha_1, \alpha_2))) = 3$ holds precisely
  when $\alpha_2 \ge 2$.
- **Compiling Lean counterexample** (`DistanceLaplacianPoly.lean`):
  - `ex_1_1_and_2_1_distinct_eq_two`: proves that `C(1, 1)` and `C(2, 1)` are connected
    $\mathcal{C}$-graphs with `s(D^L(C(1, 1))) = 2 ≠ 3` and `s(D^L(C(2, 1))) = 2 ≠ 3`.
- **Repaired Lean theorem**:
  - `card_distinctDistLapEigenvalues_two`: proves the exact piecewise formula
    `((cGraph α).distLapMatrix ℝ).charpoly.roots.toFinset.card = if α 1 = 1 then 2 else 3` for all
    `α : Fin 2 → ℕ` with `∀ i, 1 ≤ α i`, along with `ex_3_5_distinct_eq_three` witnessing `3` at
    `C(3, 5)`.

### 3. Explicit characteristic polynomial of $D^L(G)$ (Theorem 3.16, `ArXiv.tex:319–324`)

- **Compiled statement (`ArXiv.tex:322`)**:
  $$\chi_{D^L(G)}(x) = x \cdot \prod_{b=2}^{m} \bigl(x - (2n - \lambda(b, 0))\bigr) \cdot \prod_{b=2}^{m} \bigl(x - (2n - \lambda(b, n_{b-1}))\bigr)^{\alpha_b - 1}.$$
- **Statement discrepancy**: In Theorem 3.2, step $b = 1$ contributes $\lambda(1, 0)$ with
  multiplicity $\alpha_1$, whereas step $b = m$ contributes $\lambda(m, 0) = 0$ with multiplicity $1$
  (removed in $\mathrm{spec}^*(L(G))$). Starting the $v = 0$ product at $b = 2$ omits all $\alpha_1$
  factors $(x - (2n - \lambda(1, 0)))^{\alpha_1}$, and extending the product up to $b = m$ inserts the
  spurious factor $(x - (2n - \lambda(m, 0))) = x - 2n$. Consequently, the printed polynomial has
  degree $n - \alpha_1 + 1$ instead of $n$, and even when $\alpha_1 = 1$ (where the degrees match),
  it vanishes at $2n$ while missing the root $2n - \lambda(1, 0)$. (Note that the worked example for
  $C(4, 3, 2, 2)$ in Example 3.17 at `ArXiv.tex:333` records the true degree-11 polynomial
  $x(x - 11)(x - 13)^5(x - 16)^2(x - 18)(x - 20)$ coming from Example 3.4.)
- **Compiling Lean counterexamples** (`DistanceLaplacianPoly.lean`):
  - `printedDistLapPolyFormula`: literal Lean translation of the printed right-hand side at
    `ArXiv.tex:322`.
  - `printedDistLapPolyFormula_ne_charpoly_4_3_2_2`: proves on $C(4, 3, 2, 2)$ ($m = 4, n = 11$)
    that `printedDistLapPolyFormula ![4, 3, 2, 2] ≠ ((cGraph ![4, 3, 2, 2]).distLapMatrix ℝ).charpoly`,
    having `natDegree = 8 ≠ 11` and vanishing at `22` while `charpoly.eval 22 ≠ 0`.
  - `printedDistLapPolyFormula_ne_charpoly_1_3_1_2`: proves on $C(1, 3, 1, 2)$ ($m = 4, n = 7,
    \alpha_1 = 1$) that even when the degrees coincide (`7 = 7`), the printed formula still differs
    from the true characteristic polynomial because it vanishes at `14` while `charpoly.eval 14 ≠ 0`.
- **Repaired Lean theorem**:
  - `charpoly_distLapMatrix_cGraph`: proves the exact factorization
    $$\chi_{D^L(G)}(x) = x \cdot \bigl(x - (2n - \lambda(1, 0))\bigr)^{\alpha_1} \cdot \prod_{b=2}^{m-1} \bigl(x - (2n - \lambda(b, 0))\bigr) \cdot \prod_{b=2}^{m} \bigl(x - (2n - \lambda(b, n_{b-1}))\bigr)^{\alpha_b - 1}.$$

### Minor Typographical Notes

The following harmless typographical slips appear in `ArXiv.tex` and were interpreted according to
standard mathematical intent without affecting any theorem statement:

- `ArXiv.tex:52`: the definition of $\mathrm{Tr}(v)$ prints $\sum_{v \in V} d(u, v)$ with the
  summation variable matching the argument vertex instead of $\sum_{u \in V} d(u, v)$.
- `ArXiv.tex:80`: prints `$D^L(G) = \Tr(G) + D(G)$` when introducing the distance signless
  Laplacian $D^Q(G)$.
- `ArXiv.tex:352`: writes "Lemma" citing the Laplacian recursion theorem (Theorem 3.1) where the
  master reflection identity (Lemma 2.2 / Theorem 3.15) is intended.
