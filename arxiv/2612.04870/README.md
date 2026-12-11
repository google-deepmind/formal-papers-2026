# Formalization of arXiv:2612.04870 — *A sharp lower bound for line graphs and counterexamples to two claw-free Randić conjectures*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization under standard Lean axioms (no `sorry` or custom axioms) of Aleksandar Ilić, *A sharp lower bound for line graphs and counterexamples to two claw-free Randić conjectures*, [arXiv:2612.04870](https://arxiv.org/abs/2612.04870) (`arXiv:2612.04870v1`), built on `Mathlib` (`lake build`).

**Scope**: All mathematical results of the paper are formalized: the index inequalities (1), Lemma 2.1, Theorem 1.4 with its equality case and the resulting proof of Conjecture 1.1, Remark 2.2, Construction 3.1, Lemma 3.2, Proposition 3.3, Theorem 1.5 (including the falsity of Conjectures 1.2 and 1.3 and the inequality `f(n) > n/4`, with its consequence that Conjecture 1.3 implies Conjecture 1.2 for `n ≥ 3`), the AM–GM remark after Theorem 1.5, and Remark 3.4(a)–(c) (including the limit `13/56`). Outside the scope are Problem 3.5 (an open problem), the background results cited from the literature in Section 1 (including the Zhang–Wu tree bound used in the motivating sentence of Remark 3.4(a)), the identification `f(n) = R(L(T_n))` stated in prose after Conjecture 1.3 (the trees `T_n` and their line graphs are not defined in Lean; only the scalar values `zwf 2 = 0` and `zwf 3 = 1` are checked, in `zwf_two` and `zwf_three`), the decimal approximations quoted in prose (`≈ 0.24951` for `G_{576,576}`, `≈ 0.2321`), and the computer-evaluation claim that `G_{k,k}` is a counterexample iff `k ≥ 545`.

## Source & Attribution

- **Title**: *A sharp lower bound for line graphs and counterexamples to two claw-free Randic conjectures*
- **Author(s)**: Aleksandar Ilic
- **Copyright**: Copyright © 2026 Aleksandar Ilic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2612.04870 (`arXiv:2612.04870v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview of Results

1. **Degree-based indices (`Papers.arxiv_2612_04870.Indices`)**:
   - The Randić, harmonic and modified Randić indices `randic`, `harmonic`, `modRandic` of a finite simple graph, all instances of a symmetric degree-weighted edge sum `degreeEdgeSum`, with its double-counting form `two_mul_degreeEdgeSum` (specialised to `two_mul_randic`).
   - The scalar inequalities `1/max{a,b} ≤ 2/(a+b) ≤ 1/√(ab) ≤ (1/a+1/b)/2` and the chain (1) `R'(X) ≤ H(X) ≤ R(X) ≤ |V(X)|/2` for graphs without isolated vertices (`basic_chain`).

2. **Theorem 1.4 (`Papers.arxiv_2612_04870.LineGraph`)**:
   - Lemma 2.1 with both equality cases (`scalar_inequality`).
   - The cliques `E_v` (`edgesAt`), the degree `q(uv) = d(u) + d(v) - 2` of an edge in `L(G)` (`lineGraph_degree_eq`), the double count (3) over the cliques `E_v` (`two_mul_degreeEdgeSum_lineGraph`, `sum_count_rhs`), and `R'(L(G)) ≥ n/2` (`half_card_le_modRandic_lineGraph`).
   - The chain (2) (`line_graph_chain`), the equality case `H(L(G)) = n/2 ↔` every component of `G` is a cycle (`harmonic_lineGraph_eq_half_card_iff`, via the zero-slack lemmas `harmonicSlack_eq_zero` and `lineGraph_degree_eq_of_harmonic_eq`), and `R(L(G)) = R(G) ↔` every component of `G` is a cycle (`randic_lineGraph_eq_randic_iff`).

3. **Conjecture 1.1 and Remark 2.2 (`Papers.arxiv_2612_04870.CycleConjecture`)**:
   - A connected graph of order `n ≥ 3` whose components are cycles is isomorphic to `C_n` (`nonempty_iso_cycleGraph_iff`), giving Conjecture 1.1 (`conjecture_line`) with a non-vacuity witness (`conjecture_line_hyps_nonvacuous`).
   - `R(K_{1,3}) = √3 > 3/2 = R(L(K_{1,3}))` (`randic_star`, `randic_lineGraph_star`).

4. **The counterexample (`Papers.arxiv_2612_04870.Counterexample`)**:
   - Claw-freeness (`IsClawFree`), Construction 3.1 (`gGraph`, `counterexampleGraph`), Lemma 3.2 (`structure_lemma`), Proposition 3.3 (`randic_div_eq`) and Theorem 1.5 (`randic_counterexample_lt`).
   - The Zhang–Wu conjectures as propositions (`ConjectureQuarter`, `ConjectureF`, with `f` = `zwf` and sanity values `zwf_two`, `zwf_three`), `f(n) > n/4` for `n ≥ 3` (`f_gt_quarter`), the implication Conjecture 1.3 ⇒ Conjecture 1.2 for `n ≥ 3` (`conjectureF_imp_quarter`), and their refutation (`conjecture_quarter_false`, `conjecture_f_false`).
   - The AM–GM remark: the hypothesis of Theorem 1.5 forces `sk ≥ 576²`, with equality only for `s = k = 576`, and `|V(G_{576,576})| = 2,322,432` (`smallest_counterexample`, `hyp_576`).

5. **Remark 3.4 (`Papers.arxiv_2612_04870.Remarks`)**:
   - (a) `G_{s,k}` is the line graph of the loopless multigraph obtained from the tree with vertices `r, x_i, y_{ij}, z_{ij}` by replacing each edge `r x_i` with `k` parallel edges (`multiLineGraph`, `treeEnds`, `gGraph_eq_multiLineGraph`: `treeEnds` has no loops and `gGraph s k m = multiLineGraph treeEnds`; the tree structure of the underlying simple graph is visible in the definition of `treeEnds` but is not stated as a separate `IsTree` theorem), but for `s, k ≥ 2` it is not the line graph of any simple graph (`not_isLineGraph`).
   - (b) With `|B_i| = ⌈ck⌉` and `s = k → ∞`, `R(G)/|V(G)| → (c²+c+1)/(2(c+1)(2c+1))` (`tendsto_randic_div_card`); the limit is `< 1/4` iff `c > 1` (`limitRatio_lt_quarter_iff`), equals `13/56` at `c = 3` (`limitRatio_three`), and has minimum `√3 - 3/2` attained only at `c = 1 + √3` (`limitRatio_min`). The further statement `H, R' < |V|/4` is proved for the Theorem 1.5 family `G_{s,k}` itself, i.e. `counterexampleGraph s k` with `|B_i| = m = 3k` and `1/√s + 1/√k ≤ 1/12` (`harmonic_modRandic_counterexample_lt`, in `Papers.arxiv_2612_04870.Counterexample`), not for the general `⌈ck⌉` family.
   - (c) Connected graphs of order `n ≥ 2` with `Δ ≤ 4` satisfy `R(G) > n/4` (`randic_gt_quarter_of_maxDegree_le_four`), so counterexamples to Conjecture 1.2 have `Δ ≥ 5` (`five_le_maxDegree_of_counterexample`).

## Paper-to-Lean Correspondence

All declarations are in the namespace `Papers.arxiv_2612_04870`. Numbers are the compiled numbers of `arXiv:2612.04870v1`. The last column records the per-statement comparison of the paper statement against the Lean statement.

| Paper Item | Section | Lean Declaration | Comparison with the paper |
|:--- |:--- |:--- |:--- |
| Definitions of `R`, `H`, `R'` | Sec. 1 | `randic`, `harmonic`, `modRandic`, `degreeEdgeSum` | Same edge sums `∑_{uv∈E} 1/√(d(u)d(v))`, `2/(d(u)+d(v))`, `1/max{d(u),d(v)}`. |
| Eq. (1) | Sec. 1 | `basic_chain`, `modRandic_le_harmonic`, `harmonic_le_randic`, `randic_le_half_card` | Same chain `R' ≤ H ≤ R ≤ |V|/2`; the last step assumes no isolated vertices, as in the paper. |
| Conjecture 1.1 | Sec. 1 | `conjecture_line`, `nonempty_iso_cycleGraph_iff`, `conjecture_line_hyps_nonvacuous` | Same hypotheses (connected, `n ≥ 3`, `δ ≥ 2`) and conclusion `R(L(G)) ≥ R(G)` with equality iff `G ≅ C_n`; proved. |
| Conjecture 1.2 | Sec. 1 | `ConjectureQuarter` (refuted by `conjecture_quarter_false`) | Same domain (connected claw-free, `n ≥ 2`) and strict bound `R(G) > n/4`. |
| Conjecture 1.3 | Sec. 1 | `ConjectureF`, `zwf`, `zwf_two`, `zwf_three` (refuted by `conjecture_f_false`) | Same domain `n ≥ 2` and bound `R(G) ≥ f(n)`; `zwf` is the paper's `f` verbatim (see Formalization Notes). |
| `f(n) > n/4` for `n ≥ 3`; Conjecture 1.3 ⇒ 1.2 for `n ≥ 3` | Sec. 1 | `f_gt_quarter`, `conjectureF_imp_quarter` | Same range `n ≥ 3`. |
| Theorem 1.4, Eq. (2) | Sec. 1–2 | `line_graph_chain`, `harmonic_lineGraph_eq_half_card_iff`, `randic_lineGraph_eq_randic_iff` | Same hypothesis `δ(G) ≥ 2` (no connectivity), same four inequalities and both equality statements ("every component is a cycle" is `G.IsCycles`). |
| Theorem 1.5 | Sec. 1, 3 | `randic_counterexample_lt`, `structure_lemma`, `conjecture_quarter_false`, `conjecture_f_false` | Same hypothesis `s, k ≥ 1`, `1/√s + 1/√k ≤ 1/12` and conclusion `R(G_{s,k}) < 7sk/4`; the falsity of Conjectures 1.2 and 1.3 is derived from `G_{576,576}`. |
| AM–GM remark after Theorem 1.5 | Sec. 1 | `smallest_counterexample`, `hyp_576` | Same: `sk ≥ 576²`, equality only for `s = k = 576`, order `2,322,432`. |
| Lemma 2.1 | Sec. 2 | `scalar_inequality` | Same two inequalities and both equality cases (`μ` for `λ`). |
| Proof of Theorem 1.4, Eq. (3) | Sec. 2 | `edgesAt`, `lineGraph_degree_eq`, `two_mul_degreeEdgeSum_lineGraph`, `sum_count_rhs`, `half_card_le_modRandic_lineGraph`, `harmonicSlack_eq_zero`, `lineGraph_degree_eq_of_harmonic_eq` | Same double count, written as an ordered-pair sum (`2×` the paper's unordered-pair sum). |
| Remark 2.2 | Sec. 2 | `randic_star`, `randic_lineGraph_star` | Same values `R(K_{1,3}) = √3`, `R(L(K_{1,3})) = 3/2`. |
| Construction 3.1, Figure 1 | Sec. 3 | `GVert`, `gGraph`, `counterexampleGraph` | Same graph; `gGraph s k m` allows `|B_i| = m`, and `counterexampleGraph s k = gGraph s k (3k)`. |
| Lemma 3.2 | Sec. 3 | `structure_lemma`, `IsClawFree`, `isClawFree_of_two_cliques` | Same: connected, claw-free, order `7t`, degrees `a`, `b`, `1`, `3t` pendant vertices, neighbourhoods covered by two cliques. |
| Proposition 3.3, Eq. (4) | Sec. 3 | `randic_div_eq`, `randic_gGraph` | Same formula; `randic_gGraph` (general `m`) carries `0 < m` so that all denominators are positive. |
| Remark 3.4(a) | Sec. 3 | `multiLineGraph`, `treeEnds`, `gGraph_eq_multiLineGraph`, `not_isLineGraph` | Line-graph-of-multigraph representation and "not a line graph of a simple graph for `s, k ≥ 2`" formalized; the motivating sentence on the Zhang–Wu tree bound is not. |
| Remark 3.4(b) | Sec. 3 | `limitRatio`, `tendsto_randic_div_card`, `limitRatio_lt_quarter_iff`, `limitRatio_three`, `limitRatio_min`, `harmonic_modRandic_counterexample_lt` | Same limit, threshold `c > 1`, value `13/56`, minimum `√3 - 3/2` at `c = 1 + √3`; `H, R' < |V|/4` is stated, as in the paper, for the graphs of Theorem 1.5 (`counterexampleGraph s k`, `1/√s + 1/√k ≤ 1/12`). |
| Remark 3.4(c) | Sec. 3 | `randic_gt_quarter_of_maxDegree_le_four`, `five_le_maxDegree_of_counterexample` | Same: connected, `n ≥ 2`, `Δ ≤ 4` ⇒ `R(G) > n/4`; counterexamples have `Δ ≥ 5`. |
| Problem 3.5 | Sec. 3 | — | Open problem; outside formalization scope. |

## Formalization Notes

No errors were found in the paper. The following modelling choices are worth recording.

- **Graphs and indices.** Graphs are finite `SimpleGraph`s on a `Fintype`, and `n = |V(G)|` is `Fintype.card V`. The three indices are sums over `edgeFinset` of a symmetric weight of the end degrees. Real square roots and divisions are total in Lean (`Real.sqrt` of a negative number and `x / 0` are `0`), but every summand involves the degrees of the ends of an edge, which are at least `1`, so no totalized value enters a stated result. Eq. (1) assumes no isolated vertices, as in the paper. In the closed formula `randic_gGraph` for general `|B_i| = m` we assume `0 < m`, which makes every denominator positive (`a = sk - 1 + m ≥ 1`, `b = m + k ≥ 2`); the paper only uses `m = 3k`.
- **Theorem 1.4** is stated, as in the paper, for every finite graph with `δ(G) ≥ 2`; connectivity is not needed. "Every component of `G` is a cycle" is Mathlib's `G.IsCycles`; under `δ(G) ≥ 2` it is equivalent to 2-regularity (`isCycles_iff_degree_eq_two`). The line graph is Mathlib's `SimpleGraph.lineGraph` (vertex set `G.edgeSet`).
- **Conjecture 1.1.** `G ≅ C_n` is `Nonempty (G ≃g cycleGraph n)`. The step "connected and every component a cycle ⇒ `G ≅ C_n`", which the paper leaves implicit, is proved via a Hamiltonian cycle and Mathlib's `cycleGraph_isContained_iff`.
- **Lemma 2.1** is stated with `μ` in place of the paper's `λ` (a reserved word in Lean).
- **Claw-freeness** is defined directly: no vertex has three distinct, pairwise non-adjacent neighbours. This is the paper's "no induced `K_{1,3}`".
- **Construction 3.1** is encoded on the vertex type `(Fin s × Fin k) ⊕ (Fin s × Fin m) ⊕ (Fin s × Fin m)` (the core `C`, the cliques `B_i`, and the pendant vertices). The graph `gGraph s k m` allows cliques `B_i` of any size `m`, as needed for Remark 3.4(b); `counterexampleGraph s k = gGraph s k (3k)` is the paper's `G_{s,k}`. In Lemma 3.2 the degree `a = t - 1 + 3k` is a natural-number expression; it is exact because `t = sk ≥ 1`.
- **Conjectures 1.2 and 1.3** are stated as propositions quantifying over all finite types `V : Type` with a connected claw-free graph of order `n ≥ 2`, and are refuted by the explicit instance `G_{576,576}`.
- **The function `f` of Conjecture 1.3 (checked against the source).** The paper defines `f(2r+1) = (r-1)/2 + √r` and `f(2r) = (r-1)(r-2)/(2r) + (r-1)/√r + √((r-1)/r)` (TeX: `f(2r+1)=\frac{r-1}{2}+\sqrt r,\qquad f(2r)=\frac{(r-1)(r-2)}{2r}+\frac{r-1}{\sqrt r}+\sqrt{\frac{r-1}{r}}`), and adds: "Here `f(n)=R(L(T_n))`, where `T_{2r+1}` is the star `K_{1,r}` with every edge subdivided once and `T_{2r}` is obtained from `T_{2r+1}` by deleting one leaf; thus the order of the tree `T_n`, not of its line graph, is the argument of `f`." The definition `zwf` follows this verbatim: odd `n` uses the two-term formula and even `n` the three-term formula, both with `r = ⌊n/2⌋`. Consequently `f(2) = 0` (`zwf_two`, `L(T_2) = K_1`) and `f(3) = 1` (`zwf_three`, `L(T_3) = K_2`), so `f(n) > n/4` holds only from `n ≥ 3`, exactly as the paper states; Conjecture 1.3 itself is stated, as in the paper, for `n ≥ 2`. The refutation uses the order `|V(G_{576,576})| ≥ 3` and is unaffected.
- **Remark 3.4(a).** A loopless multigraph is modelled as an edge type `E` with an end map `ι : E → Sym2 V` whose values are non-diagonal; parallel edges are distinct elements of `E` with equal ends. Its line graph `multiLineGraph ι` joins distinct edges sharing an end. `gGraph_eq_multiLineGraph` proves that `treeEnds` has no loops and that `gGraph s k m = multiLineGraph treeEnds`; that the underlying simple graph of `treeEnds` (edges `r x_i`, `x_i y_{ij}`, `y_{ij} z_{ij}`) is a tree is evident from its definition but is not stated as a separate theorem. For "not the line graph of a simple graph" we prove that no graph isomorphism `G_{s,k} ≃g L(F)` exists for any simple graph `F`, using a direct argument with two vertices of `C_1`, two further vertices of `C` and two of `B_1`, instead of the paper's argument about maximal cliques; the conclusion is the same. The sentence about trees in Remark 3.4(a) relies on a result cited from Zhang and Wu and is not formalized.
- **Remark 3.4(b)** is formalized for the sequence `k ↦ G` with `s = k` and `|B_i| = ⌈ck⌉`, as a `Filter.Tendsto` along `k → ∞` in `ℕ`. The decimal approximation `≈ 0.2321` is replaced by the exact value `√3 - 3/2`.
- **Axioms.** The source arguments are elementary computations with explicit graphs. The Lean proofs use the standard Lean axioms, including `Classical.choice` (through Mathlib's real numbers, finite sums and classical decidability); no other axioms are used.
