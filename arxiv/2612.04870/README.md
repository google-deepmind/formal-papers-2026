# Formalization of arXiv:2612.04870 — *A sharp lower bound for line graphs and counterexamples to two claw-free Randić conjectures*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization under standard Lean axioms (no `sorry` or custom axioms) of Aleksandar Ilić, *A sharp lower bound for line graphs and counterexamples to two claw-free Randić conjectures*, [arXiv:2612.04870](https://arxiv.org/abs/2612.04870) (`arXiv:2612.04870v1`), built on `Mathlib` (`lake build`).

**Scope**: All mathematical results of the paper are formalized: the index inequalities `(eq:basic)`, Lemma 2.1, Theorem 1.4 with its equality case and the resulting proof of Conjecture 1.1, Remark 2.2, Construction 3.1, Lemma 3.2, Proposition 3.3, Theorem 1.5 (including the falsity of Conjectures 1.2 and 1.3 and the inequality `f(n) > n/4` used for it), the AM–GM remark after Theorem 1.5, and Remark 3.4(a)–(c) (including the limit `13/56`). Outside the scope are Problem 3.5 (an open problem), the background results cited from the literature in Section 1, the decimal approximations quoted in prose (`≈ 0.24951` for `G_{576,576}`, `≈ 0.2321`), and the computer-evaluation claim that `G_{k,k}` is a counterexample iff `k ≥ 545`.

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
   - The Randić, harmonic and modified Randić indices `randic`, `harmonic`, `modRandic` of a finite simple graph, all instances of a symmetric degree-weighted edge sum `degreeEdgeSum`, with its double-counting form `two_mul_degreeEdgeSum`.
   - The scalar inequalities `1/max{a,b} ≤ 2/(a+b) ≤ 1/√(ab) ≤ (1/a+1/b)/2` and the chain `(eq:basic)` `R'(X) ≤ H(X) ≤ R(X) ≤ |V(X)|/2` for graphs without isolated vertices (`basic_chain`).

2. **Theorem 1.4 (`Papers.arxiv_2612_04870.LineGraph`)**:
   - Lemma 2.1 with both equality cases (`scalar_inequality`).
   - The cliques `E_v` (`edgesAt`), the degree `q(uv) = d(u) + d(v) - 2` of an edge in `L(G)` (`lineGraph_degree_eq`), the double count `(eq:count)` over the cliques `E_v` (`two_mul_degreeEdgeSum_lineGraph`, `sum_count_rhs`), and `R'(L(G)) ≥ n/2` (`half_card_le_modRandic_lineGraph`).
   - The chain `(eq:chain)` (`line_graph_chain`), the equality case `H(L(G)) = n/2 ↔` every component of `G` is a cycle (`harmonic_lineGraph_eq_half_card_iff`), and `R(L(G)) = R(G) ↔` every component of `G` is a cycle (`randic_lineGraph_eq_randic_iff`).

3. **Conjecture 1.1 and Remark 2.2 (`Papers.arxiv_2612_04870.CycleConjecture`)**:
   - A connected graph of order `n ≥ 3` whose components are cycles is isomorphic to `C_n` (`nonempty_iso_cycleGraph_iff`), giving Conjecture 1.1 (`conjecture_line`) with a non-vacuity witness (`conjecture_line_hyps_nonvacuous`).
   - `R(K_{1,3}) = √3 > 3/2 = R(L(K_{1,3}))` (`randic_star`, `randic_lineGraph_star`).

4. **The counterexample (`Papers.arxiv_2612_04870.Counterexample`)**:
   - Claw-freeness (`IsClawFree`), Construction 3.1 (`gGraph`, `counterexampleGraph`), Lemma 3.2 (`structure_lemma`), Proposition 3.3 (`randic_div_eq`) and Theorem 1.5 (`randic_counterexample_lt`).
   - The Zhang–Wu conjectures as propositions (`ConjectureQuarter`, `ConjectureF`, with `f` = `zwf`), `f(n) > n/4` for `n ≥ 3` (`f_gt_quarter`), and their refutation (`conjecture_quarter_false`, `conjecture_f_false`).
   - The AM–GM remark: the hypothesis of Theorem 1.5 forces `sk ≥ 576²`, with equality only for `s = k = 576`, and `|V(G_{576,576})| = 2,322,432` (`smallest_counterexample`, `hyp_576`).

5. **Remark 3.4 (`Papers.arxiv_2612_04870.Remarks`)**:
   - (a) `G_{s,k}` is the line graph of a loopless multigraph whose underlying simple graph is a tree (`multiLineGraph`, `treeEnds`, `gGraph_eq_multiLineGraph`), but for `s, k ≥ 2` it is not the line graph of any simple graph (`not_isLineGraph`).
   - (b) With `|B_i| = ⌈ck⌉` and `s = k → ∞`, `R(G)/|V(G)| → (c²+c+1)/(2(c+1)(2c+1))` (`tendsto_randic_div_card`); the limit is `< 1/4` iff `c > 1` (`limitRatio_lt_quarter_iff`), equals `13/56` at `c = 3` (`limitRatio_three`), and has minimum `√3 - 3/2` attained only at `c = 1 + √3` (`limitRatio_min`); also `H, R' < |V|/4` on the family (`harmonic_modRandic_counterexample_lt`).
   - (c) Connected graphs of order `n ≥ 2` with `Δ ≤ 4` satisfy `R(G) > n/4` (`randic_gt_quarter_of_maxDegree_le_four`), so counterexamples to Conjecture 1.2 have `Δ ≥ 5` (`five_le_maxDegree_of_counterexample`).

## Paper-to-Lean Correspondence

All declarations are in the namespace `Papers.arxiv_2612_04870`.

| Paper Item (`arXiv:2612.04870v1`) | Section | Lean Declaration |
|:--- |:--- |:--- |
| Indices `R`, `H`, `R'` | Sec. 1 | `randic`, `harmonic`, `modRandic`, `degreeEdgeSum` |
| Inequality chain (`eq:basic`) | Sec. 1 | `basic_chain`, `modRandic_le_harmonic`, `harmonic_le_randic`, `randic_le_half_card` |
| Conjecture 1.1 (`conj:line`) | Sec. 1 | `conjecture_line`, `nonempty_iso_cycleGraph_iff`, `conjecture_line_hyps_nonvacuous` |
| Conjecture 1.2 (`conj:quarter`) | Sec. 1 | `ConjectureQuarter` (refuted by `conjecture_quarter_false`) |
| Conjecture 1.3 (`conj:f`) and `f(n) > n/4` | Sec. 1 | `ConjectureF`, `zwf`, `f_gt_quarter` (refuted by `conjecture_f_false`) |
| Theorem 1.4 (`thm:line`, `eq:chain`) | Sec. 1–2 | `line_graph_chain`, `harmonic_lineGraph_eq_half_card_iff`, `randic_lineGraph_eq_randic_iff` |
| Theorem 1.5 (`thm:counter`) | Sec. 1, 3 | `randic_counterexample_lt`, `conjecture_quarter_false`, `conjecture_f_false` |
| AM–GM remark after Theorem 1.5 | Sec. 1 | `smallest_counterexample`, `hyp_576` |
| Lemma 2.1 (`lem:scalar`) | Sec. 2 | `scalar_inequality` |
| Proof of Theorem 1.4 (`eq:count`) | Sec. 2 | `edgesAt`, `lineGraph_degree_eq`, `two_mul_degreeEdgeSum_lineGraph`, `sum_count_rhs`, `half_card_le_modRandic_lineGraph` |
| Remark 2.2 (`rem:line`) | Sec. 2 | `randic_star`, `randic_lineGraph_star` |
| Construction 3.1 (`constr`) | Sec. 3 | `GVert`, `gGraph`, `counterexampleGraph` |
| Lemma 3.2 (`lem:structure`) | Sec. 3 | `structure_lemma`, `IsClawFree`, `isClawFree_of_two_cliques` |
| Proposition 3.3 (`prop:formula`, `eq:formula`) | Sec. 3 | `randic_div_eq`, `randic_gGraph` |
| Remark 3.4(a) (`rem:structure`) | Sec. 3 | `multiLineGraph`, `gGraph_eq_multiLineGraph`, `not_isLineGraph` |
| Remark 3.4(b) | Sec. 3 | `limitRatio`, `tendsto_randic_div_card`, `limitRatio_lt_quarter_iff`, `limitRatio_three`, `limitRatio_min`, `harmonic_modRandic_counterexample_lt` |
| Remark 3.4(c) | Sec. 3 | `randic_gt_quarter_of_maxDegree_le_four`, `five_le_maxDegree_of_counterexample` |
| Problem 3.5 (`prob`) | Sec. 3 | Open problem; outside formalization scope |

## Formalization Notes

No errors were found in the paper. The following modelling choices are worth recording.

- **Graphs and indices.** Graphs are finite `SimpleGraph`s on a `Fintype`, and `n = |V(G)|` is `Fintype.card V`. The three indices are sums over `edgeFinset` of a symmetric weight of the end degrees. Real square roots and divisions are total in Lean (`Real.sqrt` of a negative number and `x / 0` are `0`), but every summand involves the degrees of the ends of an edge, which are at least `1`, so no totalized value enters a stated result. `(eq:basic)` assumes no isolated vertices, as in the paper.
- **Theorem 1.4** is stated, as in the paper, for every finite graph with `δ(G) ≥ 2`; connectivity is not needed. "Every component of `G` is a cycle" is Mathlib's `G.IsCycles`; under `δ(G) ≥ 2` it is equivalent to 2-regularity (`isCycles_iff_degree_eq_two`). The line graph is Mathlib's `SimpleGraph.lineGraph` (vertex set `G.edgeSet`).
- **Conjecture 1.1.** `G ≅ C_n` is `Nonempty (G ≃g cycleGraph n)`. The step "connected and every component a cycle ⇒ `G ≅ C_n`", which the paper leaves implicit, is proved via a Hamiltonian cycle and Mathlib's `cycleGraph_isContained_iff`.
- **Lemma 2.1** is stated with `μ` in place of the paper's `λ` (a reserved word in Lean).
- **Claw-freeness** is defined directly: no vertex has three distinct, pairwise non-adjacent neighbours. This is the paper's "no induced `K_{1,3}`".
- **Construction 3.1** is encoded on the vertex type `(Fin s × Fin k) ⊕ (Fin s × Fin m) ⊕ (Fin s × Fin m)` (the core `C`, the cliques `B_i`, and the pendant vertices). The graph `gGraph s k m` allows cliques `B_i` of any size `m`, as needed for Remark 3.4(b); `counterexampleGraph s k = gGraph s k (3k)` is the paper's `G_{s,k}`. In Lemma 3.2 the degree `a = t - 1 + 3k` is a natural-number expression; it is exact because `t = sk ≥ 1`.
- **Conjectures 1.2 and 1.3** are stated as propositions quantifying over all finite types `V : Type` with a connected claw-free graph of order `n ≥ 2`, and are refuted by the explicit instance `G_{576,576}`. The function `f` is defined by cases on the parity of `n` with `r = n / 2` (`zwf`), which agrees with both formulas of the paper.
- **Remark 3.4(a).** A loopless multigraph is modelled as an edge type `E` with an end map `ι : E → Sym2 V` whose values are non-diagonal; parallel edges are distinct elements of `E` with equal ends. Its line graph `multiLineGraph ι` joins distinct edges sharing an end. For "not the line graph of a simple graph" we prove that no graph isomorphism `G_{s,k} ≃g L(F)` exists for any simple graph `F`, using a direct argument with two vertices of `C_1`, two further vertices of `C` and two of `B_1`, instead of the paper's argument about maximal cliques; the conclusion is the same. The sentence about trees in Remark 3.4(a) relies on a result cited from Zhang and Wu and is not formalized.
- **Remark 3.4(b)** is formalized for the sequence `k ↦ G` with `s = k` and `|B_i| = ⌈ck⌉`, as a `Filter.Tendsto` along `k → ∞` in `ℕ`. The decimal approximation `≈ 0.2321` is replaced by the exact value `√3 - 3/2`.
