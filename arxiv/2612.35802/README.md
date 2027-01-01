# Anti-Ramsey Numbers of Linear Forests with Even-Order Paths

**Source version** · [arXiv:2612.35802v1](https://arxiv.org/abs/2612.35802v1) · [Metadata](formalization.yaml) · [Lean entry point](Papers/arxiv_2612_35802/Main.lean)

For a disjoint union $F$ of at least two even-order paths on $2m$ vertices and $n\ge 2m$, Theorem 1.1 determines the **maximum** number of colors in an edge labeling of $K_n$ that avoids a rainbow copy of $F$. A path's order counts its vertices. Extra host edges are allowed.

- If a whole component is $P_2$, the answer is $\mathrm{AR}(n,mP_2)$.
- Otherwise it is $\max\{\binom{2m-2}{2}+1,L_m(n)\}$, where $L_m(n)=(m-2)n-\binom{m-1}{2}+1$.

The matching evaluation is separate. For $m=2$ it gives 3 at $n=4$ and 1 at $n\ge5$. For $m\ge3$ it gives $\max\{\binom{2m-3}{2}+b,L_m(n)\}$, where $b=2$ at $n=2m$ and $b=1$ at $n>2m$.

## Reading the proof

All declarations are in `Papers.arxiv_2612_35802` or its subnamespaces. Start with `theorem_1_1` for a Mathlib `SimpleGraph` or `theorem_1_1_orders` for an explicit list of component orders.

- [PathUnion](Papers/arxiv_2612_35802/PathUnion.lean) builds the disjoint sum of Mathlib `pathGraph`s. Each occurrence gets its own vertices. [Components](Papers/arxiv_2612_35802/Components.lean) proves that a pair of adjacent vertices with no other neighbors exists exactly when the list contains 2.
- [Carrier](Papers/arxiv_2612_35802/Carrier.lean) uses PaperLib `EdgeLabeling.HasRainbowSubgraph` and `colorFinset`. A copy is an injective homomorphism with an injective pullback of the edge labels. `rainbow_iff`, `color_count_eq` and `ar_eq` connect these definitions to the list-based proofs for **every** list of orders.
- [Main](Papers/arxiv_2612_35802/Main.lean) proves attainment, the upper bound for arbitrary palettes, and existence of both avoiding and rainbow-containing labelings. On eight vertices `branch_examples` gives 14 for $P_2\cup P_6$ and 16 for $2P_4$. `matching_examples` checks the small hosts and the spanning crossover.

## Source map

| Public v1 | Lean declarations |
| --- | --- |
| Section 1, Theorem 1.1 (p. 2) | [`theorem_1_1`, `theorem_1_1_orders`, `maximum_avoiding`](Papers/arxiv_2612_35802/Main.lean) and [`classification`](Papers/arxiv_2612_35802/Theorem.lean) |
| Section 1, matching formulas (pp. 2–3) | [`matching_formula`](Papers/arxiv_2612_35802/Main.lean), [`twoEdgesFour`, `twoEdgesLarger`, `matchingSpanning`, `matchingNonspanning`](Papers/arxiv_2612_35802/Prelim.lean), [HY](Papers/arxiv_2612_35802/HY.lean), [FKSS](Papers/arxiv_2612_35802/FKSS/Bound.lean) |
| Section 1.3, representatives and reductions | [`extendRainbow`, `repSize`, `mergeColors`](Papers/arxiv_2612_35802/Finite.lean), [deletion](Papers/arxiv_2612_35802/Deletion.lean), [`sandwich`, `reserveEdge`, `concatenate`](Papers/arxiv_2612_35802/Packing.lean) |
| Section 2, Lemmas 2.1–2.3 and Corollary 2.4 (pp. 6–8) | [`cliqueKLower`, `cliqueCLower`, `linearLower`, `pairLower`](Papers/arxiv_2612_35802/Lower.lean) |
| Section 3, Theorem 3.1 (p. 8) | [`twoPaths`](Papers/arxiv_2612_35802/Pairs.lean) |
| Section 3.1, Lemmas 3.2–3.3 (pp. 11, 16) | [`cycleSplitting`, `evenExchange`](Papers/arxiv_2612_35802/Cycles.lean) |
| Section 3.2, Lemmas 3.4–3.5 (pp. 18–19) | [`forceLongPath`, `splitLongPath`](Papers/arxiv_2612_35802/LongPath.lean) |
| Section 4, Theorem 4.1 (p. 21) and Lemma 4.2 (p. 30) | [`isolatedForest`](Papers/arxiv_2612_35802/Blocks.lean), [spanning proof](Papers/arxiv_2612_35802/Spanning.lean), [`forceD`](Papers/arxiv_2612_35802/LongPath.lean) |
| Appendix A, Theorem A.1 (p. 31) | [`yuanEvenPath`](Papers/arxiv_2612_35802/Appendix.lean), [initial cases](Papers/arxiv_2612_35802/PathBase.lean), [equality analysis](Papers/arxiv_2612_35802/Equality.lean) |
| Supporting results | [`partitionFormula`, `kopylovCycle`, `woodall`](Papers/arxiv_2612_35802/Bounds.lean), [`fklvStability`](Papers/arxiv_2612_35802/Stability.lean), [`cycleFormula`, `cycleSmallValues`, `suzukiForest`](Papers/arxiv_2612_35802/Inputs.lean) |

## Formalization Notes

- `linear_guard` proves $\binom{m-1}{2}\le (m-2)n$. This justifies the order of subtraction and addition in the numerical formulas. The hypotheses of Theorem 1.1 imply $m\ge2$.
- In [Graph](Papers/arxiv_2612_35802/Graph.lean), `everyMin` quantifies over **every** representative. `hostColor` tests a complete-host edge independently of its presence in a representative. Lemmas 3.2–3.3 use the critical coloring from the surrounding proof. Lemma 4.2 requires $n>2m$.
- Theorem 4.1 allows a single component. The maximum of an empty feasible set is extended by zero, including the single-edge pattern. Theorem 1.1 has an attaining coloring in every case.
- The depth-first search estimate following (4.4) on p. 28 uses a positive path parameter. The helper `outsideSearch` states $1\le m$ explicitly, implied by its application. At zero a nonempty path of order zero is impossible and the depth bound would fail. This guard is local to that argument.

## Verification

Use Lean 4.37.0 and the pinned PaperLib v4.37.0. Run these commands from this directory.

```sh
lake exe cache get
lake build --no-ansi -q
python3 .lake/packages/PaperLib/scripts/period_ci.py check-static --paper-dir .
python3 .lake/packages/PaperLib/scripts/period_ci.py audit --paper-dir .
```

The audit covers the full module tree, including the separately proved citations in `Inputs`. The proofs use only `propext`, `Classical.choice` and `Quot.sound`.

## Source & Attribution

Duo-Lei Wang, *Anti-Ramsey Numbers of Linear Forests with Even-Order Paths*, [arXiv:2612.35802v1](https://arxiv.org/abs/2612.35802v1), 16 December 2026, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The 39-page [v1 PDF](https://arxiv.org/pdf/2612.35802v1) prints the title *Anti-Ramsey Numbers of Disjoint Even-Order Paths*. The metadata title is used here.

This package adapts the author's [companion Lean proof](https://github.com/linmuidanya/even-forest-lean/tree/9a969f527ebd725c7401e3369b31a91b4520e416) with his authorization. It migrates the proofs to the Formal Papers namespace and module system, scopes simplification rules, documents definitions, and adds a graph-level formulation with equivalence proofs. AI assistance was used in the companion and this adaptation. The review recorded in the metadata is an agent review.

Copyright 2026 Duo-Lei Wang. The contributed Lean code and documentation are released under the [Apache License 2.0](LICENSE). The paper retains its CC BY 4.0 license.
