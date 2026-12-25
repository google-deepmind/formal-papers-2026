# The lower bound theorem for cubical polytopes

Caius Folkerts, [*The lower bound theorem for cubical polytopes*][a1], [arXiv:2612.40165v1, 24 December 2026](https://arxiv.org/abs/2612.40165v1). This formalisation follows [v1](formalization.yaml).

**Abstract:** In 1993 Jockusch conjectured that the face numbers of stacked cubical polytopes give lower bounds for the number of $i$-faces of a cubical $d$-polytope $P$ with $n$ vertices. This is known as the Cubical Lower Bound Conjecture. We prove this conjecture and show that if $d\geq4$ and equality holds for some $1\leq i\leq d-1$, then $P$ is stacked cubical. The lower bounds hold more generally for closed connected cubical homology $(d-1)$-manifolds, $d\geq4$.

## Main results

| Paper | Result | Lean |
| --- | --- | --- |
| [Theorem 1.1, p. 1][a1] | The Cubical Lower Bound Conjecture for edges, with equality characterised for $d\ge 4$ | [`edge_lower_bound`](Papers/arxiv_2612_40165/Main.lean#L48), [`edge_equality_iff_stacked`](Papers/arxiv_2612_40165/Main.lean#L53) |
| [Corollary 3.3, p. 6][a6] and [Corollary 4.5, p. 12][a12] | Refinement by the difference in colour class sizes, with its equality case | [`refined_edge_bound`](Papers/arxiv_2612_40165/Main.lean#L60) |
| [Theorem 5.1, p. 13][a13] | Cubical Lower Bound Theorem for all face numbers. For $d\ge 4$, equality in any one bound characterises stacked cubical polytopes. | [`face_lower_bound`](Papers/arxiv_2612_40165/Main.lean#L70), [`facet_lower_bound`](Papers/arxiv_2612_40165/Main.lean#L79) |
| [Theorem 5.2, p. 14][a14] | More generally for closed connected cubical homology manifolds, with separate bounds for bipartite and nonbipartite graphs | [`manifold_face_bounds`](Papers/arxiv_2612_40165/Main.lean#L90) |
| [Corollary 5.3, p. 15][a15] | Adding $2^{d-1}-d$ edges within any prescribed facet suffices for $(1,d)$-rigidity | [`facet_augmentation`](Papers/arxiv_2612_40165/Main.lean#L100) |
| [Corollary 5.4, p. 16][a16] | The closed cone of cubical $g$-vectors in dimension seven is $\mathbb R^3_{\ge 0}$ | [`closed_cone_seven`](Papers/arxiv_2612_40165/Main.lean#L110) |

## Formalization Notes

In `ConvexPolytope n`, `n` is the ambient dimension. The paper’s $d$ is `P.dim` and its $n$ is `P.vertices.card`.

## Source & Attribution

This package builds on Caius Folkerts’s [companion Lean project](https://github.com/caiusdfolkerts/research/tree/4b455f80df437627864bbf3b44ccd44e03a92de8/cubical_lower_bound) and [v9 snapshot](https://github.com/caiusfolkerts/cubical_lower_bound/tree/99eebcc7ea45b1bc2638160db1100941a4ff77a9). [Palomar v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-06-000027&version=1) checked 25 declarations in that snapshot, including the lower bounds and sharpness for stacked examples. The converse, the full manifold bounds and Corollaries 5.3 and 5.4 are proved here. See [third-party credits](THIRD_PARTY.md).

## Building

The package pins Lean 4.37.0 and [PaperLib v4.37.0](https://github.com/google-deepmind/formal-papers/tree/7f25530861ff70bbdf0eaaf1e2710275dd63c378). Run the following from `arxiv/2612.40165/`.

```sh
lake exe cache get
lake build
lake exe axioms --root Papers
```

The proofs use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

[a1]: https://arxiv.org/pdf/2612.40165v1#page=1
[a6]: https://arxiv.org/pdf/2612.40165v1#page=6
[a12]: https://arxiv.org/pdf/2612.40165v1#page=12
[a13]: https://arxiv.org/pdf/2612.40165v1#page=13
[a14]: https://arxiv.org/pdf/2612.40165v1#page=14
[a15]: https://arxiv.org/pdf/2612.40165v1#page=15
[a16]: https://arxiv.org/pdf/2612.40165v1#page=16
