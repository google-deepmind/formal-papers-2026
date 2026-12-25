# The lower bound theorem for cubical polytopes

**Paper:** Caius Folkerts, [*The lower bound theorem for cubical polytopes*][a1], [arXiv:2612.40165v1, 24 December 2026](https://arxiv.org/abs/2612.40165v1).

**Abstract:** In 1993 Jockusch conjectured that the face numbers of stacked cubical polytopes give lower bounds for the number of $i$-faces of a cubical $d$-polytope $P$ with $n$ vertices. This is known as the Cubical Lower Bound Conjecture. We prove this conjecture and show that if $d\geq4$ and equality holds for some $1\leq i\leq d-1$, then $P$ is stacked cubical. The lower bounds hold more generally for closed connected cubical homology $(d-1)$-manifolds, $d\geq4$.

**Start here:** [Theorem 1.1, p. 1][a1] → [`Papers.arxiv_2612_40165.edge_lower_bound`](Papers/arxiv_2612_40165/Main.lean#L48) and [`Papers.arxiv_2612_40165.edge_equality_iff_stacked`](Papers/arxiv_2612_40165/Main.lean#L53) in [Main.lean](Papers/arxiv_2612_40165/Main.lean). [Build instructions](#building) · [Package metadata](formalization.yaml)

## Main results

As Jockusch observed, it suffices to count edges. Summing the simplicial lower bounds over the vertex figures gives all the other inequalities. If the edge bound is strict, so are the others. Thus for $d\ge 4$, even equality in the facet bound alone forces stackedness.

| Paper | Result | Lean |
| --- | --- | --- |
| [Theorem 1.1, p. 1][a1] | The edge bound and its equality case | [`edge_lower_bound`](Papers/arxiv_2612_40165/Main.lean#L48-L57) |
| [Corollary 3.3, p. 6][a6] and [Corollary 4.5, p. 12][a12] | Refinement by the difference in colour class sizes, with its equality case | [`refined_edge_bound`](Papers/arxiv_2612_40165/Main.lean#L60) |
| [Theorem 5.1, p. 13][a13] | All face numbers, with equality at any single rank | [`face_lower_bound`](Papers/arxiv_2612_40165/Main.lean#L70), [`facet_lower_bound`](Papers/arxiv_2612_40165/Main.lean#L79) |
| [Theorem 5.2, p. 14][a14] | Closed connected cubical homology manifolds, with separate bounds for bipartite and nonbipartite graphs | [`manifold_face_bounds`](Papers/arxiv_2612_40165/Main.lean#L90) |
| [Corollary 5.3, p. 15][a15] | Adding $2^{d-1}-d$ edges within any prescribed facet suffices for $(1,d)$-rigidity | [`facet_augmentation`](Papers/arxiv_2612_40165/Main.lean#L100) |
| [Corollary 5.4, p. 16][a16] | The closed cone of cubical $g$-vectors in dimension seven is $\mathbb R^3_{\ge 0}$ | [`closed_cone_seven`](Papers/arxiv_2612_40165/Main.lean#L110) |

For the equality case in [§4](https://arxiv.org/pdf/2612.40165v1#page=7), the step that needs a separate argument in [dimension four](Papers/arxiv_2612_40165/Equality/MissingSubcomplex.lean#L63) is finding a missing facet unless the polytope is itself a cube. Once we have one, we can [cut along it](Papers/arxiv_2612_40165/Equality/MissingSubcomplex.lean#L99). Both pieces still attain equality. Choosing a piece with as few vertices as possible lets us [cut off a single cube](Papers/arxiv_2612_40165/Equality/CubePiece.lean#L43) and proceed by induction.

Which points on the boundary of this cone occur as the $g$-vector of a single polytope?
As the paper explains on [p. 16][a16], the intersection with $g_2^c=0$ is a quadrant, but the only vectors [attained on this facet](Papers/arxiv_2612_40165/Main.lean#L114) are $(64t,0,0)$ for $t\in\mathbb N$.
Only the facet $g_3^c=0$ [contains an attained vector in its relative interior](Papers/arxiv_2612_40165/ConeSeven/Corollary.lean#L69).
The [example of Blind and Blind](Papers/arxiv_2612_40165/ConeSeven/ElementaryCounts.lean#L147) gives $(96,32,0)$.

## Formalization Notes

In `ConvexPolytope n`, `n` is the ambient dimension. The paper’s $d$ is `P.dim` and its $n$ is `P.vertices.card`.
The [definition of stacking](Papers/arxiv_2612_40165/Equality/GeometricStack.lean#L52) uses the given realisation. The two polytopes meet in a common facet, their union is convex and every other facet remains a facet. For $d\ge4$ this is [equivalent to the face-poset definition](Papers/arxiv_2612_40165/Equality/StackingEquivalence.lean#L111).

The proof uses rigidity twice. [Theorem 2.1](Papers/arxiv_2612_40165/Rigidity/DehnWhiteley.lean#L41) concerns the actual vertex positions of a simplicial polytope. In [Proposition 3.2](Papers/arxiv_2612_40165/Equality/IndependentFacets.lean#L94) the parameters of the bipartite motion are generic, meaning that their coordinates are algebraically independent over $\mathbb Q$.

The [definition of a homology manifold](Papers/arxiv_2612_40165/Manifolds/HomologyManifold.lean#L40) allows any coefficient field. Lean uses cohomology of the order complexes of the links. Over a field these finite complexes have the same Betti numbers in homology and cohomology.

## Source & Attribution

The proofs build on Caius Folkerts’s [Lean project](https://github.com/caiusdfolkerts/research/tree/4b455f80df437627864bbf3b44ccd44e03a92de8/cubical_lower_bound) and [v9 snapshot](https://github.com/caiusfolkerts/cubical_lower_bound/tree/99eebcc7ea45b1bc2638160db1100941a4ff77a9).
[Palomar v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-06-000027&version=1) checked 25 declarations at that revision, including the lower bounds and sharpness for stacked examples.
This package adds the converse, the full manifold bounds, Corollary 5.3 and both inclusions in Corollary 5.4.
OpenAI Codex assisted with the port, proofs, documentation and checks. See [third-party credits](THIRD_PARTY.md) and the [Apache-2.0 licence](LICENSE).

## Building

The package pins Lean 4.37.0 and [PaperLib v4.37.0](https://github.com/google-deepmind/formal-papers/tree/7f25530861ff70bbdf0eaaf1e2710275dd63c378). Run the following from `arxiv/2612.40165/`.

```sh
lake exe cache get
lake build
lake exe axioms --root Papers
```

The proofs use only `propext`, `Classical.choice` and `Quot.sound`.

[a1]: https://arxiv.org/pdf/2612.40165v1#page=1
[a6]: https://arxiv.org/pdf/2612.40165v1#page=6
[a12]: https://arxiv.org/pdf/2612.40165v1#page=12
[a13]: https://arxiv.org/pdf/2612.40165v1#page=13
[a14]: https://arxiv.org/pdf/2612.40165v1#page=14
[a15]: https://arxiv.org/pdf/2612.40165v1#page=15
[a16]: https://arxiv.org/pdf/2612.40165v1#page=16
