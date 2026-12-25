# The lower bound theorem for cubical polytopes

**Source** — Caius Folkerts, [*The lower bound theorem for cubical polytopes*][a1], [arXiv:2612.40165v1, 24 December 2026](https://arxiv.org/abs/2612.40165v1). All statements and page references follow [this version](formalization.yaml).

**Main result** — Every cubical $d$-polytope with $n$ vertices has at least $(d+1)n/2-2^{d-1}$ edges for $d\ge3$, and for $d\ge4$ equality holds exactly for stacked cubical polytopes.

**Start here** — [Theorem 1.1, p. 1][a1] → [`Papers.arxiv_2612_40165.edge_lower_bound`](Papers/arxiv_2612_40165/Main.lean#L48) and [`Papers.arxiv_2612_40165.edge_equality_iff_stacked`](Papers/arxiv_2612_40165/Main.lean#L53) in [Main.lean](Papers/arxiv_2612_40165/Main.lean). [Build and audit commands](#build-and-audit).

**Coverage** — [Palomar 12-06-000027 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-06-000027&version=1) checked [25 declarations](#prior-palomar-comparison) at [the v9 revision](https://github.com/caiusfolkerts/cubical_lower_bound/tree/99eebcc7ea45b1bc2638160db1100941a4ff77a9), including lower bounds and sharpness for stacked examples. This package proves the converse, equality in any single face bound including facets, the two homology manifold cases, sharp facet augmentation and both inclusions for the closed cone in dimension seven. It also proves the [closing assertions on p. 16][a16], including the example $(96,32,0)$ and the [classification of facets containing a cubical $g$-vector in their relative interior](Papers/arxiv_2612_40165/ConeSeven/Corollary.lean#L69).

## Argument

1. Restrict a bipartite infinitesimal motion to one facet. Rigidity of the vertex figures makes restriction injective. The facet motion space has dimension $2^{d-1}$. Counting equations with each assignment of the two colours gives the edge bound and its refinement.
2. At equality the equations are independent and every facet motion extends. Counting restrictions around one vertex forces four-cycles to be squares. Either the polytope is a cube or a missing facet cuts it into smaller pieces that still attain equality. Removing a cube and inducting on the remaining piece gives a sequence of convex stackings.
3. Count incident vertex–face pairs and sum the simplicial bounds over the vertex figures. Equality at a single rank forces equality for edges. For manifolds the analogous argument uses simplicial links, passing to a connected two-sheeted cover when the graph has no two-colouring.
4. In dimension seven bound the three cubical differences using the minimum vertex count, the edge theorem and the simplicial $g$-theorem. Explicit families of cubical polytopes yield all three coordinate rays after taking limits.

## Correspondence

Page numbers refer to the [arXiv v1 PDF][a1]. Here $d$ denotes intrinsic dimension and $n=f_0$.

### The edge theorem and prerequisites

| Paper result and pages | Lean declaration | What to check |
| --- | --- | --- |
| Theorem 1.1, (1.1) · [p. 1][a1] | [`Papers.arxiv_2612_40165.edge_lower_bound`](Papers/arxiv_2612_40165/Main.lean#L48) | The input is a [cubical](Papers/arxiv_2612_40165/Geometry/Cubical.lean#L54) convex polytope of intrinsic dimension $d\ge 3$. |
| Theorem 1.1, equality · [p. 1][a1] | [`Papers.arxiv_2612_40165.edge_equality_iff_stacked`](Papers/arxiv_2612_40165/Main.lean#L53) | Both implications for $d\ge 4$, using the actual convex union at every step. |
| Three dimensions · [p. 14][a14] | [`Papers.arxiv_2612_40165.PolytopeGeometry.IsCubical.equalities_three`](Papers/arxiv_2612_40165/Equality/DisplayedBounds.lean#L41) | For $d=3$, every cubical polytope satisfies $f_1=2n-4$ and $f_2=n-2$. |
| §2, stacking · [p. 3][a3] | [`Papers.arxiv_2612_40165.PolytopeGeometry.CubeStacking`](Papers/arxiv_2612_40165/Equality/GeometricStack.lean#L52) | The common facet is the whole intersection. The union is convex and keeps all other facets. Iteration starts with a [combinatorial cube](Papers/arxiv_2612_40165/Equality/GeometricStack.lean#L75). |
| §2, equivalence · [p. 3][a3] | [`Papers.arxiv_2612_40165.PolytopeGeometry.stacked_iff_geometrically_stacked`](Papers/arxiv_2612_40165/Equality/StackingEquivalence.lean#L111) | For $d\ge4$ the [face-poset version](Papers/arxiv_2612_40165/Stacking/Cubical.lean#L94) is equivalent to geometric stacking in the given realization. |
| Vertex figures, (2.1) · [p. 3][a3] | [`Papers.arxiv_2612_40165.PolytopeGeometry.DatiFetta.faceNumber_eq_incidentFaceNumber`](Papers/arxiv_2612_40165/Geometry/VertexSliceCounts.lean#L110) | An $(i-1)$-face of the slice corresponds to an incident $i$-face. [Sum over vertices](Papers/arxiv_2612_40165/Geometry/FaceIncidence.lean#L95) and use [the cube count](Papers/arxiv_2612_40165/Cube/FaceCounts.lean#L125). For $i=0$ each vertex contributes one. |
| §2, parity · [p. 3][a3] | [`Papers.arxiv_2612_40165.Cubical.PL.CubeComplex.bipartite_of_vanishing_first_homology`](Papers/arxiv_2612_40165/Manifolds/Parity.lean#L91) | The square-boundary argument over $\mathbf F_2$ yields a two-colouring. The [polytope case](Papers/arxiv_2612_40165/Cube/FaceGeometry.lean#L160) holds for $d\ge3$. |
| (2.2), Theorem 2.1 · [p. 4][a4] | [`Papers.arxiv_2612_40165.PolytopeGeometry.IsSimplicial.dehn_whiteley`](Papers/arxiv_2612_40165/Rigidity/DehnWhiteley.lean#L41) | The vertices occupy their given positions in $\mathbb R^k$, with $k\ge3$. [Vanishing on a facet](Papers/arxiv_2612_40165/Rigidity/DehnWhiteley.lean#L70) forces the motion to vanish. |
| Bipartite motions, (2.3) · [p. 4][a4] | [`Papers.arxiv_2612_40165.Cubical.Bipartite.normalized_equations_iff`](Papers/arxiv_2612_40165/Rigidity/RigidityGenericity.lean#L216) | For $t_b\ne0$, set $u_b=x_b/t_b$ to obtain $p_w\cdot u_b+s_w=0$. See the [generic criterion](Papers/arxiv_2612_40165/Rigidity/RigidityGenericity.lean#L246) and [existence of good placements](Papers/arxiv_2612_40165/Rigidity/RigidityGenericity.lean#L202). |
| §2, genericity · [p. 4][a4] | [`Papers.arxiv_2612_40165.Cubical.exists_independent_tuple`](Papers/arxiv_2612_40165/Rigidity/IndependentParameters.lean#L37) | Every finite set of coordinates admits a real tuple algebraically independent over $\mathbb Q$. |

### The edge proof and the elementary examples

| Paper result and pages | Lean declaration | What to check |
| --- | --- | --- |
| Lemma 3.1, (3.1)–(3.2) · [p. 5][a5] | [`Papers.arxiv_2612_40165.PolytopeGeometry.IsCubical.any_pins_at_independent`](Papers/arxiv_2612_40165/Equality/IndependentPins.lean#L83) | At each white vertex, [any $d-1$ distinct neighbours](Papers/arxiv_2612_40165/Equality/FourMotion.lean#L77) suffice. This includes the facet pins and the arbitrary triple when $d=4$. |
| Proposition 3.2 · [p. 6][a6] | [`Papers.arxiv_2612_40165.PolytopeGeometry.IsCubical.facet_determination_at_independent`](Papers/arxiv_2612_40165/Equality/IndependentFacets.lean#L94) | For every algebraically independent tuple over $\mathbb Q$, restriction to each facet is injective and its target has dimension $2^{d-1}$. |
| The asymmetric count, (3.3) · [p. 6][a6] | [`Papers.arxiv_2612_40165.PolytopeGeometry.IsCubical.asymmetric_edge_bound`](Papers/arxiv_2612_40165/EdgeBound/HigherDimensions.lean#L42) | Bound $d\#B+\#W-f_1$ by $2^{d-1}$, then [average](Papers/arxiv_2612_40165/Rigidity/Counting.lean#L70) with the colours exchanged. |
| Sharpness under stacking · [p. 6][a6] | [`Papers.arxiv_2612_40165.PolytopeGeometry.IsStackedCubical.edge_equality_real`](Papers/arxiv_2612_40165/Stacking/SharpnessReal.lean#L38) | Each step adds $2^{d-1}$ [vertices](Papers/arxiv_2612_40165/Stacking/Sharpness.lean#L56) and $(d+1)2^{d-2}$ [edges](Papers/arxiv_2612_40165/Stacking/Sharpness.lean#L64). |
| Corollary 3.3, (3.4) · [p. 6][a6] | [`Papers.arxiv_2612_40165.refined_edge_bound`](Papers/arxiv_2612_40165/Main.lean#L60) | Taking the larger bound adds $(d-1)\Delta/2$ to (1.1). Here $\Delta$ is the absolute difference in class sizes. |
| Even dimension · [p. 7][a7] | [`Papers.arxiv_2612_40165.PolytopeGeometry.IsCubical.balanced_of_even`](Papers/arxiv_2612_40165/Equality/Balance.lean#L113) | For even $d\ge4$ the two colour classes have equal size. |
| Blind–Blind example $P_4$ · [p. 7][a7] | [`Papers.arxiv_2612_40165.Cubical.ConeSeven.ElementaryFive.four_example`](Papers/arxiv_2612_40165/Equality/BlindExamples.lean#L59) | Face vector $(62,180,210,120,30)$, $\Delta=0$, bound $170$. The [face test](Papers/arxiv_2612_40165/Equality/BlindColours.lean#L90) uses the manuscript labels. |
| Blind–Blind example $P_5$ · [p. 7][a7] | [`Papers.arxiv_2612_40165.Cubical.ConeSeven.ElementaryFive.five_example`](Papers/arxiv_2612_40165/Equality/BlindExamples.lean#L71) | Same face vector, $\Delta=2$, bound $174$. Complementing all six bits [preserves parity](Papers/arxiv_2612_40165/Equality/BlindColours.lean#L95). |

### The equality proof

| Paper result and pages | Lean declaration | What to check |
| --- | --- | --- |
| Sharpness in (3.3) · [p. 7][a7] | [`Papers.arxiv_2612_40165.PolytopeGeometry.SharpColour.system_at_independent`](Papers/arxiv_2612_40165/Equality/IndependentFacets.lean#L111) | Equality for one orientation gives [independent equations and extension from every facet](Papers/arxiv_2612_40165/Equality/Neighborhood.lean#L43). Equality in (1.1) gives [both orientations](Papers/arxiv_2612_40165/Equality/SharpSystem.lean#L56). |
| Restrictions, (4.1) · [p. 7][a7] | [`Papers.arxiv_2612_40165.Cubical.Bipartite.projection_inequality`](Papers/arxiv_2612_40165/Equality/GraphProjection.lean#L86) | Eliminating a white scalar contributes one fewer condition than its number of incidences with $S$. |
| Lemma 4.1, vertex figures · [p. 8][a8] | [`Papers.arxiv_2612_40165.PolytopeGeometry.IsCubical.sharp_white_figure`](Papers/arxiv_2612_40165/Equality/SharpFigures.lean#L42) | The simplicial $g_2(L_w)$ vanishes and $\dim U(N(w))=1+\binom d2$. |
| Lemma 4.1, graph · [p. 8][a8] | [`Papers.arxiv_2612_40165.PolytopeGeometry.SharpColour.graph`](Papers/arxiv_2612_40165/Equality/SharpFigures.lean#L69) | Every four-cycle bounds a square. Two distinct vertices have at most two common neighbours. |
| Lemma 4.2, $d=4$ · [pp. 9–10][a9] | [`Papers.arxiv_2612_40165.PolytopeGeometry.SharpEdge.distinct_missing_facets_four`](Papers/arxiv_2612_40165/Equality/MissingSubcomplex.lean#L63) | At least $\deg(w)-4$ distinct [missing facets](Papers/arxiv_2612_40165/Equality/Subcomplex.lean#L58) contain $w$. Counting images of subcomplexes avoids counting their labellings. |
| Lemma 4.3, $d\ge5$ · [pp. 10–11][a10] | [`Papers.arxiv_2612_40165.PolytopeGeometry.IsSimplicial.sparse_clique`](Papers/arxiv_2612_40165/Equality/SimplicialLinks.lean#L141) | A clique of at most $d-2$ vertices of the sparse $(d-1)$-dimensional figure lies in a facet and hence spans a face. |
| Lemma 4.3, cube case · [pp. 10–11][a10] | [`Papers.arxiv_2612_40165.PolytopeGeometry.SharpEdge.cube_of_no_missing_subcomplex`](Papers/arxiv_2612_40165/Equality/MissingSubcomplex.lean#L91) | At equality, absence of any missing facet forces a cube. The dimension-four input is Lemma 4.2. |
| Lemma 4.4, cut · [pp. 11–12][a11] | [`Papers.arxiv_2612_40165.PolytopeGeometry.BoundaryCopy.Missing.cut`](Papers/arxiv_2612_40165/Equality/MissingSubcomplex.lean#L99) | The hull of the given boundary is the full affine section. Both pieces are smaller, cubical, and share this facet. [The second cubical difference is additive](Papers/arxiv_2612_40165/Equality/MissingFacet.lean#L64). |
| Theorem 1.1, removing a cube · [p. 12][a12] | [`Papers.arxiv_2612_40165.PolytopeGeometry.SharpEdge.cube_or_cube_piece`](Papers/arxiv_2612_40165/Equality/CubePiece.lean#L43) | A piece with the fewest vertices among all such cuts is a cube. A further cut would give a smaller piece. |
| Theorem 1.1, induction · [p. 12][a12] | [`Papers.arxiv_2612_40165.PolytopeGeometry.SharpEdge.geometrically_stacked`](Papers/arxiv_2612_40165/Equality/StackingEquivalence.lean#L97) | Induct on the other piece, then [stack back the cube](Papers/arxiv_2612_40165/Equality/StackingEquivalence.lean#L79). Convexity holds after every step. |
| Corollary 4.5 · [pp. 12–13][a12] | [`Papers.arxiv_2612_40165.PolytopeGeometry.IsCubical.refined_edge_equality_iff_stacked`](Papers/arxiv_2612_40165/Equality/RefinedEquality.lean#L42) | [One sharp orientation forces balance](Papers/arxiv_2612_40165/Equality/Balance.lean#L70), so equality in (3.4) implies equality in (1.1). |

### Face bounds, manifolds and augmentation

With $C=2^d$ the two bounds are

$$
\begin{aligned}
2^i f_i &\ge \left[\binom di+\binom{d-1}{i-1}\right]n-\binom{d-1}{i-1}C
&& (1\le i\le d-2),\\
2^{d-1}f_{d-1} &\ge 2(d-1)n-(d-2)C.
\end{aligned}
$$

For the improved bounds, [FaceBounds](Papers/arxiv_2612_40165/Manifolds/ManifoldBounds.lean#L44) keeps $C$ as a base and a gain. Lean moves the gain to the left before comparing natural numbers, so the expression $2^d-(d-1)\Delta$ is never truncated at zero. The polytope bounds hold for $d\ge3$. The refined bounds, the stacking characterization and the manifold theorem use $d\ge4$.

| Paper result and pages | Lean declaration | What to check |
| --- | --- | --- |
| Theorem 5.1, (5.1) · [pp. 13–14][a13] | [`Papers.arxiv_2612_40165.face_lower_bound`](Papers/arxiv_2612_40165/Main.lean#L70) | Each $1\le i\le d-2$ stands alone. The [incidence count](Papers/arxiv_2612_40165/FaceBounds/VertexFigures.lean#L50) gives [edge equality from equality at this rank](Papers/arxiv_2612_40165/Equality/SharpCounts.lean#L36). |
| Theorem 5.1, (5.2) · [pp. 13–14][a13] | [`Papers.arxiv_2612_40165.facet_lower_bound`](Papers/arxiv_2612_40165/Main.lean#L79) | The [facet count](Papers/arxiv_2612_40165/FaceBounds/VertexFigures.lean#L82) gives [edge equality from facet equality alone](Papers/arxiv_2612_40165/Equality/SharpCounts.lean#L66). |
| Theorem 5.1, strengthened (5.1) · [pp. 13–14][a13] | [`Papers.arxiv_2612_40165.PolytopeGeometry.IsCubical.refined_face_equality_iff_stacked`](Papers/arxiv_2612_40165/Equality/RefinedEquality.lean#L56) | [Improved bound](Papers/arxiv_2612_40165/FaceBounds/AllRanks.lean#L152) with $C=2^d-(d-1)\Delta$. Corollary 4.5 supplies the equality case. |
| Theorem 5.1, strengthened (5.2) · [pp. 13–14][a13] | [`Papers.arxiv_2612_40165.PolytopeGeometry.IsCubical.refined_facet_equality_iff_stacked`](Papers/arxiv_2612_40165/Equality/RefinedEquality.lean#L74) | The [improved facet bound](Papers/arxiv_2612_40165/FaceBounds/AllRanks.lean#L186) has the same equality case. |
| Theorem 5.2, both formulas · [pp. 14–15][a14] | [`Papers.arxiv_2612_40165.manifold_face_bounds`](Papers/arxiv_2612_40165/Main.lean#L90) | Every connected [closed cubical homology $(d-1)$-manifold](Papers/arxiv_2612_40165/Manifolds/HomologyManifold.lean#L40) over any field, $d\ge4$. The common bound uses $C=2^d$. |
| Theorem 5.2, bipartite · [pp. 14–15][a14] | [`Papers.arxiv_2612_40165.Cubical.PL.CubeComplex.IsClosedHomologyManifold.bipartite_face_bounds`](Papers/arxiv_2612_40165/Manifolds/ManifoldBounds.lean#L114) | Every proper two-colouring gives $C=2^d-(d-1)\Delta$. The proof derives [rigidity of the links](Papers/arxiv_2612_40165/Manifolds/ManifoldLinks.lean#L236). |
| Theorem 5.2, nonbipartite · [pp. 14–15][a14] | [`Papers.arxiv_2612_40165.Cubical.PL.CubeComplex.IsClosedHomologyManifold.nonbipartite_face_bounds`](Papers/arxiv_2612_40165/Manifolds/ManifoldBounds.lean#L122) | Use $C=2^{d-1}$. The double cover is [connected](Papers/arxiv_2612_40165/Manifolds/ColourCoverConnected.lean#L162), [preserves the links](Papers/arxiv_2612_40165/Manifolds/ColourCoverLinks.lean#L125) and [doubles every face number](Papers/arxiv_2612_40165/Manifolds/ColourCoverLinks.lean#L112). |
| Corollary 5.3 · [p. 15][a15] | [`Papers.arxiv_2612_40165.facet_augmentation`](Papers/arxiv_2612_40165/Main.lean#L100) | Add exactly $2^{d-1}-d$ distinct black–white nonedges inside any prescribed facet for $(1,d)$-rigidity. See also the [version for a given colouring](Papers/arxiv_2612_40165/Manifolds/FacetAugmentation.lean#L45). |
| Sharpness of Corollary 5.3 · [pp. 15–16][a15] | [`Papers.arxiv_2612_40165.PolytopeGeometry.IsStackedCubical.least_rigid_augmentation`](Papers/arxiv_2612_40165/Manifolds/FacetAugmentation.lean#L106) | For a stacked polytope no smaller number suffices, even if the added edges can lie anywhere in the graph. |

### The closed cone and actual generators

[Conjecture 1.2, p. 2][a2] concerns all dimensions. [Corollary 5.4, p. 16][a16] proves the case $d=7$. The [second cubical difference](Papers/arxiv_2612_40165/ConeSeven/Coordinates.lean#L56) is $2f_1-(d+1)f_0+2^d$, so its nonnegativity follows from (1.1). The last part of p. 16 distinguishes points of the closed cone from vectors attained by individual polytopes.

For $N$ vertices, $E$ edges and $S$ squares, [the three coordinates](Papers/arxiv_2612_40165/ConeSeven/Seven.lean#L43) are

$$
(g_1^c,g_2^c,g_3^c)=(N-128,\;2E-8N+128,\;4S-14E+29N-128).
$$

The coordinate indices in Lean are $0,1,2$. In particular, `x 1 = 0` cuts out the **second** coordinate facet. The closure is taken in the usual topology on the space of triples.

| Paper result and pages | Lean declaration | What to check |
| --- | --- | --- |
| Corollary 5.4 · [p. 16][a16] | [`Papers.arxiv_2612_40165.closed_cone_seven`](Papers/arxiv_2612_40165/Main.lean#L110) | [The cone](Papers/arxiv_2612_40165/ConeSeven/Seven.lean#L50) is the [closed conic hull](Papers/arxiv_2612_40165/ConeSeven/ClosedCone.lean#L44) of [actual generators](Papers/arxiv_2612_40165/ConeSeven/Seven.lean#L46) in $\mathbb R^3$. |
| First coordinate · [p. 16][a16] | [`Papers.arxiv_2612_40165.PolytopeGeometry.IsCubical.first_nonneg`](Papers/arxiv_2612_40165/ConeSeven/Seven.lean#L69) | The [minimum vertex count](Papers/arxiv_2612_40165/ConeSeven/VertexMinimum.lean#L174) gives $f_0\ge128$, with [equality only for the cube](Papers/arxiv_2612_40165/ConeSeven/VertexMinimum.lean#L183). |
| Second coordinate · [p. 16][a16] | [`Papers.arxiv_2612_40165.PolytopeGeometry.IsCubical.second_nonneg`](Papers/arxiv_2612_40165/ConeSeven/Seven.lean#L77) | Theorem 1.1 at $d=7$ gives $2f_1-8f_0+128\ge0$. |
| Hetyei and Klee, (5.3) · [p. 16][a16] | [`Papers.arxiv_2612_40165.PolytopeGeometry.IsCubical.link_g`](Papers/arxiv_2612_40165/ConeSeven/LinkSums.lean#L62) | Subtract consecutive instances of [Hetyei’s formula](Papers/arxiv_2612_40165/ConeSeven/LinkSums.lean#L43) to get $g_j^c+g_{j+1}^c=\sum_v g_j(L_v)$. |
| Third coordinate · [p. 16][a16] | [`Papers.arxiv_2612_40165.PolytopeGeometry.IsCubical.third_nonneg`](Papers/arxiv_2612_40165/ConeSeven/UpperInclusion.lean#L83) | [$h_4^c=h_3^c$](Papers/arxiv_2612_40165/ConeSeven/UpperInclusion.lean#L66) gives [$g_3^c=\sum_v g_3(L_v)$](Papers/arxiv_2612_40165/ConeSeven/UpperInclusion.lean#L74). Each summand is nonnegative by [simplicial unimodality](Papers/arxiv_2612_40165/ConeSeven/SimplicialG.lean#L90). |
| Cone inside orthant · [p. 16][a16] | [`Papers.arxiv_2612_40165.PolytopeGeometry.cubicalConeSeven_le_orthant`](Papers/arxiv_2612_40165/ConeSeven/UpperInclusion.lean#L108) | The three inequalities persist under nonnegative linear combinations and limits. |
| Orthant inside cone · [p. 16][a16] | [`Papers.arxiv_2612_40165.Cubical.ConeSeven.AKN.orthant_le_cubicalConeSeven`](Papers/arxiv_2612_40165/ConeSeven/Rays.lean#L155) | The Adin–Kalmanovich–Nevo inclusion follows from [frusta](Papers/arxiv_2612_40165/ConeSeven/FrustumCounts.lean#L186) and the [quadratic](Papers/arxiv_2612_40165/ConeSeven/DeformedCounts.lean#L101) and [quartic](Papers/arxiv_2612_40165/ConeSeven/DeformedCounts.lean#L110) families of projected cubes. |
| Parity check · [p. 16][a16] | [`Papers.arxiv_2612_40165.PolytopeGeometry.IsCubical.dimension_six`](Papers/arxiv_2612_40165/ConeSeven/UpperInclusion.lean#L96) | For $d=6$ and $j=3$, the same difference identity reduces to $0=0$. |
| Consequence of (1.1) · [pp. 1–2][a1] | [`Papers.arxiv_2612_40165.PolytopeGeometry.IsCubical.longG_two_zero_iff_stacked`](Papers/arxiv_2612_40165/ConeSeven/ZeroCoordinates.lean#L45) | In every dimension $d\ge4$, this coordinate vanishes exactly for stacked cubical polytopes. |
| Second coordinate facet · [p. 16][a16] | [`Papers.arxiv_2612_40165.PolytopeGeometry.cubicalConeSeven_second_section`](Papers/arxiv_2612_40165/ConeSeven/Corollary.lean#L46) | The section of the closed cone is a quadrant. For an actual generator there, [every vertex figure is stacked simplicial](Papers/arxiv_2612_40165/ConeSeven/ZeroCoordinates.lean#L123) and [the third coordinate vanishes](Papers/arxiv_2612_40165/ConeSeven/ZeroCoordinates.lean#L131). |
| Attained vectors · [p. 16][a16] | [`Papers.arxiv_2612_40165.attained_on_second_facet`](Papers/arxiv_2612_40165/Main.lean#L114) | Exactly $(64t,0,0)$ for $t\in\mathbb N$, including $0$. [A geometric family](Papers/arxiv_2612_40165/ConeSeven/ZeroCoordinates.lean#L99) realizes each $t$ by that many stackings. |
| First coordinate facet · [p. 16][a16] | [`Papers.arxiv_2612_40165.PolytopeGeometry.attained_first_zero`](Papers/arxiv_2612_40165/ConeSeven/ZeroCoordinates.lean#L142) | Only the zero vector occurs on this facet. |
| Third coordinate facet · [p. 16][a16] | [`Papers.arxiv_2612_40165.Cubical.ConeSeven.Elementary.vector`](Papers/arxiv_2612_40165/ConeSeven/ElementaryCounts.lean#L147) | The 2-elementary seven-polytope has 224 vertices, 848 edges and 1,376 squares. Its vector is $(96,32,0)$. |
| Relative interiors · [p. 16][a16] | [`Papers.arxiv_2612_40165.PolytopeGeometry.cubicalConeSeven_attained_facet`](Papers/arxiv_2612_40165/ConeSeven/Corollary.lean#L69) | Of the [three facets](Papers/arxiv_2612_40165/ConeSeven/Corollary.lean#L62), only $g_3^c=0$ has a generator in its relative interior. |

## Source & Attribution

The formalised paper is [arXiv:2612.40165v1](https://arxiv.org/abs/2612.40165v1). Its [PDF](https://arxiv.org/pdf/2612.40165v1) has SHA-256 `2c1fe27c4a9f5a2d014fdd0ac7004c3741dc7c2605f7d5df4e10f448d4c1bb35`. The author granted arXiv a [non-exclusive distribution licence](https://arxiv.org/licenses/nonexclusive-distrib/1.0/).

Caius Folkerts is the author of the manuscript. His [companion Lean project](https://github.com/caiusdfolkerts/research/tree/4b455f80df437627864bbf3b44ccd44e03a92de8/cubical_lower_bound) provides the starting point for the results described in the [acknowledgements on p. 17][a17]. This [Apache-2.0](LICENSE) adaptation also uses his [v9 snapshot](https://github.com/caiusfolkerts/cubical_lower_bound/tree/99eebcc7ea45b1bc2638160db1100941a4ff77a9). It reorganizes the proof modules, replaces the comparison infrastructure with direct theorem statements and adds the proofs described above. [Third-party notices](THIRD_PARTY.md) credit Daniele Cappello for polytope geometry and Bryan Gin-ge Chen for polynomial minors. OpenAI Codex assisted with the new Lean proofs, port, manuscript comparison, documentation and verification.

## Prior Palomar comparison

[PALOMAR-2026-12-06-000027 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-06-000027&version=1) concerns [commit `99eebcc7ea45`](https://github.com/caiusfolkerts/cubical_lower_bound/tree/99eebcc7ea45b1bc2638160db1100941a4ff77a9). Its 25 targets belong to that revision alone. The table pairs the 17 targets used here with their current counterparts. The old geometry names omit the common prefix `LeanEval.Geometry.PlatonicClassification.`. The manifold name is written in full.

| Record order | Earlier target | Counterpart in this package |
| --- | --- | --- |
| 1 | `IsCubical.edge_bound` | [`Papers.arxiv_2612_40165.PolytopeGeometry.IsCubical.edge_bound`](Papers/arxiv_2612_40165/EdgeBound/AllDimensions.lean#L46) |
| 2 | `IsCubical.edge_bound_nat` | [`Papers.arxiv_2612_40165.PolytopeGeometry.IsCubical.edge_bound_nat`](Papers/arxiv_2612_40165/EdgeBound/AllDimensions.lean#L34) |
| 3 | `IsCubical.strengthened_edge_bound` | [`Papers.arxiv_2612_40165.PolytopeGeometry.IsCubical.strengthened_edge_bound`](Papers/arxiv_2612_40165/EdgeBound/HigherDimensions.lean#L78) |
| 4 | `IsCubical.bipartite` | [`Papers.arxiv_2612_40165.PolytopeGeometry.IsCubical.bipartite`](Papers/arxiv_2612_40165/Cube/FaceGeometry.lean#L160) |
| 5 | `IsCubical.face_lower_bound` | [`Papers.arxiv_2612_40165.PolytopeGeometry.IsCubical.face_lower_bound`](Papers/arxiv_2612_40165/FaceBounds/AllRanks.lean#L104) |
| 6 | `IsCubical.facet_lower_bound` | [`Papers.arxiv_2612_40165.PolytopeGeometry.IsCubical.facet_lower_bound`](Papers/arxiv_2612_40165/FaceBounds/AllRanks.lean#L127) |
| 7 | `IsCubical.strengthened_face_lower_bound` | [`Papers.arxiv_2612_40165.PolytopeGeometry.IsCubical.strengthened_face_lower_bound`](Papers/arxiv_2612_40165/FaceBounds/AllRanks.lean#L152) |
| 8 | `IsCubical.strengthened_facet_lower_bound` | [`Papers.arxiv_2612_40165.PolytopeGeometry.IsCubical.strengthened_facet_lower_bound`](Papers/arxiv_2612_40165/FaceBounds/AllRanks.lean#L186) |
| 9 | `standardCube_faceNumber` | [`Papers.arxiv_2612_40165.PolytopeGeometry.standardCube_faceNumber`](Papers/arxiv_2612_40165/Cube/Enumerations.lean#L54) |
| 10 | `standardCube_face_equality` | [`Papers.arxiv_2612_40165.PolytopeGeometry.standardCube_face_equality`](Papers/arxiv_2612_40165/Cube/Enumerations.lean#L91) |
| 11 | `standardCube_facet_equality` | [`Papers.arxiv_2612_40165.PolytopeGeometry.standardCube_facet_equality`](Papers/arxiv_2612_40165/Cube/Enumerations.lean#L102) |
| 12 | `IsStackedCubical.isCubical` | [`Papers.arxiv_2612_40165.PolytopeGeometry.IsStackedCubical.isCubical`](Papers/arxiv_2612_40165/Stacking/Cubical.lean#L104) |
| 13 | `IsStackedCubical.edge_equality_real` | [`Papers.arxiv_2612_40165.PolytopeGeometry.IsStackedCubical.edge_equality_real`](Papers/arxiv_2612_40165/Stacking/SharpnessReal.lean#L38) |
| 14 | `IsStackedCubical.face_equality_real` | [`Papers.arxiv_2612_40165.PolytopeGeometry.IsStackedCubical.face_equality_real`](Papers/arxiv_2612_40165/Stacking/SharpnessReal.lean#L52) |
| 15 | `IsStackedCubical.facet_equality_real` | [`Papers.arxiv_2612_40165.PolytopeGeometry.IsStackedCubical.facet_equality_real`](Papers/arxiv_2612_40165/Stacking/SharpnessReal.lean#L72) |
| 17 | `Cubical.PL.CubeComplex.IsClosedHomologyManifold.strengthened_edge_bound` | [`Papers.arxiv_2612_40165.Cubical.PL.CubeComplex.IsClosedHomologyManifold.strengthened_edge_bound`](Papers/arxiv_2612_40165/Manifolds/HomologyManifold.lean#L66) |
| 19 | `finite_isFace` | [`Papers.arxiv_2612_40165.PolytopeGeometry.finite_isFace`](Papers/arxiv_2612_40165/Geometry/Faces.lean#L40) |

Two earlier applications lie outside the manuscript’s claims, `Cubical.PL.CubeComplex.cubical_pl_lower_bound` (16) and `Cubical.PL.CubeComplex.IsHomologySphere.strengthened_edge_bound` (18). The six remaining targets (20–25) were comparison declarations under `PalomarCubicalLower`, namely `standardCube_vertices`, `facePolytope_vertices`, `polytopeGraph_adj`, `cubeComplex_graph_adj`, `cubeComplex_orderComplex_faces`, `standardRealization_faces`. These eight targets are omitted here.

The comparison did not cover the reverse equality argument, the full face bounds for manifolds, the augmentation theorem, the closed cone or its attained vectors. The paper’s acknowledgements also describe earlier Lean work on Proposition 3.2. The registered list contains no separate target for that proposition.

## Formalization Notes

- **Polytopes and faces.** [ConvexPolytope](Papers/arxiv_2612_40165/Geometry/Definitions.lean#L48) is a convex hull in a finite-dimensional real Euclidean space. The ambient dimension can exceed the affine dimension. [Faces](Papers/arxiv_2612_40165/Geometry/Definitions.lean#L72) are nonempty exposed faces, including the polytope itself. A combinatorial cube has the same face order as the standard cube. An empty face would simply add a common bottom element.
- **Two rigidity arguments.** For Theorem 2.1 the placement is fixed. [Hard Lefschetz in degree one](Papers/arxiv_2612_40165/Rigidity/PolarAlgebra.lean#L103) for the polar algebra removes the radial part by a translation. The skew maps on adjacent simplicial facets agree. The edge proof separately uses [generic rigidity of vertex links](Papers/arxiv_2612_40165/EdgeBound/LinkRigidity.lean#L38) to certify the minors in Lemma 3.1. The proof only needs one good specialization for each pin set. There is no assumption that these specializations agree.
- **Recovering an actual stacking.** Following [p. 12][a12], Lean minimizes the vertex count of a cut piece. A [further cut](Papers/arxiv_2612_40165/Equality/NestedCuts.lean#L83) would contradict minimality. For $d\ge5$, [the clique lemma](Papers/arxiv_2612_40165/Equality/SimplicialLinks.lean#L141) supplies the face implication from sparsity directly, without classifying every sparse simplicial polytope.
- **Manifold hypotheses.** The finite complex has the common-face intersection property. Purity and the sphere condition on strict coface orders express the local homology conditions using cohomology over the same field. Finite-dimensional duality over a field gives the same Betti numbers. Connectivity refers to the comparability graph of nonempty cells, the one-skeleton of the order complex.
- **Cone inclusions.** For Klee’s bound, the [polar comparison](Papers/arxiv_2612_40165/ConeSeven/SimplicialG.lean#L90) uses PaperLib’s simple-polytope $g$-theorem. In the other direction the [third ray](Papers/arxiv_2612_40165/ConeSeven/Rays.lean#L103) is a limit of normalized examples with many squares per vertex. The [second ray](Papers/arxiv_2612_40165/ConeSeven/Rays.lean#L151) comes from examples with the whole cube graph and a smaller square contribution. Thus both inclusions are proved for dimension seven without a hypothesis asserting the existence of either family.

## Build and audit

From the `arxiv/2612.40165/` package directory in a fresh checkout, use Lean `4.37.0` and [PaperLib v4.37.0](https://github.com/google-deepmind/formal-papers/tree/7f25530861ff70bbdf0eaaf1e2710275dd63c378).

```bash
set -euo pipefail
MOD_ID=arxiv_2612_40165
lake exe cache get
FP_DIR="$(for d in .lake/packages/PaperLib .lake/packages/FormalPapers .lake/packages/formal-papers; do
  if [ -d "$d" ]; then printf '%s' "$d"; break; fi
done)"
test -n "$FP_DIR"
lake build --no-ansi -q
lake build --no-ansi -q PaperLib.Meta.Linters
lake exe runLinter --no-build "Papers.$MOD_ID"
lake exe module-system "Papers.$MOD_ID"
lake exe axioms --root Papers
python3 "$FP_DIR/scripts/check_source_options.py" "Papers/$MOD_ID"
python3 "$FP_DIR/scripts/formalization_yaml.py" validate formalization.yaml
python3 "$FP_DIR/scripts/period_ci.py" check-static --paper-dir .
python3 "$FP_DIR/scripts/period_ci.py" audit --paper-dir .
```

To inspect the elaborated theorem types and axiom lists in the Lean editor, import the package and run the following. All nine declarations use only `propext`, `Classical.choice` and `Quot.sound`.

```lean
import Papers.arxiv_2612_40165.Main

open Papers.arxiv_2612_40165

#check @edge_lower_bound
#print axioms edge_lower_bound
#check @edge_equality_iff_stacked
#print axioms edge_equality_iff_stacked
#check @refined_edge_bound
#print axioms refined_edge_bound
#check @face_lower_bound
#print axioms face_lower_bound
#check @facet_lower_bound
#print axioms facet_lower_bound
#check @manifold_face_bounds
#print axioms manifold_face_bounds
#check @facet_augmentation
#print axioms facet_augmentation
#check @closed_cone_seven
#print axioms closed_cone_seven
#check @attained_on_second_facet
#print axioms attained_on_second_facet
```

[a1]: https://arxiv.org/pdf/2612.40165v1#page=1
[a2]: https://arxiv.org/pdf/2612.40165v1#page=2
[a3]: https://arxiv.org/pdf/2612.40165v1#page=3
[a4]: https://arxiv.org/pdf/2612.40165v1#page=4
[a5]: https://arxiv.org/pdf/2612.40165v1#page=5
[a6]: https://arxiv.org/pdf/2612.40165v1#page=6
[a7]: https://arxiv.org/pdf/2612.40165v1#page=7
[a8]: https://arxiv.org/pdf/2612.40165v1#page=8
[a9]: https://arxiv.org/pdf/2612.40165v1#page=9
[a10]: https://arxiv.org/pdf/2612.40165v1#page=10
[a11]: https://arxiv.org/pdf/2612.40165v1#page=11
[a12]: https://arxiv.org/pdf/2612.40165v1#page=12
[a13]: https://arxiv.org/pdf/2612.40165v1#page=13
[a14]: https://arxiv.org/pdf/2612.40165v1#page=14
[a15]: https://arxiv.org/pdf/2612.40165v1#page=15
[a16]: https://arxiv.org/pdf/2612.40165v1#page=16
[a17]: https://arxiv.org/pdf/2612.40165v1#page=17
