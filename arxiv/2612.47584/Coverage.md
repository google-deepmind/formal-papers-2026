# From arXiv v1 to Lean

All numbers on this page refer to [arXiv:2612.47584v1](https://arxiv.org/abs/2612.47584v1).
The first column opens the corresponding PDF page. The [earlier edition index](Zenodo.md)
gives a more detailed inventory of the proofs, including additional results that
do not appear in arXiv v1.

## Main results

| Paper | Statement | Lean |
| --- | --- | --- |
| [1.2](https://arxiv.org/pdf/2612.47584v1#page=2) | Semialgebraicity exactly for n ≤ 2 or d ≤ 2 | [`semialgebraic_iff_two`](Papers/HeineShephard/Main.lean#L79) |
| [1.3 and 3.1](https://arxiv.org/pdf/2612.47584v1#page=3) | Ordered Gram factorization and at most (r+2 choose 2) oriented directions | [`planar_realization`](Papers/HeineShephard/Main.lean#L85) · [`ordered_gram_and_rank`](Papers/HeineShephard/Foundations/Classification.lean#L62) |
| [1.4(i)](https://arxiv.org/pdf/2612.47584v1#page=3) | Effective homogeneous rational quadratic tests and exact intersection | [`coefficient_systems`](Papers/HeineShephard/Main.lean#L145) · [`matrixLevel_intersection`](Papers/HeineShephard/Five/MatrixLevels.lean#L85) · [`normalize_iff`](Papers/HeineShephard/Two/Simplex.lean#L69) |
| [1.4(ii)](https://arxiv.org/pdf/2612.47584v1#page=3) | Coefficient ℓ¹ error at most (16d³ + 1)/s on the simplex | [`approximations`](Papers/HeineShephard/Main.lean#L105) · [`matrixSystems_effective`](Papers/HeineShephard/Five/GridSystem.lean#L67) |
| [1.5](https://arxiv.org/pdf/2612.47584v1#page=4) | Binary, planar and general cases, assembled from the preceding results and §2 | [`binary_criterion`](Papers/HeineShephard/Foundations/Elementary.lean#L119) · [`planar_realization`](Papers/HeineShephard/Main.lean#L85) · [`coefficient_systems`](Papers/HeineShephard/Main.lean#L145) |
| [4.1](https://arxiv.org/pdf/2612.47584v1#page=13) | Sharp logarithmic gain at every R > 1 | [`logarithmic_gap`](Papers/HeineShephard/Main.lean#L93) |
| [6.1](https://arxiv.org/pdf/2612.47584v1#page=22) | Rational nonmembership is recursively enumerable and many-one complete, already for n ≥ 17 and d ≥ 3 | [`rational_nonmembership`](Papers/HeineShephard/Main.lean#L181) |

## Definitions and intermediate steps

| Paper | Statement | Lean |
| --- | --- | --- |
| [§1](https://arxiv.org/pdf/2612.47584v1#page=1) | Nonempty compact convex sets, independent nonnegative weights and ordinary monomial coefficients | [`Body`](Papers/HeineShephard/VolumePolynomial/BodyNormalization.lean#L42) · [`weightedSum`](Papers/HeineShephard/VolumePolynomial/BodyNormalization.lean#L116) · [`Realizes`](Papers/HeineShephard/VolumePolynomial/BodyNormalization.lean#L128) · [`VolumeLocus`](Papers/HeineShephard/VolumePolynomial/BodyNormalization.lean#L132) · [`coefficient_multinomial`](Papers/HeineShephard/Two/MixedCoefficients.lean#L147) |
| [Theorem 1.1](https://arxiv.org/pdf/2612.47584v1#page=2) | Heine’s three-body theorem and Shephard’s binary criterion | [`heine_three`](Papers/HeineShephard/PlanarRealization/Reflections.lean#L477) · [`binary_criterion`](Papers/HeineShephard/Foundations/Elementary.lean#L119) · [`binary_simplices`](Papers/HeineShephard/Foundations/Elementary.lean#L126) |
| [Lemma 2.1](https://arxiv.org/pdf/2612.47584v1#page=5) | Width normalization for a full-dimensional sum, including lower-dimensional summands | [`normalize_width`](Papers/HeineShephard/Two/Normalization.lean#L186) · [`realizes_normalized_width`](Papers/HeineShephard/Two/Normalization.lean#L218) |
| [Lemma 2.2](https://arxiv.org/pdf/2612.47584v1#page=6) | Degree in a block of variables under the positive-volume hypothesis | [`block_degree`](Papers/HeineShephard/Foundations/Normalization.lean#L170) |
| [Theorem 2.3](https://arxiv.org/pdf/2612.47584v1#page=6) | Binary mixed volumes with binomial factors and degenerate simplices | [`binary_criterion`](Papers/HeineShephard/Foundations/Elementary.lean#L119) · [`binary_simplices`](Papers/HeineShephard/Foundations/Elementary.lean#L126) |
| [Lemma 3.2](https://arxiv.org/pdf/2612.47584v1#page=8) | Kernel of the mixed-area matrix and cumulative lengths | [`mixed_area_kernel`](Papers/HeineShephard/Three/Kernel.lean#L110) · [`cumulative_mem_image`](Papers/HeineShephard/Three/DirectionalLengths.lean#L111) |
| [Lemma 3.3 and Fig. 1](https://arxiv.org/pdf/2612.47584v1#page=8) | Area and the two boundary chains | [`cumulative_area`](Papers/HeineShephard/Three/Cumulative.lean#L136) · [`Track.rise_eq`](Papers/HeineShephard/PlanarRealization/Conic.lean#L560) |
| [Proposition 3.4](https://arxiv.org/pdf/2612.47584v1#page=10) | Gap data represented by states, boundary reconstruction and compression | [`States`](Papers/HeineShephard/PlanarRealization/Conic.lean#L92) · [`Track.ofStates`](Papers/HeineShephard/PlanarRealization/Conic.lean#L621) · [`States.boundary`](Papers/HeineShephard/PlanarRealization/Code.lean#L418) · [`States.compress`](Papers/HeineShephard/PlanarRealization/Code.lean#L281) |
| [Example 3.5 and Fig. 2](https://arxiv.org/pdf/2612.47584v1#page=12) | Three segments and the hexagon, including the obstruction when the last area is zero | [`mixed_matrix`](Papers/HeineShephard/Three/Hexagon.lean#L71) · [`zero_last_area`](Papers/HeineShephard/Three/Hexagon.lean#L129) · [`heine_obstruction`](Papers/HeineShephard/PlanarRealization/StripRectangle.lean#L100) |
| [Example 3.6 and Question 3.7](https://arxiv.org/pdf/2612.47584v1#page=12) | Four-body criteria in special cases. The short Boolean description remains open. | [`six_off_diagonal`](Papers/HeineShephard/PlanarRealization/RationalCAD.lean#L138) · [`four_criterion`](Papers/HeineShephard/PlanarRealization/Four.lean#L749) |
| [Lemma 4.2 and Fig. 3](https://arxiv.org/pdf/2612.47584v1#page=14) | Corner profiles and the loss of mixed volume | [`cornerProfile`](Papers/HeineShephard/Four/CornerProfiles.lean#L51) · [`cornerLoss_support`](Papers/HeineShephard/Four/SupportLoss.lean#L108) · [`corner_pairing`](Papers/HeineShephard/Four/Pairing.lean#L108) · [`corner_contraction`](Papers/HeineShephard/Four/Contraction.lean#L228) |
| [Lemma 4.3](https://arxiv.org/pdf/2612.47584v1#page=17) | Multiplication by a power of the distinguished variable | [`lemma_4_3`](Papers/HeineShephard/Four/Lift.lean#L101) |
| [Lemma 4.4](https://arxiv.org/pdf/2612.47584v1#page=18) | Logarithmic obstruction in the proof of 1.2 | [`frontier_polynomial_relation`](Papers/HeineShephard/VolumePolynomial/ThresholdFrontier.lean#L575) · [`logarithmic_obstruction`](Papers/HeineShephard/Four/LogFrontier.lean#L76) · [`local_obstruction`](Papers/HeineShephard/Four/LocalObstruction.lean#L67) |
| [Proposition 5.1 and Fig. 4](https://arxiv.org/pdf/2612.47584v1#page=19) | Outer rounding and grid majorants on the mass-one simplex | [`GridHull.outer`](Papers/HeineShephard/Five/GridHulls.lean#L112) · [`level_subset_gridOuter`](Papers/HeineShephard/Five/Outer.lean#L88) · [`GridOuter.near`](Papers/HeineShephard/Five/Outer.lean#L61) |
| [Lemma 5.2](https://arxiv.org/pdf/2612.47584v1#page=21) | Matrix lift on the pieces and variance estimate | [`outer_in_hull`](Papers/HeineShephard/Five/MatrixBound.lean#L251) · [`matrix_variance`](Papers/HeineShephard/Five/MatrixVariance.lean#L33) · [`grid_matrix_bounds`](Papers/HeineShephard/Five/MatrixLevels.lean#L57) |
| [Proof of 1.4](https://arxiv.org/pdf/2612.47584v1#page=21) | Homogenization and exact rational generation of the finite lists | [`homogeneous_substitute`](Papers/HeineShephard/Five/MatrixSystem.lean#L54) · [`matrixSystems`](Papers/HeineShephard/Five/GridSystem.lean#L64) · [`matrixSystems_correct`](Papers/HeineShephard/Five/GridSystem.lean#L75) |
| [Proof of 6.1](https://arxiv.org/pdf/2612.47584v1#page=22) | Computable reduction with nonhalting corresponding to realizability | [`nonhalting_reduction`](Papers/HeineShephard/Reduction/Radix/Completeness.lean#L53) · [`signed_complete`](Papers/HeineShephard/Reduction/Radix/Completeness.lean#L58) · [`many_undecidable`](Papers/HeineShephard/Reduction/Radix/Completeness.lean#L63) |
| [§6, alternate proof](https://arxiv.org/pdf/2612.47584v1#page=24) | Support functions, reconstruction and exact arithmetic for the stronger reduction | [`K_equation`](Papers/HeineShephard/Reduction/Radix/SignedData.lean#L192) · [`recovered_equation`](Papers/HeineShephard/Reduction/Radix/Recovery.lean#L35) · [`computable_data`](Papers/HeineShephard/Reduction/Radix/Rationals.lean#L147) · [`T_iff`](Papers/HeineShephard/Reduction/Radix/Recovery.lean#L61) |
| [Question 6.6](https://arxiv.org/pdf/2612.47584v1#page=26) | Bounds 3 through 17 on the least undecidable arity in dimension three. The exact value remains open. | [`cubic_threshold`](Papers/HeineShephard/Decidability/Threshold.lean#L116) |

## Reading the statements

**Planar witnesses.** For a nonzero matrix of rank r, the factorization uses
at most (r+2 choose 2) − 2 columns. Reconstruction adds at most two oriented
directions. Since r ≤ n, this gives the bound in 1.5(ii). Points realize the
zero matrix. The two ordered blocks may individually be empty.

**Quadratic tests.** The finite list `matrixSystems n d s` concatenates the
first s blocks. Its length plays the role of Nₛ. For fixed n and d the list
is computable in s. The intersection and error estimate are stated on the
mass-one simplex. For nonnegative coefficients of positive mass, divide by
their sum and use homogeneity of the tests and the cone property of the locus.
The zero polynomial is realized by points and every homogeneous quadratic
vanishes there. These ingredients are separate declarations in Lean.
The first family in `approximations` uses auxiliary variables. The second
family gives the coefficient-only bound in 1.4(ii).

**Undecidability.** Theorem 6.1 concerns signed rational coefficient arrays.
The second conjunct of `rational_nonmembership` takes any recursively enumerable
predicate, in particular halting. Its first and third conjuncts give recursive
enumerability of the complement and undecidability of membership. The earlier
proof uses a constrained four-pair correspondence problem and a different
geometric encoding. The links for §6 identify steps in that proof. They do
not assert the individual statements of 6.2–6.5 for the paper’s 25-body construction.
