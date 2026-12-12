# Quantum Subentropy: Subadditivity and Sharp Bounds on Discrimination Error

## Source & Attribution

Pratik Patil is the author of [arXiv:2611.30220v1](https://arxiv.org/abs/2611.30220v1).
The arXiv version carries the arXiv non-exclusive distribution license.
The author contributes the formalization under Apache-2.0.

The [companion page](https://pratikpatil.io/lean/subentropy/) links each result to its original Lean proof.
The companion credits Apache-2.0 code from the [Omega Institute development](https://github.com/the-omega-institute/trureturing/tree/d3e1e931e66ad4a3f54c95ef96cf723edcd7e792).

## Formalization Notes

The original companion uses Lean 4.35.0. This Lean 4.36.0 package covers Theorems 1, 2, 13, 14 and 22,
Lemmas 3, 4, 5, 8, 9, 11, 18 and 19, Propositions 6, 12, 17, 20, 23, 24 and 25, and Corollaries 7, 10, 15, 16, 21 and 26.

For a finite label set `X`, the hypothesis `p ∈ Set.range (simplexCoordinates X)` means that
the entries of `p` are nonnegative and sum to one. The [coordinate map](Papers/arxiv_2611_30220/SubentropySpectrum.lean)
sends a point of Mathlib’s standard simplex `Convexity.StdSimplex ℝ X` to its weights.

### Theorem 1 (Sharp guessing bound)

The [proof](Papers/arxiv_2611_30220/SharpGuessingBound.lean) bounds conditional subentropy
by the sharp curve at the optimal discrimination error. It includes both equality cases,
attainment at every admissible error, the optimal linear coefficient, and the one-label case.
An [optimal POVM](Papers/arxiv_2611_30220/OptimalPosterior.lean) selects a most likely label
at each outcome of positive probability. The inverse of the increasing branch gives the
minimum achievable error at each attainable subentropy, including both endpoints.

### Theorem 2 (Subadditivity)

The [proof](Papers/arxiv_2611_30220/Subadditivity.lean) integrates Proposition 17 using
the determinant representation in Lemma 3. Equality holds exactly when at least one of
the two partial traces has rank one.

### Lemma 3 (Gaussian and integral forms)

The [representation theorem](Papers/arxiv_2611_30220/SubentropyRepresentations.lean) gives
the circular Gaussian formula with constant `1 − γ` and the determinant integral with
weight `1/t²`. Both integrands are absolutely integrable for every positive semidefinite
matrix of trace one. Each Gaussian coordinate has mean squared magnitude one.
The [spectral identification](Papers/arxiv_2611_30220/SubentropySpectrum.lean) proves that this
quantity agrees with the paper’s spectral expression by continuous extension to repeated or zero
eigenvalues.

### Lemma 4 (Convexity of the increase in subentropy under pinching)

The [proof](Papers/arxiv_2611_30220/OrthogonalPinching.lean) covers every finite family of
mutually orthogonal projections summing to the identity. The declaration `lemma_four`
proves that the increase in subentropy is nonnegative and convex on density matrices,
including singular states. For a unit vector it equals the classical subentropy of the
squared norms of the projected components. The proof averages over independent block signs
and applies the Gaussian representation from Lemma 3.

### Lemma 5 (Equality for pure decompositions)

The [proof](Papers/arxiv_2611_30220/ProjectionEquality.lean) characterizes equality in
Lemma 4 for a finite mixture of unit vectors with positive weights summing to one.
Equality holds precisely when each vector belongs to a single pinching block or all the
vectors are collinear. If the mixture also has positive pinching gain, it has rank one.
The declaration `lemma_five` includes both statements for an arbitrary orthogonal resolution.

### Proposition 6 (Comparison with measurement posteriors)

The [proof](Papers/arxiv_2611_30220/MeasurementPosteriors.lean) bounds conditional
subentropy between zero and the average classical subentropy of the posteriors of any
finite POVM. At zero conditional subentropy, upper equality holds exactly when every
positive-probability outcome has a point-mass posterior. At positive conditional
subentropy, upper equality holds exactly when all signals with positive priors are the
same pure state. In that case every finite POVM attains equality.

### Corollary 7 (Zero conditional subentropy)

The [proof](Papers/arxiv_2611_30220/ZeroConditional.lean) shows that zero conditional
subentropy, perfect discrimination, and pairwise orthogonality of the positive-prior
signal supports are equivalent. The optimal guessing probability is attained, and a
projective measurement distinguishes the signals whenever their supports are orthogonal.
Signals with zero prior impose no restriction.

### Lemma 8 (Classical error curve)

The [proof](Papers/arxiv_2611_30220/PosteriorErrorCurve.lean) bounds classical subentropy
by `Φₙ(1 − max b)` and proves that `Φₙ` is concave on the whole interval `[0, 1]`.
Averaging over measurement outcomes gives the bound at the MAP error.
The theorem omits zero-probability outcomes and applies to every finite POVM.
In the [curve definition](Papers/arxiv_2611_30220/ClassicalErrorCurve.lean),
`phi m` denotes the paper’s `Φₙ` for `n = m + 2`.

### Lemma 9 (Comparison with the tangent at a pure state)

The [tangent bound](Papers/arxiv_2611_30220/PureStateTangent.lean) gives
`Q(b) ≤ 1 − max b` for every finite probability vector, with equality exactly at point masses.
For every `n ≥ 2`, the [right derivative](Papers/arxiv_2611_30220/CurveTangent.lean)
of `Φₙ` at zero is one. In each such dimension, every smaller coefficient fails
at arbitrarily small positive MAP error.

### Corollary 10 (Triangle inequality)

The [proof](Papers/arxiv_2611_30220/TriangleInequality.lean) bounds the absolute difference
of the marginal subentropies by the joint subentropy. Equality holds exactly when at least
one of the two marginals or the joint state is pure.

### Lemma 11 (An estimate from strong concavity)

The [matrix inequality](Papers/arxiv_2611_30220/MatrixStrongConcavity.lean) bounds the
subentropy Jensen gap below by `μ_d/2` times the weighted Hilbert–Schmidt variance, where
`μ_d = d/(3d−2)`. It allows singular states and zero weights. The proof integrates a
curvature bound on the closed probability simplex and lifts the resulting concavity
inequality to density matrices using their spectra. The same module gives the diagonal
specialization and proves that the variance vanishes in dimension one.

### Proposition 12 (Quantitative posterior stability)

The [proof](Papers/arxiv_2611_30220/PosteriorStability.lean) bounds the mean squared posterior
deviation by `(6 − 4/n) Δ_M ≤ 6 Δ_M` for every finite POVM and every choice among tied MAP
labels. The average omits outcomes of probability zero. If the measurement attains the optimal
guessing probability, each MAP choice gives the optimal error in this same estimate.
The [variance identity](Papers/arxiv_2611_30220/PosteriorVariance.lean) splits the squared
posterior deviation into the imbalance among unselected labels and `n/(n−1)` times the variance
of the posterior error across outcomes. Proposition 12 bounds each term separately.
The [mixed-qubit example](Papers/arxiv_2611_30220/MixedQubitExample.lean) has identical signals
and priors `(1−e,e)`. As the optimal error tends to zero, the deficit tends to zero while the
joint trace distance to the nearest positive-error equality record stays exactly one half.
The [compactness argument](Papers/arxiv_2611_30220/CompactPosteriorStability.lean) proves that
at fixed dimensions and above any positive error floor, vanishing deficit forces convergence
in trace distance to the set of positive-error equality records. The deficit threshold is
uniform over all ensembles on the two fixed registers.

### Theorem 13 (Optimal modulus of continuity)

The [quantum modulus](Papers/arxiv_2611_30220/QuantumModulus.lean) is attained at every
radius. The proof uses maximal coupling and the bound on total variation of the ordered
spectra by trace distance. The spectral modulus and its extremizing spectra are due to
Hanson and Datta. The [interior equality proof](Papers/arxiv_2611_30220/InteriorEquality.lean)
identifies the common eigenvector. At and above the threshold, the
[plateau equality cases](Papers/arxiv_2611_30220/ModulusPlateau.lean) are exactly a pure
state and the maximally mixed state, up to exchange. The
[endpoint and Lipschitz proofs](Papers/arxiv_2611_30220/OptimalContinuity.lean) include
dimension one, zero radius, the distance on the plateau, and the sharp unit coefficient.

### Theorem 14 and Corollaries 15–16 (Continuity of conditional subentropy)

[Theorem 14](Papers/arxiv_2611_30220/CQContinuityTheorem.lean) bounds the change by the
integral of the marginal coefficient times the joint trace distance, including singular
endpoints. The unit coefficient is strict for distinct states and optimal for every
positive signal dimension with at least two labels. Conditional subentropy vanishes for one label.

[Corollary 15](Papers/arxiv_2611_30220/FixedMarginalContinuity.lean) identifies the optimal
coefficient at each fixed marginal, including singular marginals.
[Corollary 16](Papers/arxiv_2611_30220/AncillaContinuity.lean) shows that adjoining an
independent maximally mixed state of dimension $k$ preserves joint trace distance
and bounds the change in conditional subentropy by the original distance divided by $k$.

### Proposition 17 (Pointwise determinant comparison)

The [proof](Papers/arxiv_2611_30220/PointwiseDeterminant.lean) uses the partial traces of a
positive semidefinite complex matrix of trace one. It applies Proposition 20 in a product of
marginal eigenbases and then uses Hadamard’s determinant inequality, as in Section 5.

| Declaration | Statement |
| --- | --- |
| `pointwise_determinant_comparison` | For every nonnegative parameter, the two reciprocal marginal determinants sum to at most the reciprocal joint determinant plus `1/(1+t)`. Equality holds at zero and, for positive parameters, exactly when a marginal has rank one. |
| `pointwise_determinant_strict` | Two mixed marginals give strict inequality for every positive parameter. |

The partial trace and spectral calculations adapt the Omega Institute source credited above.
Its partial trace proofs credit [Zayn Blore’s csd-lean4](https://github.com/zblore/csd-lean4/tree/13eda16971c66de4bc9f550e418dd4fdf59a5121)
under Apache-2.0.

### Lemma 18 (Four cells)

The [proof](Papers/arxiv_2611_30220/FourCell.lean) follows Section 5.1 and Appendix A.
The four kernels apply the paper's function `L_t` to the row sums, the column sums,
the four cells, and the total mass, respectively.

| Declaration | Statement |
| --- | --- |
| `four_cell` | The inequality holds for arbitrary nonnegative cell masses and every nonnegative parameter. |
| `four_cell_strict_iff` | For a positive parameter, strictness is equivalent to positivity of both row sums and both column sums. At zero total mass both sides of this equivalence are false. |
| `four_cell_eq_iff` | Equality holds exactly when the parameter is zero or a row or column has zero mass. |

### Lemma 19 (Binary splitting)

The [proof of equation (35)](Papers/arxiv_2611_30220/BinarySplitting.lean) follows Section 5.1.
The declaration `binary_splitting_eq35` uses the two products in the displayed equation and
defines each marginal total by its finite sum. The proof specializes `binary_splitting` to
parameter one. Its induction step applies Lemma 18 to the new pair and the preceding totals.

### Proposition 20 (Classical merging and subadditivity)

The [proof](Papers/arxiv_2611_30220/ClassicalMerging.lean) uses Lemma 19 for finite tables with
arbitrary nonnegative entries. A map of row or column labels specifies which labels to merge.

| Declaration | Statement |
| --- | --- |
| `merge_rows_deficit`, `merge_columns_deficit` | Each merge decreases or preserves the deficit, and the merged deficit is nonnegative. |
| `table_subadditivity_eq36` | The reciprocal products of the row and column sums satisfy equation (36). |
| `table_deficit_pos_iff` | For a positive parameter, the deficit is positive exactly when at least two row sums and at least two column sums are positive. |

### Corollary 21 (Subadditivity deficit for two qubits)

The [proof](Papers/arxiv_2611_30220/QubitDeficit.lean) bounds the subadditivity deficit from below
by one third of the product of the two marginal determinants. The coefficient comes from integrating
`exp(-3t)` on the positive half-line. The lower bound is positive when both marginals are mixed.
When either marginal is pure, both sides vanish.

### Theorem 22 (Classical strong subadditivity)

The [proof](Papers/arxiv_2611_30220/ClassicalStrongSubadditivity.lean) establishes the pointwise
inequality for every nonnegative finite table and every nonnegative parameter. For probability
tables, integration gives strong subadditivity of subentropy. Equality in the integrated
inequality, or at any fixed positive parameter, holds exactly when the first label is a function
of the middle label almost surely or the last label is a function of the middle label almost
surely. The choice of outer label applies across all positive-mass slices.

### Proposition 23 (Quantum strong subadditivity fails)

The [witness](Papers/arxiv_2611_30220/CounterexampleState.lean) pairs a classical binary label
with one of two equally likely pure states on two qubits. The
[proof](Papers/arxiv_2611_30220/QuantumSSACounterexample.lean) computes the four shifted
determinants from the joint matrix and its partial traces. For every positive parameter the
signed determinant integrand is strictly negative. The
[integral evaluation](Papers/arxiv_2611_30220/CounterexampleIntegral.lean) gives the exact
subentropy deficit `2 log 5 − (256/135) log 2 − (81/40) log 3 + 5/18`.

In the [measurement example](Papers/arxiv_2611_30220/CounterexampleReadout.lean) immediately
following Proposition 23, tracing out the second qubit dephases the two signals in the
computational basis. Reading this basis attains the optimal guessing probability `4/5`
before and after dephasing, although the conditional subentropy strictly decreases.
The [optimality proof](Papers/arxiv_2611_30220/BinaryReadout.lean) allows arbitrary finite
POVMs and decision rules.

### Proposition 24 (A complementary quadratic lower bound)

The [curve bound](Papers/arxiv_2611_30220/QuadraticDiscrimination.lean) relates the optimal
error to half the difference between the purities of the average and joint states. It holds
for arbitrary finite CQ ensembles with at least two labels. The
[sharpness proof](Papers/arxiv_2611_30220/QuadraticAttainment.lean) gives identical pure
signals attaining each feasible value of the statistic in every positive signal dimension.

The [comparison with Montanaro’s bound](Papers/arxiv_2611_30220/FidelityExamples.lean) uses
his squared-fidelity convention. For two equally likely identical signals, his bound is `1/4`.
The quadratic bound is `1/2` for a pure common signal and `(1 − 1/√2)/2` for the maximally
mixed qubit. The two examples give opposite strict orderings.

### Proposition 25 (Sharp curve for a specified ancilla)

For any fixed ancillary density, including a singular one, the
[posterior comparison](Papers/arxiv_2611_30220/CalibratedPosterior.lean) applies to every
finite POVM on the original system. The
[calibrated bound](Papers/arxiv_2611_30220/CalibratedDiscrimination.lean) is attained
at every admissible error by identical pure signals in every positive signal dimension.
An independent ancilla [preserves guessing probability](Papers/arxiv_2611_30220/AncillaGuessing.lean).
The [inverse bound](Papers/arxiv_2611_30220/CalibratedInverse.lean) includes both endpoints.

### Corollary 26 (Bounds with a maximally mixed ancillary state)

The [ancilla corollary](Papers/arxiv_2611_30220/UniformAncillaCorollary.lean) proves the
sharp slope at zero and the two limits as the ancillary dimension grows. The calibrated
inverse converges at both endpoints. For binary pure signals its limit is the Helstrom
error for every prior and overlap, including identical signals and zero priors.

## Additional results and calculations

| Section or table | Result |
| --- | --- |
| 3.1 | [Gaussian interpretation of the pinching gain](Papers/arxiv_2611_30220/GaussianRelativeEntropy.lean) |
| 3.3 | [Near-pure expansion](Papers/arxiv_2611_30220/NearPureBinary.lean) |
| 3.3 | [Restriction to labels with positive prior](Papers/arxiv_2611_30220/PositivePriorRestriction.lean) |
| 4.1 | [A common maximizing pair for all determinant kernels](Papers/arxiv_2611_30220/KernelModulus.lean) |
| 4.2 | [Partial-trace contraction and the factor-two bound](Papers/arxiv_2611_30220/BipartiteConditionalContinuity.lean) |
| 4.2 | [Two-qubit example exceeding the CQ coefficient](Papers/arxiv_2611_30220/NonCQExampleSlope.lean) |
| 5 and 7 | [Bell pair and maximally mixed product deficits](Papers/arxiv_2611_30220/SSADeficitExamples.lean) |
| 5 | [Alternating classical slices](Papers/arxiv_2611_30220/SSASliceExample.lean) |
| 5 | [Spectra and marginal subentropies of the three-qubit witness](Papers/arxiv_2611_30220/SSAMarginalValues.lean) |
| 6.1 | [Commuting ensembles with equal spectral data and different optimal errors](Papers/arxiv_2611_30220/EqualSpectraExample.lean) |
| 6.1 | [Squared fidelity, trace overlap and the pairwise statistic](Papers/arxiv_2611_30220/FidelityComparison.lean) |
| 6.1 | [Binary trace-norm comparison](Papers/arxiv_2611_30220/FidelityExamplesBinary.lean) |
| 6.2 | [Helstrom formula for pure density matrices and the boundary cases](Papers/arxiv_2611_30220/BinaryPureBoundary.lean) |
| 6.2 | [Equal-prior binary spectra and conditional subentropy](Papers/arxiv_2611_30220/EqualPriorSubentropy.lean) |
| 6.2 | [Small-overlap expansion and the two-thirds limit](Papers/arxiv_2611_30220/SmallOverlap.lean) |
| 6.2 and F.3 | [Unique crossover and its rational enclosure](Papers/arxiv_2611_30220/BinaryCrossoverBracket.lean) |
| 6.2 | [Opposite orderings of the two inverse bounds on pure-state ensembles](Papers/arxiv_2611_30220/ThreeLabelPerturbationAnalysisComparison.lean) |
| Table 1 | [Certified interior rows and endpoints for the binary ensemble](Papers/arxiv_2611_30220/BinaryTable.lean) |
| 6.3 | [Identical signals with a maximally mixed ancilla](Papers/arxiv_2611_30220/MixedAncillaExample.lean) |
| 6.3 | [Harmonic remainder, strict inverse drop, and ordinary inverse limit](Papers/arxiv_2611_30220/MixedAncillaAsymptotic.lean) |
| 6.3 | [Limit of the ordinary inverse with a growing ancilla](Papers/arxiv_2611_30220/UncalibratedAncillaLimit.lean) |
| 6.4 | [Robust inverse certificates](Papers/arxiv_2611_30220/RobustInverse.lean) |
| 6.4 | [Convergence under the scaled uncertainty budgets](Papers/arxiv_2611_30220/RobustLimit.lean) |
| 6.4 | [The two signs of fixed positive evaluation error](Papers/arxiv_2611_30220/RobustFixedTolerance.lean) |
| C | [Purity-dependent determinant majorant](Papers/arxiv_2611_30220/CQPurityMajorant.lean) |
| E | [Optimal Fourier measurement for cyclic pure states](Papers/arxiv_2611_30220/CyclicGuessing.lean) |
| F.1 | [Uniform-endpoint expansion and inverse sensitivity](Papers/arxiv_2611_30220/EndpointCurvatureInverse.lean) |
| F.1 | [Gaussian Hessian at the maximally mixed spectrum](Papers/arxiv_2611_30220/EndpointCurvatureHessian.lean) |
| F.2 | [Rational logarithm enclosures](Papers/arxiv_2611_30220/BinaryLogIntervals.lean) |
| Table A1 | [Certified interior rows for the cyclic ensemble](Papers/arxiv_2611_30220/TernaryTable.lean) |
| Table A1 | [Physical quantities and exact endpoints](Papers/arxiv_2611_30220/CyclicTable.lean) |
