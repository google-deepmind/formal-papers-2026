# Ridge Canonical Correlation Analysis in High Dimensions: Optimality and Tuning

This package targets [arXiv:2612.50207v1](https://arxiv.org/abs/2612.50207v1)
by Pratik Patil. See [formalization.yaml](formalization.yaml) for the source version
and the Lean declarations.

Ridge CCA fits two linear combinations of paired observations. The quantity of interest
is their squared population correlation on a new observation. Theorem 4.1 gives
the oracle penalties in a Gaussian model with one canonical pair. Theorems 6.1 and
7.1 study an estimator of this correlation that uses the same data as the fit.
Corollaries 6.2 and 7.2 describe the performance of the penalties selected by maximizing
the estimate.

## Source & Attribution

Pratik Patil, [Ridge Canonical Correlation Analysis in High Dimensions: Optimality and
Tuning](https://arxiv.org/abs/2612.50207v1), 2026. The source is distributed under
the [arXiv nonexclusive license](https://arxiv.org/licenses/nonexclusive-distrib/1.0/).
The author contributes the Lean code and documentation under Apache 2.0.

The package adapts the [author's Lean companion](https://pratikpatil.io/lean/ridge-cca/)
and [source code](https://github.com/ispnp/lean-ridge-cca/tree/676061f3d26fbf7e5caf479fcd43e3c010022477).
AI tools assisted with formalization and the port to Lean 4.37.
The proofs use Mathlib and PaperLib. Four Gaussian rotation modules adapt work by
Rémy Degenne in Maiti2026Power at revision
`e1d921f9ac6d3fc66bdbdfc93fd2d5fab2825faa` and retain the original attribution.

## Results

All declarations below belong to the namespace `Papers.arxiv_2612_50207`.
The headings follow the numbering in the PDF.

### Theorem 4.1 · Oracle optimality

The spherical Gaussian one-pair model has positive limiting aspect ratios and 0 &lt; ρ &lt; 1. The two oracle penalties use the finite-sample dimension ratios. The external spectral input is Fan–Sun–Wang strong convergence for polynomials in GOE matrices.

- [`spherical_oracle_optimality`](Papers/arxiv_2612_50207/OracleOptimality.lean#L77)

### Theorem 6.1 · Uniform consistency under a spectral gap

Independent Gaussian rows satisfy the stated dimension and covariance bounds. On a fixed nonempty compact set of positive penalties, the leading root is positive and the gap is uniformly bounded below with probability tending to one. The smoothed estimate uses a positive deterministic bandwidth tending to zero. No external spectral input is required.

- [`gaussian_compact_separated_consistency`](Papers/arxiv_2612_50207/CompactScoreCorrelation.lean#L213)
- [`gaussian_centered_compact_separated_consistency`](Papers/arxiv_2612_50207/CenteredCompactConsistency.lean#L328)

### Corollary 6.2 · Correlation estimation after selection and tuning regret

The criterion is uniformly consistent on the search set. Any measurable selection is allowed. The regret bound also assumes approximate maximization with a nonnegative tolerance tending to zero in probability. Real-valued suprema in the formal statement require boundedness, automatic for the squared-correlation criteria. No external spectral input is required.

- [`selected_error_le`](Papers/arxiv_2612_50207/Tuning.lean#L34)
- [`selected_error_tendsToZero`](Papers/arxiv_2612_50207/Tuning.lean#L113)
- [`tuningRegret_bounds`](Papers/arxiv_2612_50207/Tuning.lean#L40)
- [`approximate_maximizer_tendsToZero`](Papers/arxiv_2612_50207/Tuning.lean#L122)
- [`finite_tuningRegret_bounds`](Papers/arxiv_2612_50207/Tuning.lean#L62)

### Theorem 7.1 · Uniform consistency in the one-pair model

The spherical Gaussian model has positive limiting aspect ratios, a fixed nonempty compact set of positive penalties, and a deterministic positive bandwidth satisfying ηₙ → 0 and nηₙ⁴/log n → ∞. The Gram limit is supplied by `standardGaussianFeatureGramLimits`. The external spectral inputs are the Fan–Johnstone regular left-edge estimate and averaged local law and Fan–Sun–Wang GOE strong convergence.

- [`SphericalDesign.gaussian_smoothedCovariance_uniform_to_fresh_of_gramLimits`](Papers/arxiv_2612_50207/GaussianSmoothedFreshCovarianceFromGram.lean#L24)
- [`SphericalDesign.gaussian_smoothedCorrSq_uniform_to_fresh_of_gramLimits`](Papers/arxiv_2612_50207/GaussianSmoothedFreshCorrelationFromGram.lean#L24)

### Corollary 7.2 · Asymptotic optimality of data-dependent tuning

Theorem 7.1 applies with 0 &lt; ρ &lt; 1. The limiting oracle pair is interior to the search set, and the deterministic finite grids have mesh tending to zero. The paper allows the first exact maximizer or a rotation-equivariant approximate maximizer with vanishing error. The Gram limit is supplied by `standardGaussianFeatureGramLimits`. The external spectral inputs are the Fan–Johnstone regular left-edge estimate and averaged local law and Fan–Sun–Wang GOE strong convergence.

- [`SphericalDesign.gaussian_denseGrid_oracle_tuning_of_gramLimits`](Papers/arxiv_2612_50207/GaussianDenseGridTuningFromGram.lean#L24)
- [`SphericalDesign.gaussian_denseGrid_bayes_minimax_of_gramLimits`](Papers/arxiv_2612_50207/GaussianDenseGridDecisionFromGram.lean#L25)

### Lemma A.1 · Conditional statistical consequence of a spectral gap

Fix the data and a positive gap c. The posterior directions have unit length in each view. Either the spectrum off a distinguished unit eigenvector with two nonzero blocks has absolute value at least c, or the whole spectrum does. No external spectral input is required.

- [`posterior_conditional_distinguished`](Papers/arxiv_2612_50207/PosteriorConditional.lean#L73)
- [`posterior_conditional_full_gap`](Papers/arxiv_2612_50207/PosteriorConditional.lean#L106)
- [`randomized_posteriorUtility_le_optimal`](Papers/arxiv_2612_50207/PosteriorConditional.lean#L120)

### Proposition A.2 · Population performance at arbitrary penalties

The spherical Gaussian one-pair model has positive limiting aspect ratios and 0 ≤ ρ &lt; 1. Penalties are positive, with uniform conclusions on fixed compact subsets. The external spectral input is Fan–Sun–Wang strong convergence for polynomials in GOE matrices.

- [`SphericalDesign.gaussian_paired_full_root_uniform_on_compacts_of_fanSunWang`](Papers/arxiv_2612_50207/GaussianUniformFullRoot.lean#L28)
- [`SphericalDesign.gaussian_paired_score_limits_uniform_on_compacts`](Papers/arxiv_2612_50207/GaussianCompactScoreLimits.lean#L26)
- [`SphericalDesign.existsUnique_outlierCoordinate`](Papers/arxiv_2612_50207/OutlierCoordinate.lean#L45)
- [`SphericalDesign.performanceCoordinate_eq_stationary`](Papers/arxiv_2612_50207/PerformanceCoordinate.lean#L25)
- [`SphericalDesign.fullRootLimit_continuousAt`](Papers/arxiv_2612_50207/ContinuousFullRootLimit.lean#L66)
- [`SphericalDesign.limitingScoreLimits_continuousOn`](Papers/arxiv_2612_50207/ContinuousScoreLimits.lean#L62)
- [`SphericalDesign.exists_pos_le_limitingScoreVariances`](Papers/arxiv_2612_50207/ContinuousScoreLimits.lean#L71)
- [`SphericalDesign.edge_variance_formula`](Papers/arxiv_2612_50207/EdgeVarianceFormula.lean#L22)
- [`SphericalDesign.outlier_variance_formula`](Papers/arxiv_2612_50207/OutlierVarianceFormula.lean#L23)
- [`SphericalDesign.limitingScoreCovariance_eq_formula`](Papers/arxiv_2612_50207/ContinuousScoreCovariance.lean#L37)
- [`SphericalDesign.limitingScoreCovariance_of_le_critical`](Papers/arxiv_2612_50207/ContinuousScoreCovariance.lean#L31)
- [`SphericalDesign.limitingScoreCorrSq_eq_zero_of_le_critical`](Papers/arxiv_2612_50207/ContinuousScoreLimits.lean#L55)

### Lemma A.3 · Analytic edge coordinates

Both aspect ratios are positive, the penalty set is compact in the positive quadrant, and the signal correlation in the Schur matrix satisfies 0 ≤ ρ &lt; 1. No external spectral input is required.

- [`SphericalDesign.analytic_edge_coordinates_on_compact`](Papers/arxiv_2612_50207/AnalyticEdgeCoordinates.lean#L111)

### Proposition B.1 · An informative penalty path

In the spherical Gaussian model, the aspect ratios are 1/5 and 3/5, the signal correlation is 4/5, and the penalties are (t/5, 3t/5) for 1/10 ≤ t ≤ 3. The finite-grid comparison uses a fixed nonempty grid on that path. The external spectral input is Fan–Sun–Wang strong convergence for polynomials in GOE matrices.

- [`SphericalPath.gaussian_uniform_separation_of_fanSunWang`](Papers/arxiv_2612_50207/GaussianSphericalPathGap.lean#L33)
- [`SphericalPath.gaussian_uniform_consistency_of_fanSunWang`](Papers/arxiv_2612_50207/GaussianSphericalPathConsistency.lean#L72)
- [`SphericalPath.gaussian_path_tuning_of_fanSunWang`](Papers/arxiv_2612_50207/GaussianSphericalPathTuning.lean#L43)
- [`SphericalPath.gaussian_finite_grid_tuning_of_fanSunWang`](Papers/arxiv_2612_50207/GaussianSphericalPathTuning.lean#L63)

### Lemma B.2 · A population sufficient condition

On a nonempty compact set of positive penalties, each penalty pair admits a positive witness with positive definite stability matrix and critical squared correlation below ρ². The manuscript assumes a continuous choice of witnesses. The population conclusions are deterministic. The Gaussian sample separation also uses Fan–Sun–Wang strong convergence for polynomials in GOE matrices.

- [`SphericalDesign.informative_of_population_witness`](Papers/arxiv_2612_50207/PopulationSeparationWitness.lean#L52)
- [`SphericalDesign.population_witness_minimum_gap`](Papers/arxiv_2612_50207/PopulationSeparationWitness.lean#L75)
- [`SphericalDesign.gaussian_uniform_separation_of_population_witness`](Papers/arxiv_2612_50207/GaussianWitnessSeparation.lean#L77)

### Proposition B.3 · A nonspherical separated family

The Gaussian paired-coordinate model has marginal covariance eigenvalues 1 and 4, population canonical correlation 0.9, even dimensions, and limiting aspect ratios 1/10 and 3/10. The penalties are (t/10, 3t/10) for 1/50 ≤ t ≤ 1. The external spectral input is the ordinary CCA null upper-edge estimate of Bao et al. (Theorem 1.5, equation (1.9)).

- [`correlatedPair_uniform_separation`](Papers/arxiv_2612_50207/CorrelatedPairSeparation.lean#L318)
- [`correlatedPair_uniform_consistency`](Papers/arxiv_2612_50207/CorrelatedPairConsistency.lean#L92)
- [`correlatedPair_tuning`](Papers/arxiv_2612_50207/CorrelatedPairConsistency.lean#L128)

### Lemma B.4 · A strong-signal sufficient condition

Independent Gaussian observations have positive definite marginals and one nonzero population canonical correlation. The two population coefficient norms have finite limits, the positive aspect ratios sum to less than one, and the stated population lower bound exceeds the null edge on the capped penalty set. The external spectral input is the ordinary CCA null upper-edge estimate of Bao et al. (Theorem 1.5, equation (1.9)).

- [`gaussian_uniform_separation_of_null_edge`](Papers/arxiv_2612_50207/StrongSignalSeparation.lean#L162)
- [`gaussian_null_edges_of_standard_upper_edge`](Papers/arxiv_2612_50207/StandardGaussianNullEdge.lean#L259)
- [`standardGaussianCCAUpperEdge_of_bao`](Papers/arxiv_2612_50207/BaoNullUpperEdge.lean#L174)

### Lemma C.1 · Direct edge truncation

The bandwidth shrinks to zero and n^(ε−1)/ηₙ tends to zero. With probability tending to one, the leading root lies within ηₙ of a center whose local eigenvalue count obeys the stated bound on a grid of radii with bounded successive ratios. No external spectral input is required once this count is assumed.

- [`ridge_edge_truncation_of_local_count`](Papers/arxiv_2612_50207/RidgeEdgeTruncation.lean#L25)

### Proposition C.2 · Edge truncation for independent Gaussian views

Independent Gaussian views have positive limiting aspect ratios and deterministic penalties with positive limits. The bandwidth tends to zero above the n^(−2/3) edge scale and satisfies the remainder and polynomial bounds in the proposition. The Gram limit is supplied by `standardGaussianFeatureGramLimits`. The two external spectral inputs are the Fan–Johnstone regular left-edge estimate and averaged local law.

- [`gaussian_edgeTruncation_highProbability`](Papers/arxiv_2612_50207/GaussianEdgeTruncation.lean#L24)
- [`SphericalDesign.canonicalBulk_randomLevelEdgeEstimates_of_standardGram`](Papers/arxiv_2612_50207/GaussianLocalEdgeFromGram.lean#L890)
- [`EdgeTruncationBandwidth.of_quartic`](Papers/arxiv_2612_50207/QuarticEdgeBandwidth.lean#L63)
- [`EdgeTruncationBandwidth.power`](Papers/arxiv_2612_50207/PowerEdgeBandwidth.lean#L60)

### Lemma C.3 · Smoothed trace at a random center

Under the Gaussian hypotheses and bandwidth conditions of Proposition C.2, the random evaluation point is at least the leading noise root and converges in probability to a level at or above the limiting edge. The Gram limit is supplied by `standardGaussianFeatureGramLimits`. The two external spectral inputs are the Fan–Johnstone regular left-edge estimate and averaged local law.

- [`SphericalDesign.canonicalBulk_smoothedRidgeTrace_randomLevel_successor`](Papers/arxiv_2612_50207/GaussianRandomLevelFromGram.lean#L24)

### Proposition C.4 · Fixed-bandwidth distortion

In the spherical Gaussian one-pair model, the positive penalties are fixed. The sample size tends to infinity at a sufficiently small fixed positive bandwidth before the bandwidth tends to zero. The Gram limit is supplied by `standardGaussianFeatureGramLimits`. The external spectral inputs are the Fan–Johnstone regular left-edge estimate and averaged local law and Fan–Sun–Wang GOE strong convergence.

- [`SphericalDesign.gaussian_fixedBandwidth_distortion_of_gramLimits`](Papers/arxiv_2612_50207/FixedBandwidthDistortion.lean#L27)

### Corollary C.5 · Correlation estimation for the spectral procedure

The spherical Gaussian one-pair model has 0 ≤ ρ &lt; 1, the product of the limiting aspect ratios is below one, and the bandwidth satisfies Theorem 7.1. The Gram limit is supplied by `standardGaussianFeatureGramLimits`. The external spectral inputs are the Fan–Johnstone regular left-edge estimate and averaged local law and Fan–Sun–Wang GOE strong convergence.

- [`spectralRidge_representation`](Papers/arxiv_2612_50207/SpectralRidgeRepresentation.lean#L68)
- [`SphericalDesign.gaussian_paired_spectralPenalties_compact`](Papers/arxiv_2612_50207/GaussianSpectralPenaltyCompact.lean#L32)
- [`SphericalDesign.gaussian_spectralCorrSq_consistent_of_gramLimits`](Papers/arxiv_2612_50207/GaussianSpectralCorrelation.lean#L28)

## Formalization Notes

The two original packages have different toolchains. This port puts the manuscript
proofs and the [Gaussian Gram limits](Papers/arxiv_2612_50207/GaussianGramLimits.lean)
in one namespace. The declarations that take `StandardGaussianFeatureGramLimits` as
an argument can use `standardGaussianFeatureGramLimits` at that argument. The
underlying laws concern the empirical spectrum and its upper edge at identity
population covariance.

Theorem 6.1, Corollary 6.2 and Lemmas A.1, A.3 and C.1 need no external spectral
estimate. The remaining twelve results take one or more of the following estimates
as explicit hypotheses, as described in the paper.

- [Strong convergence of GOE polynomials](Papers/arxiv_2612_50207/GOEPolynomialConvergence.lean)
  (Fan, Sun and Wang, 2021, Theorem 4.3).
- [The upper edge for ordinary CCA under independence](Papers/arxiv_2612_50207/BaoNullUpperEdge.lean)
  (Bao, Hu, Pan and Zhou, 2019, Theorem 1.5).
- [The regular left edge](Papers/arxiv_2612_50207/FanJohnstoneInput.lean) and
  [the averaged local law](Papers/arxiv_2612_50207/FanJohnstoneAveragedFiber.lean)
  for signed sample covariance matrices (Fan and Johnstone, 2022, Theorems 2.7, 2.9(b) and 3.5).

The two centering conventions use the original divisor n. The centered model
uses n − 1 independent contrasts. The [spherical path](Papers/arxiv_2612_50207/SphericalPathModelBounds.lean)
and the [paired coordinate model](Papers/arxiv_2612_50207/CorrelatedPairSeparation.lean)
give concrete nonempty compact search sets. The [variance lower bound](Papers/arxiv_2612_50207/RidgeNormalization.lean)
justifies division by the fitted variances under the assumptions of Theorem 6.1.
The [zero variance convention](Papers/arxiv_2612_50207/Population.lean) is explicit.
In Theorem 7.1 the [inverse correction estimate](Papers/arxiv_2612_50207/GaussianInverseCorrectionFromGram.lean)
counts noninvertibility as a failure, including at the bulk edge. The formalization
covers the theoretical results, excluding the simulations and data analysis.

## Build

Run `lake exe cache get` and `lake build` from this directory. For the repository
checks run `python3 .lake/packages/PaperLib/scripts/period_ci.py check-static --paper-dir .`
and `python3 .lake/packages/PaperLib/scripts/period_ci.py audit --paper-dir .`.
