# High-Dimensional Prediction with Covariate Measurement Error: Minimax Rates and Spectral Instance Optimality

This package formalizes [arXiv:2612.42617v1](https://arxiv.org/abs/2612.42617v1) in Lean 4.37.0.
See [formalization.yaml](formalization.yaml) for the source version and principal declarations.

## Source & Attribution

Hien Dang, Pratik Patil, and Alessandro Rinaldo, [High-Dimensional Prediction with Covariate Measurement Error: Minimax Rates and Spectral Instance Optimality](https://arxiv.org/abs/2612.42617v1), [arXiv:2612.42617v1](https://arxiv.org/abs/2612.42617v1) (2026), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

This package adapts the proofs from the authors’ [Lean companion](https://pratikpatil.io/lean/measurement-error/) to Lean 4.37.0 and the Formal Papers namespace.
The adaptation updates Mathlib references and proof steps and reorganizes the imports.
The Lean code and documentation are licensed under [Apache 2.0](LICENSE).
Pratik Patil developed the formalization with AI assistance.

## Formalization Notes

The prediction problem uses a fresh noisy covariate at test time.
Proposition 3.1 gives the regression on the observed covariates and the conditional moments of the residual.
The discussion following it decomposes prediction risk and compares two benchmarks.
Proposition A.1 restates the regression and risk identities and gives independence of the residual from the observed design when the response error is independent of the latent design and measurement errors.
Theorem 4.1 gives the minimax lower bound, Theorem 4.2 gives the matching rate, and Theorem 4.3 compares the proposed estimator with all deterministic measurable spectral filters at a fixed instance.

The identity [`modelLearningRisk_eq_predictionDifference`](Papers/arxiv_2612_42617/MeasurementErrorIdentities.lean#L204) holds for any training measure.
The proof integrates the nonnegative loss over the test law first, so the training measure need not have total mass one.
Taking the training measure to be a probability law recovers the form used in the paper.

For Theorem 4.2 the covariance class contains a nonzero member for every sufficiently large sample size.
Lean writes the iteration count as $q=k+1$ and proves the minimax bound for $2q\ge\nu$.
The paper uses the strict inequality $2q>\nu$, which we retain for spectral instance optimality in Theorem 4.3.

Three details clarify the correspondence with v1.

- **Introduction.** The lower bound for constant measurement variance concerns classes with unrestricted eigenbases and a leading eigenvalue bounded away from zero, as in Section 4.1.
  Spectral decay alone allows the entire signal to shrink.
- **Remark after Corollary 5.6.** For the logarithmic correction, we use $1+\log j$ so the weight is defined at $j=1$.
  The proof also covers $\log j$ for $j\ge 2$ with the first eigenvalue specified separately.
- **Lemma E.8.** The proof sums over the distinct eigenvalues of the two matrices.
  This handles a jump of the filter at an eigenvalue directly, without a continuity assumption in the integration by parts step.

The tables link to starting points in the proofs.
Several results use more than one declaration.
The [companion index](https://pratikpatil.io/lean/measurement-error/#results) lists related proofs in the original namespace.

## Main results

| Result | Topic | Lean declaration |
| --- | --- | --- |
| Proposition 3.1 and the discussion that follows | Regression under measurement error and prediction risk | [`observedRegression_pinv`](Papers/arxiv_2612_42617/MeasurementErrorIdentities.lean#L139)<br>[`predictionRisk_pinv`](Papers/arxiv_2612_42617/MeasurementErrorIdentities.lean#L242)<br>[`modelLearningRisk_eq_predictionDifference`](Papers/arxiv_2612_42617/MeasurementErrorIdentities.lean#L204) |
| Theorem 4.1 | General minimax lower bound | [`general_minimax_lower_bound`](Papers/arxiv_2612_42617/GeneralMinimax.lean#L176) |
| Theorem 4.2 | Matching minimax rate | [`thresholdTikhonov_minimax_matching_rate_of_vanishingTrace`](Papers/arxiv_2612_42617/TraceOptimality.lean#L28) |
| Theorem 4.3 | Spectral instance optimality | [`allSpectralInstanceOptimality_of_vanishingTrace`](Papers/arxiv_2612_42617/TraceOptimality.lean#L58) |
| Corollary 5.1 | Polynomial decay | [`polynomial_minimax_printed_tuning`](Papers/arxiv_2612_42617/PolynomialPrintedTuning.lean#L41)<br>[`polynomial_allSpectralInstance_printed_tuning`](Papers/arxiv_2612_42617/PolynomialInstanceCorollary.lean#L29) |
| Proposition 5.2 | Lower bound for unthresholded iterated Tikhonov | [`polynomial_unthresholded_tikhonov_lower`](Papers/arxiv_2612_42617/UnthresholdedPolynomial.lean#L34) |
| Corollary 5.3 | Polynomial excess risk above the clean oracle | [`polynomial_cleanExcess_printed_tuning`](Papers/arxiv_2612_42617/PolynomialCleanExcess.lean#L98)<br>[`polynomial_allSpectralInstance_cleanExcess`](Papers/arxiv_2612_42617/PolynomialInstanceCorollary.lean#L172) |
| Corollary 5.4 | Exponential decay | [`exponential_minimax_printed_tuning`](Papers/arxiv_2612_42617/ExponentialPrintedTuning.lean#L29)<br>[`exponential_allSpectralInstance_printed_tuning`](Papers/arxiv_2612_42617/ExponentialInstanceCorollary.lean#L29) |
| Corollary 5.5 | Gaussian decay | [`gaussianDecay_minimax_printed_tuning`](Papers/arxiv_2612_42617/GaussianDecayPrintedTuning.lean#L114)<br>[`gaussianDecay_allSpectralInstance_printed_tuning`](Papers/arxiv_2612_42617/GaussianDecayInstanceCorollary.lean#L29) |
| Corollary 5.6 | Uniformly bounded positive rank, with a fixed positive spectral gap | [`finiteRank_thresholdTikhonov_matching_rate`](Papers/arxiv_2612_42617/FiniteRankMinimax.lean#L190)<br>[`finiteRank_allSpectralInstanceOptimality`](Papers/arxiv_2612_42617/FiniteRankInstance.lean#L148) |

## Supplement

| Result | Topic | Lean declaration |
| --- | --- | --- |
| Proposition A.1 | Regression under measurement error | [`observedRegression_pinv`](Papers/arxiv_2612_42617/MeasurementErrorIdentities.lean#L139)<br>[`predictionRisk_pinv`](Papers/arxiv_2612_42617/MeasurementErrorIdentities.lean#L242) |
| Lemma B.1 | Critical smoothness exponent | [`criticalSmoothness`](Papers/arxiv_2612_42617/CriticalSmoothness.lean#L280) |
| Proposition D.1 | Latent minimax lower bound | [`latent_minimax_lower_bound`](Papers/arxiv_2612_42617/LatentMinimaxLower.lean#L35) |
| Proposition D.2 | Noise minimax lower bound | [`noise_minimax_lower_bound`](Papers/arxiv_2612_42617/NoiseMinimaxLower.lean#L106) |
| Lemma D.3 | Spherical packing | [`spherical_packing`](Papers/arxiv_2612_42617/NoiseMinimaxLower.lean#L135) |
| Lemma E.1 | Latent complexity and the clean crossover | [`vanishingTrace_iff_cleanCrossoverScale_tendsto`](Papers/arxiv_2612_42617/LatentComplexity.lean#L128) |
| Lemma E.2 | Crossover scale and latent functional | [`crossover_latent_functional`](Papers/arxiv_2612_42617/CrossoverLatentRate.lean#L167) |
| Lemma E.3 | Covariance concentration | [`gaussian_covariance_concentration`](Papers/arxiv_2612_42617/TunedCovarianceConcentration.lean#L48) |
| Lemma E.4 | Covariance comparison at the measurement error scale | [`measurementScaleComparison`](Papers/arxiv_2612_42617/MeasurementScaleComparison.lean#L113) |
| Lemma E.5 | Gaussian fourth-order calculation | [`regularizedDeviation_sandwich_moment`](Papers/arxiv_2612_42617/GaussianCovarianceMoment.lean#L274) |
| Lemma E.6 | Concentration of resolvent powers | [`tuned_resolventPower_concentration`](Papers/arxiv_2612_42617/ResolventPowerConcentration.lean#L233) |
| Lemma E.7 | Sum bounds | [`source_sum_bounds`](Papers/arxiv_2612_42617/SourceSumBounds.lean#L110) |
| Lemma E.8 | Rank–trace inequality | [`rank_trace_inequality`](Papers/arxiv_2612_42617/RankTraceInequality.lean#L229) |
| Lemma E.9 | Total variation of the thresholded response | [`tikhonovVariance_variation`](Papers/arxiv_2612_42617/ThresholdVariation.lean#L150) |
| Proposition F.1 | Lower bound on latent part | [`spectral_latent_lower`](Papers/arxiv_2612_42617/InstanceLatentBound.lean#L207) |
| Proposition F.2 | Lower bound on the perturbation part | [`spectral_measurement_lower`](Papers/arxiv_2612_42617/InstanceMeasurementBound.lean#L152) |
| Lemma F.3 | Instance sum bounds | [`instance_sum_bounds`](Papers/arxiv_2612_42617/InstanceSumBounds.lean#L319) |
| Proposition H.1 | Minimax rate with known covariance | [`knownCovariance_minimax_matching_rate`](Papers/arxiv_2612_42617/KnownCovariance.lean#L207) |

## Supporting claims

| Result | Topic | Lean declaration |
| --- | --- | --- |
| Introduction | Averaging measurements of one latent feature | [`repeated_measurement_model`](Papers/arxiv_2612_42617/RepeatedMeasurements.lean#L78) |
| Introduction | Uniform consistency and repeat counts | [`minimax_consistency_iff`](Papers/arxiv_2612_42617/MeasurementConsistency.lean#L194)<br>[`polynomial_repeat_count_precision`](Papers/arxiv_2612_42617/PolynomialPrecisionPhase.lean#L218) |
| Section 3 | The filter and its variance | [`thresholdTikhonov_response`](Papers/arxiv_2612_42617/SpectralFilter.lean#L198)<br>[`tikhonovVariance_expected_trace`](Papers/arxiv_2612_42617/GoodEventVariance.lean#L204)<br>[`tikhonovVariance_trace_antitone`](Papers/arxiv_2612_42617/ThresholdingSaturation.lean#L51) |
| Section 4.2 | Uniform decay and mean trace | [`trace_div_dimension_of_uniform_decay`](Papers/arxiv_2612_42617/CovarianceFamilyChecks.lean#L274) |
| Section 4.2 | Failure at and below exponent one | [`polynomial_effectiveDimension_failure`](Papers/arxiv_2612_42617/CovarianceFamilyChecks.lean#L233) |
| Section 5 | Saturation in the polynomial and exponential families | [`below_saturation_limits`](Papers/arxiv_2612_42617/ThresholdingSaturation.lean#L157) |
| Section 5 | Loss of the minimax rate without thresholding | [`unthresholded_exponent_gap`](Papers/arxiv_2612_42617/ThresholdingSaturation.lean#L68) |
| Section 5 | Precision at both benchmarks | [`polynomial_bounded_precision`](Papers/arxiv_2612_42617/PolynomialPrecisionPhase.lean#L55) |
| Remark after Corollary 5.6 | Two additional covariance families | [`generalExponential_covariance_bounds`](Papers/arxiv_2612_42617/AdditionalCovarianceFamilies.lean#L302)<br>[`logPolynomial_covariance_bounds`](Papers/arxiv_2612_42617/AdditionalCovarianceFamilies.lean#L310)<br>[`logPolynomialTail_covariance_bounds`](Papers/arxiv_2612_42617/AdditionalCovarianceFamilies.lean#L366) |
| Appendix B.1 | Linear kernel and projected coefficient | [`hasScoreCovariance_iff_integral`](Papers/arxiv_2612_42617/LinearKernelSource.lean#L265) |
| Appendix B.1 | Weighted source representation | [`inOrientedSourceBall_iff_sourceRadiusSq_of_supported`](Papers/arxiv_2612_42617/CriticalSmoothness.lean#L89) |
| Appendix C | Covariance families and crossover scales | [`trace_limits_of_uniform_bound`](Papers/arxiv_2612_42617/CovarianceFamilyChecks.lean#L151) |
| Appendix C | Threshold counts and tail mass | [`effectiveDimension_counting_bounds`](Papers/arxiv_2612_42617/CovarianceFamilyChecks.lean#L34) |

## Verification

From the package directory, run the following commands.

```sh
lake exe cache get
python3 .lake/packages/PaperLib/scripts/period_ci.py check-static --paper-dir .
python3 .lake/packages/PaperLib/scripts/period_ci.py audit --paper-dir .
```
