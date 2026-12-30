/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.SpectralFilter
public import Papers.arxiv_2612_42617.FilterRisk
public import Papers.arxiv_2612_42617.WhitenedCovariance

/-!
# Prediction risk for a spectral estimator

The eigenvalue response is G(t) = t f(t). The variance multiplier is t f(t)^2,
including on the null space of the sample covariance.
-/

@[expose] public section

open MeasureTheory Matrix ProbabilityTheory
open scoped Matrix.Norms.L2Operator ENNReal NNReal

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- Matrix taking training responses to fitted coefficients. -/
noncomputable def spectralWeights (f : ℝ → ℝ) (X : Design n p) : Matrix (Fin p) (Fin n) ℝ :=
  (n : ℝ)⁻¹ • (cfc f (sampleCovariance X) * (designMatrix X)ᵀ)

/-- The coefficient estimator obtained by applying the spectral weights to y. -/
noncomputable def spectralEstimator (f : ℝ → ℝ) : ObservedTraining n p → Feature p :=
  linearResponseFit (spectralWeights f)

theorem measurable_spectralWeights {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (spectralWeights (n := n) (p := p) f) := by
  have hX : Continuous (designMatrix (n := n) (p := p)) :=
    continuous_matrix fun i j => (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin p) j).continuous.comp
      (continuous_apply i)
  have hF := measurable_matrixSpectralFilter (p :=
    p) (continuous_sampleCovariance (n := n)).measurable
    (fun X => (sampleCovariance_posSemidef X).isHermitian) hf
  have hm : Continuous (fun z : Covariance p × Matrix (Fin p) (Fin n) ℝ => z.1 * z.2) :=
    continuous_fst.matrix_mul continuous_snd
  change Measurable (fun X : Design n p => (n : ℝ)⁻¹ • (cfc f (sampleCovariance X) *
    (designMatrix X)ᵀ))
  simpa only [Pi.smul_def, Function.comp_def] using
    (hm.measurable.comp (hF.prodMk hX.matrix_transpose.measurable)).const_smul (n : ℝ)⁻¹

theorem measurable_spectralEstimator {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (spectralEstimator (n := n) (p := p) f) :=
  measurable_linearResponseFit (measurable_spectralWeights hf)

private lemma filter_times_cov (f : ℝ → ℝ) (S : Covariance p) (hS : S.IsHermitian) :
    cfc f S * S = cfc (fun t => t * f t) S := by
  rw [show (fun t => t * f t) = (fun t => f t * t) by funext t; ring,
    cfc_mul f (fun t => t) S (continuousOn_matrixSpectrum _ _) continuous_id.continuousOn,
    cfc_id' ℝ S hS.isSelfAdjoint]

theorem spectralWeights_design (f : ℝ → ℝ) (X : Design n p) :
    spectralWeights f X * designMatrix X = cfc (fun t => t * f t) (sampleCovariance X) := by
  rw [← filter_times_cov f _ (sampleCovariance_posSemidef X).isHermitian]
  simp only [spectralWeights, sampleCovariance, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

theorem spectralWeights_gram (f : ℝ → ℝ) (X : Design n p) :
    spectralWeights f X * (spectralWeights f X)ᵀ =
      (n : ℝ)⁻¹ • cfc (fun t => t * f t ^ 2) (sampleCovariance X) := by
  let S := sampleCovariance X
  have hF : (cfc f S)ᵀ = cfc f S :=
    (show IsSelfAdjoint (cfc f S) from cfc_predicate f S).isHermitian.isSymm.eq
  have hs : (spectralWeights f X)ᵀ = (n : ℝ)⁻¹ • (designMatrix X * cfc f S) := by
    change ((n : ℝ)⁻¹ • (cfc f S * (designMatrix X)ᵀ))ᵀ = _
    rw [transpose_smul, transpose_mul, transpose_transpose, hF]
  rw [hs, Matrix.mul_smul, ← Matrix.mul_assoc, spectralWeights_design]
  congr 1
  change cfc (fun t => t * f t) S * cfc f S = _
  rw [← cfc_mul (fun t => t * f t) f S (continuousOn_matrixSpectrum _ _)
    (continuousOn_matrixSpectrum _ _)]
  congr 1
  funext t
  ring

/-- The equivalent variance expression in the paper. The reciprocal spectral
multiplier is zero on the null space of the sample covariance. -/
theorem spectralVariance_pseudoinverse (f : ℝ → ℝ) (S : Covariance p) (hS : S.IsHermitian) :
    cfc (fun t => t * f t ^ 2) S =
      cfc (fun t : ℝ => t⁻¹) S * (cfc (fun t => t * f t) S) ^ 2 := by
  rw [← cfc_pow (fun t => t * f t) 2 S (continuousOn_matrixSpectrum _ _) hS.isSelfAdjoint,
    ← cfc_mul _ _ S (continuousOn_matrixSpectrum _ _) (continuousOn_matrixSpectrum _ _)]
  congr 1
  funext t
  by_cases ht : t = 0
  · simp [ht]
  · field_simp

/-- The conditional bias of the spectral estimator for a fixed design X. -/
noncomputable def spectralBias (f : ℝ → ℝ) (β : Feature p) (X : Design n p) : Feature p :=
  WithLp.toLp 2 ((cfc (fun t => t * f t) (sampleCovariance X) - 1) *ᵥ β.ofLp)

theorem linearResponseBias_spectralWeights (f : ℝ → ℝ) (β : Feature p) (X : Design n p) :
    linearResponseBias (spectralWeights f) β X = spectralBias f β X := by
  have hFit : fittedResponse β X = designMatrix X *ᵥ β.ofLp := rfl
  simp only [linearResponseBias, linearResponseFit, spectralBias, hFit, mulVec_mulVec,
    spectralWeights_design, sub_mulVec, one_mulVec, WithLp.toLp_sub, WithLp.toLp_ofLp]

/-- Bias squared plus the conditional variance trace in the observed design. -/
noncomputable def spectralRiskAtDesign (f : ℝ → ℝ) (Q : Covariance p) (β : Feature p)
    (v : ℝ) (X : Design n p) : ℝ :=
  quadraticLoss Q (spectralBias f β X) +
  v / n * (Q * cfc (fun t => t * f t ^ 2) (sampleCovariance X)).trace

private lemma spectralRiskAtDesign_eq (f : ℝ → ℝ) (Q : Covariance p) (β : Feature p)
    (v : ℝ) (X : Design n p) :
    quadraticLoss Q (linearResponseBias (spectralWeights f) β X) +
        v * (Q * (spectralWeights f X * (spectralWeights f X)ᵀ)).trace =
      spectralRiskAtDesign f Q β v X := by
  rw [spectralRiskAtDesign, linearResponseBias_spectralWeights, spectralWeights_gram,
    Matrix.mul_smul, Matrix.trace_smul]
  simp only [smul_eq_mul, div_eq_mul_inv, mul_assoc]

/-- The two design expectations exist as nonnegative extended integrals.
A finite unconditional second moment of the fitted estimator is unnecessary. -/
theorem lintegral_spectralRiskAtDesign {f : ℝ → ℝ} (hf : Measurable f) {Q : Covariance p}
    (hQ : Q.PosSemidef) (β : Feature p) {v : ℝ} (hv : 0 ≤ v) (ρ : Measure (Design n p)) :
    (∫⁻ X, ENNReal.ofReal (spectralRiskAtDesign f Q β v X) ∂ρ) =
      (∫⁻ X, ENNReal.ofReal (quadraticLoss Q (spectralBias f β X)) ∂ρ) +
      ∫⁻ X, ENNReal.ofReal (v / n * (Q * cfc (fun t => t *
        f t ^ 2) (sampleCovariance X)).trace) ∂ρ := by
  have hb : Measurable (fun X : Design n p => spectralBias f β X) := by
    simpa only [← linearResponseBias_spectralWeights] using!
      measurable_linearResponseBias (measurable_spectralWeights hf) β
  have hb' : Measurable (fun X : Design n p =>
    ENNReal.ofReal (quadraticLoss Q (spectralBias f β X))) := by
    unfold quadraticLoss dotProduct mulVec
    fun_prop
  have hvar (X : Design n p) : 0 ≤ v / n * (Q * cfc (fun t => t *
    f t ^ 2) (sampleCovariance X)).trace := by
    let A := spectralWeights f X
    have he : v / n * (Q * cfc (fun t => t * f t ^ 2) (sampleCovariance X)).trace =
        v * (Q * (A * Aᵀ)).trace := by
      simp only [A, spectralWeights_gram, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, div_eq_mul_inv, mul_assoc]
    rw [he, ← Matrix.mul_assoc, trace_mul_comm]
    apply mul_nonneg hv
    simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      (hQ.conjTranspose_mul_mul_same A).trace_nonneg
  simp only [spectralRiskAtDesign, ENNReal.ofReal_add (quadraticLoss_nonneg hQ _) (hvar _)]
  exact lintegral_add_left hb' _

/-- The conditional learning risk under the actual response law, simultaneously
for every scalar spectral filter on a single set of full design measure. -/
theorem conditionalSpectralLearningRisk {μ : Measure (LatentTraining n p)}
    [IsProbabilityMeasure μ] {D : Covariance p} {c σ₀sq : ℝ≥0} (hD : D.PosSemidef) (hc : 0 < c)
    (hadm : AdmissibleTraining μ D c σ₀sq) (θ : Feature p) :
    ∀ᵐ X ∂gaussianRows n (observedCovariance D c), ∀ f : ℝ → ℝ,
      (∫ y, quadraticLoss (observedCovariance D c) (spectralEstimator f (X, y) -
        predictiveCoefficient D c θ) ∂condDistrib (trainingResponse θ) trainingCovariates μ X) =
      spectralRiskAtDesign f (observedCovariance D c) (predictiveCoefficient D c θ)
        (σ₀sq + measurementLoss D c θ) X := by
  filter_upwards [observedConditionalLinearResponseRisk hD hc hadm θ] with X hX f
  simpa only [spectralEstimator, spectralRiskAtDesign_eq] using hX (spectralWeights f)

/-- Exact population learning risk for every Borel spectral filter, for all the
conditional response laws allowed by the measurement model with positive noise. -/
theorem spectralLearningRisk {μ : Measure (LatentTraining n p)} {D : Covariance p}
    {c σ₀sq : ℝ≥0} (hD : D.PosSemidef) (hc : 0 < c)
    (hadm : AdmissibleTraining μ D c σ₀sq) (θ : Feature p) {f : ℝ → ℝ} (hf : Measurable f) :
    learningRisk (observedTrainingLaw μ θ) D c θ (spectralEstimator f) =
      ∫⁻ X, ENNReal.ofReal (spectralRiskAtDesign f (observedCovariance D c)
        (predictiveCoefficient D c θ) (σ₀sq + measurementLoss D c θ) X)
        ∂gaussianRows n (observedCovariance D c) := by
  simpa only [spectralEstimator, spectralRiskAtDesign_eq] using
    observedLinearResponseRisk hD hc hadm θ (measurable_spectralWeights hf)

/-- Exact risk at zero measurement variance, including singular clean covariances. -/
theorem noiselessSpectralLearningRisk {μ : Measure (LatentTraining n p)} {D : Covariance p}
    {σ₀sq : ℝ≥0} (hD : D.PosSemidef) (hadm : AdmissibleTraining μ D 0 σ₀sq)
    (θ : Feature p) {f : ℝ → ℝ} (hf : Measurable f) :
    modelLearningRisk (observedTrainingLaw μ θ) D 0 θ (spectralEstimator f) =
      ∫⁻ X, ENNReal.ofReal (spectralRiskAtDesign f D θ σ₀sq X) ∂gaussianRows n D := by
  simpa only [spectralEstimator, spectralRiskAtDesign_eq] using
    noiselessLinearResponseRisk hD hadm θ (measurable_spectralWeights hf)

end Papers.arxiv_2612_42617
