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

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw

/-!
# Gaussian measurement error and prediction

This file defines the model and states the reduction for positive measurement variance.
The other modules give the one-row, training-array, and prediction risk proofs.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2612_42617

/-- A real feature vector with the Euclidean norm. -/
abbrev Feature (p : ℕ) := EuclideanSpace ℝ (Fin p)

/-- A real square matrix. Positivity is imposed separately when needed. -/
abbrev Covariance (p : ℕ) := Matrix (Fin p) (Fin p) ℝ

/-- A design with one feature vector for each of the n observations. -/
abbrev Design (n p : ℕ) := Fin n → Feature p

/-- A real response for each of the n observations. -/
abbrev Response (n : ℕ) := Fin n → ℝ

/-- The training triple ((Z, U), ε), where the first two arrays contain feature rows. -/
abbrev LatentTraining (n p : ℕ) := (Design n p × Design n p) × Response n

/-- The observed training data (X, y) available to a coefficient estimator. -/
abbrev ObservedTraining (n p : ℕ) := Design n p × Response n

/-- The fresh test triple ((z, u), ε). -/
abbrev LatentTest (p : ℕ) := (Feature p × Feature p) × ℝ

variable {n p : ℕ}

/-- The linear prediction at x with coefficient θ. -/
def predict (x θ : Feature p) : ℝ :=
  dotProduct x.ofLp θ.ofLp

/-- The quadratic form of the coefficient error a under covariance cov. -/
def quadraticLoss (cov : Covariance p) (a : Feature p) : ℝ :=
  dotProduct a.ofLp (cov.mulVec a.ofLp)

/-- Covariance of isotropic measurement error with variance c in each coordinate. -/
def isotropicCovariance (p : ℕ) (c : ℝ≥0) : Covariance p :=
  (c : ℝ) • (1 : Covariance p)

/-- The sum of the latent covariance and the measurement error covariance. -/
def observedCovariance (D : Covariance p) (c : ℝ≥0) : Covariance p :=
  D + isotropicCovariance p c

theorem observedCovariance_posDef {D : Covariance p} {c : ℝ≥0}
    (hD : D.PosSemidef) (hc : 0 < c) : (observedCovariance D c).PosDef :=
  Matrix.PosDef.posSemidef_add hD ((Matrix.PosDef.one (R := ℝ) (n := Fin p)).smul
    (show 0 < (c : ℝ) from hc))

/-- The observed regression coefficient for c > 0, allowing a singular clean covariance. -/
noncomputable def predictiveCoefficient (D : Covariance p) (c : ℝ≥0)
    (θ : Feature p) : Feature p :=
  WithLp.toLp 2 (((observedCovariance D c)⁻¹ * D).mulVec θ.ofLp)

/-- The additional oracle loss due to observing the feature with measurement error. -/
noncomputable def measurementLoss (D : Covariance p) (c : ℝ≥0) (θ : Feature p) : ℝ :=
  (c : ℝ) * quadraticLoss (D * (observedCovariance D c)⁻¹) θ

/-- The law of an array of independent centered Gaussian rows with common covariance D. -/
noncomputable def gaussianRows (n : ℕ) (D : Covariance p) : Measure (Design n p) :=
  Measure.pi (fun _ : Fin n => multivariateGaussian (0 : Feature p) D)

/-- The latent design and the measurement errors have independent Gaussian row laws. -/
def HasTrainingDesign (μ : Measure (LatentTraining n p)) (D : Covariance p)
    (c : ℝ≥0) : Prop :=
  HasLaw Prod.fst ((gaussianRows n D).prod (gaussianRows n (isotropicCovariance p c))) μ

/-- The noisy covariates supplied to the estimator. -/
def trainingCovariates (s : LatentTraining n p) : Design n p :=
  s.1.1 + s.1.2

/-- The latent linear signal plus the response errors in the training sample. -/
def trainingResponse (θ : Feature p) (s : LatentTraining n p) : Response n :=
  fun i => predict (s.1.1 i) θ + s.2 i

/-- The covariates and responses observed by the estimator. -/
def observation (θ : Feature p) (s : LatentTraining n p) : ObservedTraining n p :=
  (trainingCovariates s, trainingResponse θ s)

/-- The distribution of the observed data induced by the latent training law. -/
noncomputable def observedTrainingLaw (μ : Measure (LatentTraining n p))
    (θ : Feature p) : Measure (ObservedTraining n p) :=
  μ.map (observation θ)

/-- The part of the latent signal left after prediction from the noisy covariates. -/
noncomputable def gaussianRemainder (D : Covariance p) (c : ℝ≥0) (θ : Feature p)
    (s : LatentTraining n p) : Response n :=
  fun i => predict (s.1.1 i) θ - predict (trainingCovariates s i) (predictiveCoefficient D c θ)

/-- The response minus its prediction from the observed covariates. -/
noncomputable def responseResidual (D : Covariance p) (c : ℝ≥0) (θ : Feature p)
    (s : LatentTraining n p) : Response n :=
  fun i => trainingResponse θ s i -
    predict (trainingCovariates s i) (predictiveCoefficient D c θ)

theorem trainingResponse_eq_predict_add_residual (D : Covariance p) (c : ℝ≥0)
    (θ : Feature p) (s : LatentTraining n p) (i : Fin n) :
    trainingResponse θ s i =
      predict (trainingCovariates s i) (predictiveCoefficient D c θ) +
        responseResidual D c θ s i := by
  simp [responseResidual]

/-- The sigma algebra generated by the pair (Z,U). -/
abbrev latentTrainingSigma (n p : ℕ) : MeasurableSpace (LatentTraining n p) :=
  MeasurableSpace.comap Prod.fst inferInstance

/-- The sigma algebra generated by X. -/
abbrev observedTrainingSigma (n p : ℕ) : MeasurableSpace (LatentTraining n p) :=
  MeasurableSpace.comap trainingCovariates inferInstance

/-- Each coordinate has conditional mean zero given the σ-algebra m. -/
def CondCentered {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (m : MeasurableSpace Ω) (g : Ω → Response n) : Prop :=
  ∀ i, μ[(fun ω => g ω i) | m] =ᵐ[μ] 0

/-- When g is conditionally centered, this is its conditional covariance. -/
noncomputable def condSecondMoment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (m : MeasurableSpace Ω) (g : Ω → Response n) : Ω → Covariance n :=
  fun ω i j => (μ[(fun s => g s i * g s j) | m]) ω

/-- The response errors are square integrable and centered given both design arrays. -/
def HasCenteredTrainingErrors (μ : Measure (LatentTraining n p)) : Prop :=
  (∀ i : Fin n, MemLp (fun s => s.2 i) 2 μ) ∧
    CondCentered μ (latentTrainingSigma n p) Prod.snd

/-- The Gaussian design reduction, including independence of the Gaussian remainder. -/
def GaussianRemainderStatement (n p : ℕ) : Prop :=
  ∀ (μ : Measure (LatentTraining n p)) (D : Covariance p) (c : ℝ≥0) (θ : Feature p),
    IsProbabilityMeasure μ → D.PosSemidef → 0 < c → HasTrainingDesign μ D c →
    HasLaw trainingCovariates (gaussianRows n (observedCovariance D c)) μ ∧
      0 ≤ measurementLoss D c θ ∧
      HasLaw (gaussianRemainder D c θ)
        (Measure.pi (fun _ : Fin n => gaussianReal 0 (measurementLoss D c θ).toNNReal)) μ ∧
      IndepFun (gaussianRemainder D c θ) trainingCovariates μ

/-- The observed regression assertion under exact conditional response moments. -/
def ObservedRegressionStatement (n p : ℕ) : Prop :=
  ∀ (μ : Measure (LatentTraining n p)) (D : Covariance p)
    (c : ℝ≥0) (θ : Feature p) (σ₀sq : ℝ),
    IsProbabilityMeasure μ → D.PosSemidef → 0 < c → 0 < σ₀sq →
    HasTrainingDesign μ D c → HasCenteredTrainingErrors μ →
    (condSecondMoment μ (latentTrainingSigma n p) Prod.snd
      =ᵐ[μ] fun _ => σ₀sq • (1 : Covariance n)) →
    CondCentered μ (observedTrainingSigma n p) (responseResidual D c θ) ∧
      (condSecondMoment μ (observedTrainingSigma n p) (responseResidual D c θ)
        =ᵐ[μ] fun _ => (σ₀sq + measurementLoss D c θ) • (1 : Covariance n))

/-- The minimax response moment class uses a positive semidefinite matrix difference. -/
def ObservedCovarianceCeilingStatement (n p : ℕ) : Prop :=
  ∀ (μ : Measure (LatentTraining n p)) (D : Covariance p)
    (c : ℝ≥0) (θ : Feature p) (σ₀sq : ℝ),
    IsProbabilityMeasure μ → D.PosSemidef → 0 < c → 0 < σ₀sq →
    HasTrainingDesign μ D c → HasCenteredTrainingErrors μ →
    (∀ᵐ s ∂μ, (σ₀sq • (1 : Covariance n) -
      condSecondMoment μ (latentTrainingSigma n p) Prod.snd s).PosSemidef) →
    CondCentered μ (observedTrainingSigma n p) (responseResidual D c θ) ∧
      (∀ᵐ s ∂μ, ((σ₀sq + measurementLoss D c θ) • (1 : Covariance n) -
        condSecondMoment μ (observedTrainingSigma n p) (responseResidual D c θ) s).PosSemidef)

/-- Independence of the whole response error from (Z,U) suffices for ξ to be independent of X. -/
def ObservedResidualIndependenceStatement (n p : ℕ) : Prop :=
  ∀ (μ : Measure (LatentTraining n p)) (D : Covariance p) (c : ℝ≥0) (θ : Feature p),
    IsProbabilityMeasure μ → D.PosSemidef → 0 < c → HasTrainingDesign μ D c →
    IndepFun (Prod.snd : LatentTraining n p → Response n) Prod.fst μ →
    IndepFun (responseResidual D c θ) trainingCovariates μ

/-- The latent test covariate plus its measurement error. -/
def testCovariate (s : LatentTest p) : Feature p :=
  s.1.1 + s.1.2

/-- The latent test signal plus the response error. -/
def testResponse (θ : Feature p) (s : LatentTest p) : ℝ :=
  predict s.1.1 θ + s.2

/-- The latent test covariate and its measurement error are independent Gaussians. -/
def HasTestDesign (μ : Measure (LatentTest p)) (D : Covariance p) (c : ℝ≥0) : Prop :=
  HasLaw Prod.fst ((multivariateGaussian (0 : Feature p) D).prod
    (multivariateGaussian (0 : Feature p) (isotropicCovariance p c))) μ

/-- The σ-algebra generated by the latent test covariate and its measurement error. -/
abbrev latentTestSigma (p : ℕ) : MeasurableSpace (LatentTest p) :=
  MeasurableSpace.comap Prod.fst inferInstance

/-- The test response error is square integrable and centered given the design pair. -/
def HasCenteredTestError (μ : Measure (LatentTest p)) : Prop :=
  MemLp Prod.snd 2 μ ∧ (μ[Prod.snd | latentTestSigma p] =ᵐ[μ] 0)

/-- The actual clean oracle loss is the second moment of the test response error. -/
noncomputable def cleanOracleLoss (μ : Measure (LatentTest p)) : ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal (s.2 ^ 2) ∂μ

/-- Mean squared prediction error on a fresh observation for a fixed coefficient b. -/
noncomputable def fixedCoefficientRisk (μ : Measure (LatentTest p))
    (θ b : Feature p) : ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal ((testResponse θ s - predict (testCovariate s) b) ^ 2) ∂μ

/-- Expected squared coefficient error weighted by the observed covariance. -/
noncomputable def learningRisk (ρ : Measure (ObservedTraining n p)) (D : Covariance p)
    (c : ℝ≥0) (θ : Feature p) (fit : ObservedTraining n p → Feature p) : ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal
    (quadraticLoss (observedCovariance D c) (fit s - predictiveCoefficient D c θ)) ∂ρ

/-- Independent training data and the entire fresh test observation have the product law. -/
noncomputable def freshPredictionRisk (ρ : Measure (ObservedTraining n p))
    (μ : Measure (LatentTest p)) (θ : Feature p)
    (fit : ObservedTraining n p → Feature p) : ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal
    ((testResponse θ s.2 - predict (testCovariate s.2) (fit s.1)) ^ 2) ∂(ρ.prod μ)

/-- The two conditional mean predictors for the clean and the observed test feature. -/
def ConditionalPredictorsStatement (p : ℕ) : Prop :=
  ∀ (μ : Measure (LatentTest p)) (D : Covariance p) (c : ℝ≥0) (θ : Feature p),
    IsProbabilityMeasure μ → D.PosSemidef → 0 < c → HasTestDesign μ D c →
    HasCenteredTestError μ →
    (μ[testResponse θ | MeasurableSpace.comap testCovariate inferInstance]
      =ᵐ[μ] fun s => predict (testCovariate s) (predictiveCoefficient D c θ)) ∧
    (μ[testResponse θ | MeasurableSpace.comap (fun s : LatentTest p => s.1.1) inferInstance]
      =ᵐ[μ] fun s => predict s.1.1 θ)

/-- The finite-dimensional risk calculation for a deterministic coefficient. -/
def FixedCoefficientRiskStatement (p : ℕ) : Prop :=
  ∀ (μ : Measure (LatentTest p)) (D : Covariance p) (c : ℝ≥0) (θ b : Feature p),
    IsProbabilityMeasure μ → D.PosSemidef → 0 < c → HasTestDesign μ D c →
    HasCenteredTestError μ →
    fixedCoefficientRisk μ θ b = cleanOracleLoss μ + ENNReal.ofReal (measurementLoss D c θ) +
      ENNReal.ofReal (quadraticLoss (observedCovariance D c) (b - predictiveCoefficient D c θ))

/-- Prediction risk as clean oracle loss plus measurement loss plus learning risk.
The result is stated for an arbitrary probability law of (X,y) and a measurable fit.
For the paper's training model, use observedTrainingLaw as ρ. -/
def PredictionRiskDecompositionStatement (n p : ℕ) : Prop :=
  ∀ (ρ : Measure (ObservedTraining n p)) (μ : Measure (LatentTest p))
    (D : Covariance p) (c : ℝ≥0) (θ : Feature p) (fit : ObservedTraining n p → Feature p),
    IsProbabilityMeasure ρ → IsProbabilityMeasure μ → D.PosSemidef → 0 < c →
    HasTestDesign μ D c → HasCenteredTestError μ → Measurable fit →
    freshPredictionRisk ρ μ θ fit =
      cleanOracleLoss μ + ENNReal.ofReal (measurementLoss D c θ) + learningRisk ρ D c θ fit

/-- The deterministic identity suffices for the fresh risk of any measurable fit.
Tonelli's theorem gives this implication without an integrability assumption on the fit. -/
theorem predictionRiskDecomposition_of_fixedCoefficientRisk (h : FixedCoefficientRiskStatement p) :
    PredictionRiskDecompositionStatement n p := by
  intro ρ μ D c θ fit hρ hμ hD hc hdesign herr hfit
  let _ := hρ
  let _ := hμ
  unfold freshPredictionRisk
  have hloss : Measurable (fun s : ObservedTraining n p × LatentTest p =>
      ENNReal.ofReal ((testResponse θ s.2 - predict (testCovariate s.2) (fit s.1)) ^ 2)) := by
    unfold testResponse testCovariate predict dotProduct
    fun_prop
  rw [lintegral_prod _ hloss.aemeasurable]
  change (∫⁻ s, fixedCoefficientRisk μ θ (fit s) ∂ρ) = _
  simp_rw [h μ D c θ _ hμ hD hc hdesign herr]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  rfl

/-- The value of the clean oracle under exact test variance and under a test variance ceiling.
The test response moments are properties of the fresh law, which is specified separately. -/
def CleanOracleVarianceStatement (p : ℕ) : Prop :=
  ∀ (μ : Measure (LatentTest p)) (σ₀sq : ℝ),
    IsProbabilityMeasure μ → 0 < σ₀sq → HasCenteredTestError μ →
    ((μ[(fun s => s.2 ^ 2) | latentTestSigma p] =ᵐ[μ] fun _ => σ₀sq) →
      cleanOracleLoss μ = ENNReal.ofReal σ₀sq) ∧
    ((∀ᵐ s ∂μ, (μ[(fun t => t.2 ^ 2) | latentTestSigma p]) s ≤ σ₀sq) →
      cleanOracleLoss μ ≤ ENNReal.ofReal σ₀sq)

end Papers.arxiv_2612_42617
