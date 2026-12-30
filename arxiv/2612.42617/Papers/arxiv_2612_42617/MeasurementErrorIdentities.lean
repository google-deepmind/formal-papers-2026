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

public import Papers.arxiv_2612_42617.ObservedRegression
public import Papers.arxiv_2612_42617.OracleRisk
public import Papers.arxiv_2612_42617.SpectralFilter

/-!
# Regression and test risk in the notation of Propositions 3.1 and A.1

The spectral reciprocal is zero at zero. This gives one coefficient and one
risk formula for every measurement variance, including singular noiseless designs.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- Spectral definition of the Moore–Penrose inverse of a covariance matrix. -/
noncomputable def covariancePinv (D : Covariance p) : Covariance p :=
  cfc (fun t : ℝ => t⁻¹) D

/-- All four Penrose equations, including for repeated and zero eigenvalues. -/
theorem covariancePinv_penrose {D : Covariance p} (hD : D.PosSemidef) :
    let A := covariancePinv D
    D * A * D = D ∧ A * D * A = A ∧ (D * A)ᵀ = D * A ∧ (A * D)ᵀ = A * D := by
  let f := fun t : ℝ => t⁻¹
  let g := fun t : ℝ => t * t⁻¹
  have hid := cfc_id' ℝ D hD.isHermitian.isSelfAdjoint
  have h₁ : D * covariancePinv D = cfc g D := by
    unfold g
    rw [cfc_mul (fun t : ℝ => t) f D (continuousOn_matrixSpectrum _ _)
      (continuousOn_matrixSpectrum _ _), hid]
    rfl
  have h₂ : covariancePinv D * D = cfc g D := by
    rw [show g = fun t : ℝ => f t * t from funext fun t => mul_comm _ _,
      cfc_mul f (fun t : ℝ => t) D (continuousOn_matrixSpectrum _ _)
        (continuousOn_matrixSpectrum _ _), hid]
    rfl
  have hsym := (show IsSelfAdjoint (cfc g D) from cfc_predicate g D).isHermitian.isSymm.eq
  dsimp only
  rw [h₁, h₂]
  refine ⟨?_, ?_, hsym, hsym⟩
  · have hg : (fun t => g t * t) = fun t : ℝ => t := by
      funext t
      by_cases ht : t = 0
      · simp [ht]
      · simp [g, ht]
    have he := cfc_mul g (fun t : ℝ => t) D (continuousOn_matrixSpectrum _ _)
      (continuousOn_matrixSpectrum _ _)
    rw [hg, hid] at he
    exact he.symm
  · have hg : (fun t => g t * f t) = f := by
      funext t
      by_cases ht : t = 0
      · simp [ht, f]
      · simp [g, ht]
    have he := cfc_mul g f D (continuousOn_matrixSpectrum _ _) (continuousOn_matrixSpectrum _ _)
    rw [hg] at he
    exact he.symm

theorem covariancePinv_eq_inv {D : Covariance p} (hD : D.PosDef) :
    covariancePinv D = D⁻¹ := by
  have h := (covariancePinv_penrose hD.posSemidef).1
  have hu := (Matrix.isUnit_iff_isUnit_det D).mp hD.isUnit
  have he := congrArg (fun M => D⁻¹ * M * D⁻¹) h
  simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul] at he
  simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one] using he

/-- The range projection in the noiseless model equals D†Dθ. -/
theorem noiselessCoefficient_eq_pinv {D : Covariance p} (hD : D.PosSemidef) (θ : Feature p) :
    noiselessCoefficient D θ = WithLp.toLp 2 ((covariancePinv D * D) *ᵥ θ.ofLp) := by
  let A := covariancePinv D
  obtain ⟨h₁, _, h₃, _⟩ := covariancePinv_penrose hD
  have hA : Aᵀ = A := (show IsSelfAdjoint A from
    cfc_predicate (fun t : ℝ => t⁻¹) D).isHermitian.isSymm.eq
  have hcomm : A * D = D * A := by
    change (D * A)ᵀ = D * A at h₃
    rwa [transpose_mul, hA, hD.isHermitian.isSymm.eq] at h₃
  obtain ⟨v, hv⟩ := (Matrix.toEuclideanLin D).range.starProjection_apply_mem θ
  have hx : D *ᵥ v.ofLp = (noiselessCoefficient D θ).ofLp := congrArg WithLp.ofLp hv
  have hθ := mulVec_sub_noiselessCoefficient hD θ
  rw [WithLp.ofLp_sub, mulVec_sub, sub_eq_zero] at hθ
  suffices (A * D) *ᵥ θ.ofLp = (noiselessCoefficient D θ).ofLp by
    apply WithLp.ofLp_injective
    exact this.symm
  rw [← mulVec_mulVec, hθ, ← hx, mulVec_mulVec, mulVec_mulVec, hcomm, h₁]

/-- Both quantities in the paper use the same Σ†, even when c = 0. -/
theorem measurementParameters_eq_pinv {D : Covariance p} (hD : D.PosSemidef)
    (c : ℝ≥0) (θ : Feature p) :
    let A := covariancePinv (observedCovariance D c)
    canonicalPredictiveCoefficient D c θ = WithLp.toLp 2 ((A * D) *ᵥ θ.ofLp) ∧
    measurementLoss D c θ = (c : ℝ) * quadraticLoss (D * A) θ := by
  rcases eq_zero_or_pos c with rfl | hc
  · simpa [canonicalPredictiveCoefficient, observedCovariance, isotropicCovariance] using
      noiselessCoefficient_eq_pinv hD θ
  · simp [canonicalPredictiveCoefficient, hc.ne', predictiveCoefficient, measurementLoss,
      covariancePinv_eq_inv (observedCovariance_posDef hD hc)]

/-- The two covariance expressions in Appendix A agree even at zero variance. -/
theorem latentRemainderCovariance_pinv {D : Covariance p} (hD : D.PosSemidef) (c : ℝ≥0) :
    let A := covariancePinv (observedCovariance D c)
    D - D * A * D = (c : ℝ) • (D * A) ∧
    (c : ℝ) • (D * A) = latentRemainderCovariance D c := by
  dsimp only
  rcases eq_zero_or_pos c with rfl | hc
  · simp [observedCovariance, isotropicCovariance, (covariancePinv_penrose hD).1,
      latentRemainderCovariance]
  · have hK := observedCovariance_posDef hD hc
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp hK.isUnit
    rw [covariancePinv_eq_inv hK]
    refine ⟨sub_eq_iff_eq_add.mpr ?_, rfl⟩
    calc
      D = D * (observedCovariance D c)⁻¹ * observedCovariance D c := by
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
      _ = _ := by
        simp only [observedCovariance, isotropicCovariance, Matrix.mul_add,
          Matrix.mul_smul, Matrix.mul_one]
        exact add_comm _ _

/-- Proposition 3.1 and the independence assertion of Proposition A.1.
Only the final implication assumes independent response noise. -/
theorem observedRegression_pinv {μ : Measure (LatentTraining n p)}
    {D : Covariance p} {c σ₀sq : ℝ≥0} (hD : D.PosSemidef) (hσ : 0 < σ₀sq)
    (hadm : AdmissibleTraining μ D c σ₀sq) (θ : Feature p) :
    let A := covariancePinv (observedCovariance D c)
    let β := WithLp.toLp 2 ((A * D) *ᵥ θ.ofLp)
    let Δ := (c : ℝ) * quadraticLoss (D * A) θ
    let ξ := fun s : LatentTraining n p => trainingResponse θ s -
      fittedResponse β (trainingCovariates s)
    (∀ s, trainingResponse θ s = fittedResponse β (trainingCovariates s) + ξ s) ∧
      CondCentered μ (observedTrainingSigma n p) ξ ∧
      (condSecondMoment μ (observedTrainingSigma n p) ξ
        =ᵐ[μ] fun _ => ((σ₀sq : ℝ) + Δ) • (1 : Covariance n)) ∧
      (IndepFun (Prod.snd : LatentTraining n p → Response n) Prod.fst μ →
        IndepFun ξ trainingCovariates μ) := by
  obtain ⟨hβ, hΔ⟩ := measurementParameters_eq_pinv hD c θ
  simpa only [hβ, hΔ] using observedRegression_allMeasurementVariances hD hσ hadm θ

/-- The measured conditional mean, including the singular noiseless case. -/
theorem conditionalMean_allMeasurementVariances {μ : Measure (LatentTest p)}
    [IsProbabilityMeasure μ] {D : Covariance p} {c : ℝ≥0} (hD : D.PosSemidef)
    (hdesign : HasTestDesign μ D c) (herr : HasCenteredTestError μ) (θ : Feature p) :
    μ[testResponse θ | MeasurableSpace.comap testCovariate inferInstance]
      =ᵐ[μ] fun s => predict (testCovariate s) (canonicalPredictiveCoefficient D c θ) := by
  rcases eq_zero_or_pos c with rfl | hc
  · simp only [canonicalPredictiveCoefficient, ↓reduceIte]
    let b := fun s : LatentTest p => predict (testCovariate s) (noiselessCoefficient D θ)
    let m := MeasurableSpace.comap (testCovariate : LatentTest p → Feature p) inferInstance
    let _ : MeasurableSpace (LatentTest p) := Prod.instMeasurableSpace
    have hm : latentTestSigma p ≤ (inferInstance : MeasurableSpace (LatentTest p)) :=
      measurable_fst.comap_le
    have hpair : Measurable[latentTestSigma p] (Prod.fst : LatentTest p → Feature p × Feature p) :=
      comap_measurable Prod.fst
    have hx : Measurable[latentTestSigma p] (testCovariate : LatentTest p → Feature p) :=
      (measurable_fst.comp hpair).add (measurable_snd.comp hpair)
    have hz : HasLaw (fun s : LatentTest p => s.1.1) (multivariateGaussian 0 D) μ :=
      measurePreserving_fst.hasLaw.fun_comp hdesign
    have hb : MemLp b 2 μ := (gaussianReal_zero_moments (gaussianPredictionScore hz hD θ)
      (quadraticLoss_nonneg hD _)).1.ae_eq (testPredict_noiselessCoefficient hD hdesign θ).symm
    have hbmeas : StronglyMeasurable[m] b := ((measurable_predict_fixed _).comp
      (comap_measurable testCovariate)).stronglyMeasurable
    have hy : testResponse θ =ᵐ[μ] b + Prod.snd :=
      (testPredict_noiselessCoefficient hD hdesign θ).symm.add (Filter.EventuallyEq.refl _ _)
    refine (condExp_congr_ae hy).trans ((condExp_add (hb.integrable (by norm_num))
      (herr.1.integrable (by norm_num)) m).trans ?_)
    rw [condExp_of_stronglyMeasurable (hx.comap_le.trans hm) hbmeas (hb.integrable (by norm_num))]
    simpa using (Filter.EventuallyEq.rfl (f := b)).add
      (condExp_zero_of_tower hx.comap_le hm herr.2)
  · simpa only [canonicalPredictiveCoefficient, hc.ne', ↓reduceIte] using
      (conditionalPredictors p μ D c θ inferInstance hD hc hdesign herr).1

/-- The excess risk used in the minimax and instance results has the same
quadratic expression at every measurement variance. -/
theorem modelLearningRisk_canonical (ρ : Measure (ObservedTraining n p))
    {D : Covariance p} (hD : D.PosSemidef) (c : ℝ≥0) (θ : Feature p)
    (fit : ObservedTraining n p → Feature p) :
    modelLearningRisk ρ D c θ fit =
      ∫⁻ s, ENNReal.ofReal (quadraticLoss (observedCovariance D c)
        (fit s - canonicalPredictiveCoefficient D c θ)) ∂ρ := by
  rcases eq_zero_or_pos c with rfl | hc
  · simp [modelLearningRisk_zero ρ hD, canonicalPredictiveCoefficient,
      observedCovariance, isotropicCovariance]
  · simp [modelLearningRisk_of_pos ρ D hc, learningRisk, canonicalPredictiveCoefficient, hc.ne']

/-- Excess risk equals the integral of the squared difference of predictions.
The identity holds for any training measure ρ since we integrate over the test law first. -/
theorem modelLearningRisk_eq_predictionDifference (ρ : Measure (ObservedTraining n p))
    {μ : Measure (LatentTest p)} [IsProbabilityMeasure μ]
    {D : Covariance p} {c : ℝ≥0} (hD : D.PosSemidef) (hdesign : HasTestDesign μ D c)
    (θ : Feature p) (fit : ObservedTraining n p → Feature p) (hfit : Measurable fit) :
    let β := canonicalPredictiveCoefficient D c θ
    modelLearningRisk ρ D c θ fit =
      ∫⁻ s, ENNReal.ofReal ((predict (testCovariate s.2) (fit s.1) -
        predict (testCovariate s.2) β)^2) ∂(ρ.prod μ) := by
  intro β
  have hK : (observedCovariance D c).PosSemidef ∧
      HasLaw testCovariate (multivariateGaussian 0 (observedCovariance D c)) μ := by
    rcases eq_zero_or_pos c with rfl | hc
    · have hz : HasLaw (fun s : LatentTest p => s.1.1) (multivariateGaussian 0 D) μ :=
        measurePreserving_fst.hasLaw.fun_comp hdesign
      simpa [observedCovariance, isotropicCovariance] using
        And.intro hD (hz.congr (testCovariate_eq_clean_noiseless hdesign))
    · exact ⟨(observedCovariance_posDef hD hc).posSemidef,
        (gaussianMeasurementReduction hD hc hdesign).2.2.1⟩
  have hsq (b : Feature p) :
      (∫⁻ s, ENNReal.ofReal ((predict (testCovariate s) b)^2) ∂μ) =
        ENNReal.ofReal (quadraticLoss (observedCovariance D c) b) := by
    obtain ⟨h₂, h₀, hv⟩ := gaussianReal_zero_moments (gaussianPredictionScore hK.2 hK.1 b)
      (quadraticLoss_nonneg hK.1 b)
    rw [← ofReal_integral_eq_lintegral_ofReal h₂.integrable_sq (ae_of_all μ fun _ => sq_nonneg _),
      ← variance_of_integral_eq_zero h₂.aemeasurable h₀, hv]
  have hmeas : Measurable (fun s : ObservedTraining n p × LatentTest p =>
      ENNReal.ofReal ((predict (testCovariate s.2) (fit s.1) -
        predict (testCovariate s.2) β)^2)) := by
    unfold testCovariate predict dotProduct
    fun_prop
  rw [modelLearningRisk_canonical ρ hD, lintegral_prod _ hmeas.aemeasurable]
  apply lintegral_congr
  intro s
  simpa only [predict_eq_inner, inner_sub_left] using (hsq (fit s - β)).symm

/-- Risk identity of Proposition A.1 with the test variance in the paper.
The training law may be arbitrary and the two laws need not use the same error
distribution. The product measure expresses independence of the entire test row. -/
theorem predictionRisk_pinv (ρ : Measure (ObservedTraining n p)) [IsProbabilityMeasure ρ]
    {μ : Measure (LatentTest p)} [IsProbabilityMeasure μ]
    {D : Covariance p} {c σ₀sq : ℝ≥0} (hD : D.PosSemidef) (hσ : 0 < σ₀sq)
    (hdesign : HasTestDesign μ D c) (herr : HasCenteredTestError μ)
    (hvar : μ[(fun s => s.2 ^ 2) | latentTestSigma p] =ᵐ[μ] fun _ => (σ₀sq : ℝ))
    (θ : Feature p) (fit : ObservedTraining n p → Feature p) (hfit : Measurable fit) :
    let K := observedCovariance D c
    let A := covariancePinv K
    let β := WithLp.toLp 2 ((A * D) *ᵥ θ.ofLp)
    let Δ := (c : ℝ) * quadraticLoss (D * A) θ
    (μ[testResponse θ | MeasurableSpace.comap testCovariate inferInstance]
      =ᵐ[μ] fun s => predict (testCovariate s) β) ∧
    oracleRisk μ (testResponse θ) testCovariate = ENNReal.ofReal ((σ₀sq : ℝ) + Δ) ∧
    freshPredictionRisk ρ μ θ fit = ENNReal.ofReal ((σ₀sq : ℝ) + Δ) +
      ∫⁻ s, ENNReal.ofReal (quadraticLoss K (fit s - β)) ∂ρ := by
  have hclean := (cleanOracleVariance p μ σ₀sq inferInstance hσ herr).1 hvar
  have hnn : 0 ≤ measurementLoss D c θ := by
    rcases eq_zero_or_pos c with rfl | hc
    · simp
    · exact (gaussianProjectedRemainder hD hc hdesign θ).1
  have hsum : freshPredictionRisk ρ μ θ fit = cleanOracleLoss μ +
      ENNReal.ofReal (measurementLoss D c θ) + modelLearningRisk ρ D c θ fit := by
    rcases eq_zero_or_pos c with rfl | hc
    · rw [noiselessPredictionRiskDecomposition ρ hD hdesign herr θ fit hfit,
        measurementLoss_zero, ENNReal.ofReal_zero, add_zero, modelLearningRisk_zero ρ hD]
    · rw [modelLearningRisk_of_pos ρ D hc]
      exact predictionRiskDecomposition n p ρ μ D c θ fit inferInstance inferInstance
        hD hc hdesign herr hfit
  obtain ⟨hβ, hΔ⟩ := measurementParameters_eq_pinv hD c θ
  dsimp only
  rw [← hβ, ← hΔ, ENNReal.ofReal_add (by positivity) hnn, ← hclean,
    measuredFeatureOracleRisk hD hdesign herr θ, hsum, modelLearningRisk_canonical ρ hD]
  exact ⟨conditionalMean_allMeasurementVariances hD hdesign herr θ, rfl, rfl⟩

end Papers.arxiv_2612_42617
