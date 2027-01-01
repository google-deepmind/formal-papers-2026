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

public import Papers.arxiv_2612_42617.GaussianResponse
public import Papers.arxiv_2612_42617.PredictionRisk

import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Probability.Moments.Variance

/-!
# The zero measurement variance endpoint

For a singular clean covariance, the canonical regression coefficient is the
orthogonal projection onto its range. Gaussian observations see only this
component of the signal.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal ENNReal ProbabilityTheory MeasureTheory

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- The minimum-norm representative of the signal when the measurement variance is zero. -/
noncomputable def noiselessCoefficient (D : Covariance p) (θ : Feature p) : Feature p :=
  (Matrix.toEuclideanLin D).range.starProjection θ

theorem mulVec_sub_noiselessCoefficient {D : Covariance p} (hD : D.PosSemidef) (θ : Feature p) :
    D.mulVec (θ - noiselessCoefficient D θ).ofLp = 0 := by
  have h := (Matrix.toEuclideanLin D).range.sub_starProjection_mem_orthogonal θ
  rw [(Matrix.isSymmetric_toEuclideanLin_iff.mpr hD.isHermitian).orthogonal_range] at h
  have hz := LinearMap.mem_ker.mp h
  exact congrArg WithLp.ofLp hz

/-- The population prediction loss agrees for the signal and its canonical representative. -/
theorem quadraticLoss_sub_noiselessCoefficient {D : Covariance p} (hD : D.PosSemidef)
    (b θ : Feature p) :
    quadraticLoss D (b - noiselessCoefficient D θ) = quadraticLoss D (b - θ) := by
  have hz := mulVec_sub_noiselessCoefficient hD θ
  rw [show b - noiselessCoefficient D θ = (b - θ) + (θ - noiselessCoefficient D θ) by abel]
  simp only [quadraticLoss, WithLp.ofLp_add, Matrix.mulVec_add, hz, add_zero, add_dotProduct]
  rw [hD.isHermitian.isSymm.dotProduct_mulVec_comm (x := (θ - noiselessCoefficient D θ).ofLp),
    hz, dotProduct_zero, add_zero]

@[simp] theorem measurementLoss_zero (D : Covariance p) (θ : Feature p) :
    measurementLoss D 0 θ = 0 := by simp [measurementLoss]

/-- Every centered Gaussian row has the same linear score for either representative. -/
theorem gaussianPredict_noiselessCoefficient {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {z : Ω → Feature p} {D : Covariance p} (hz : HasLaw z (multivariateGaussian 0 D) μ)
    (hD : D.PosSemidef) (θ : Feature p) :
    (fun s => predict (z s) (noiselessCoefficient D θ)) =ᵐ[μ] fun s => predict (z s) θ := by
  have hs := gaussianPredictionScore hz hD (θ - noiselessCoefficient D θ)
  simp only [quadraticLoss, mulVec_sub_noiselessCoefficient hD θ, dotProduct_zero,
    Real.toNNReal_zero, gaussianReal_zero_var] at hs
  filter_upwards [hs.ae_eq_of_dirac] with s h
  simp only [predict_eq_inner, inner_sub_left] at h ⊢
  exact (sub_eq_zero.mp h).symm

private theorem noiseRow_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Ω → Feature p} (hu : HasLaw u (multivariateGaussian 0 (isotropicCovariance p 0)) μ) :
    u =ᵐ[μ] fun _ => 0 := by
  apply HasLaw.ae_eq_of_dirac
  simpa [isotropicCovariance, multivariateGaussian] using hu

private theorem cleanTrainingLaw {μ : Measure (LatentTraining n p)} {D : Covariance p}
    (hdesign : HasTrainingDesign μ D 0) :
    HasLaw (fun s : LatentTraining n p => s.1.1) (gaussianRows n D) μ :=
  measurePreserving_fst.hasLaw.fun_comp hdesign

/-- When the measurement variance is zero, the full observed design equals the clean design. -/
theorem trainingCovariates_eq_clean_noiseless {μ : Measure (LatentTraining n p)} {D : Covariance p}
    (hdesign : HasTrainingDesign μ D 0) :
    trainingCovariates =ᵐ[μ] fun s => s.1.1 := by
  have hu : HasLaw (fun s : LatentTraining n p => s.1.2)
      (gaussianRows n (isotropicCovariance p 0)) μ := measurePreserving_snd.hasLaw.fun_comp hdesign
  have hi (i : Fin n) : (fun s : LatentTraining n p => s.1.2 i) =ᵐ[μ] fun _ => 0 :=
    noiseRow_eq_zero ((measurePreserving_eval _ i).hasLaw.fun_comp hu)
  filter_upwards [ae_all_iff.mpr hi] with s hs
  exact add_eq_left.mpr (funext hs)

/-- Almost surely all training rows give the same fitted values as the latent signal. -/
theorem fittedResponse_noiselessCoefficient {μ : Measure (LatentTraining n p)} {D : Covariance p}
    (hD : D.PosSemidef) (hdesign : HasTrainingDesign μ D 0) (θ : Feature p) :
    (fun s => fittedResponse (noiselessCoefficient D θ) (trainingCovariates s)) =ᵐ[μ]
      fun s => fittedResponse θ s.1.1 := by
  have hi (i : Fin n) := gaussianPredict_noiselessCoefficient
    ((measurePreserving_eval _ i).hasLaw.fun_comp (cleanTrainingLaw hdesign)) hD θ
  filter_upwards [trainingCovariates_eq_clean_noiseless hdesign, ae_all_iff.mpr hi] with s hx hs
  rw [hx]
  exact funext hs

/-- The noiseless latent law induces the Gaussian regression experiment on observed data,
including when the design is singular and when the response variance vanishes. -/
theorem noiselessGaussianTraining_jointLaw {μ : Measure (LatentTraining n p)}
    [IsProbabilityMeasure μ] {D : Covariance p} {σ₀sq : ℝ≥0}
    (hD : D.PosSemidef) (hdesign : HasTrainingDesign μ D 0)
    (hnoise : HasLaw (Prod.snd : LatentTraining n p → Response n) (gaussianResponseLaw 0 σ₀sq) μ)
    (hIndependent : IndepFun (Prod.snd : LatentTraining n p → Response n) Prod.fst μ)
    (θ : Feature p) : observedTrainingLaw μ θ =
      gaussianRows n D ⊗ₘ gaussianResponseKernel (noiselessCoefficient D θ) σ₀sq := by
  let β := noiselessCoefficient D θ
  have hx := (cleanTrainingLaw hdesign).congr (trainingCovariates_eq_clean_noiseless hdesign)
  have hi : IndepFun (Prod.snd : LatentTraining n p → Response n) trainingCovariates μ :=
    hIndependent.comp measurable_id (measurable_fst.add measurable_snd)
  have hshift : HasLaw (fun w : Design n p × Response n => (w.1, fittedResponse β w.1 + w.2))
      (gaussianRows n D ⊗ₘ gaussianResponseKernel β σ₀sq)
      ((gaussianRows n D).prod (gaussianResponseLaw 0 σ₀sq)) :=
    ⟨by fun_prop, map_add_fittedResponse_eq_compProd _ β σ₀sq⟩
  apply HasLaw.map_eq (X := observation θ)
  apply (hshift.fun_comp (hi.symm.hasLaw_prod hx hnoise)).congr
  filter_upwards [fittedResponse_noiselessCoefficient hD hdesign θ] with s hs
  exact congrArg (fun v => (trainingCovariates s, v + s.2)) hs.symm

/-- A noiseless test covariate equals the clean feature almost surely. -/
theorem testCovariate_eq_clean_noiseless {μ : Measure (LatentTest p)} {D : Covariance p}
    (hdesign : HasTestDesign μ D 0) : testCovariate =ᵐ[μ] fun s => s.1.1 := by
  have hu : HasLaw (fun s : LatentTest p => s.1.2)
      (multivariateGaussian 0 (isotropicCovariance p 0)) μ :=
    measurePreserving_snd.hasLaw.fun_comp hdesign
  filter_upwards [noiseRow_eq_zero hu] with s hs
  exact add_eq_left.mpr hs

/-- The noiseless canonical test predictor agrees with the clean signal. -/
theorem testPredict_noiselessCoefficient {μ : Measure (LatentTest p)} {D : Covariance p}
    (hD : D.PosSemidef) (hdesign : HasTestDesign μ D 0) (θ : Feature p) :
    (fun s => predict (testCovariate s) (noiselessCoefficient D θ)) =ᵐ[μ]
      fun s => predict s.1.1 θ := by
  have hz : HasLaw (fun s : LatentTest p => s.1.1) (multivariateGaussian 0 D) μ :=
    measurePreserving_fst.hasLaw.fun_comp hdesign
  filter_upwards [testCovariate_eq_clean_noiseless hdesign,
    gaussianPredict_noiselessCoefficient hz hD θ] with s hx hs
  simpa only [hx] using hs

/-- The fixed-coefficient endpoint risk is the clean oracle loss plus the prediction loss
about the range projection. Only conditional centering and square integrability are required. -/
theorem noiselessFixedCoefficientRisk {μ : Measure (LatentTest p)} [IsProbabilityMeasure μ]
    {D : Covariance p} (hD : D.PosSemidef) (hdesign : HasTestDesign μ D 0)
    (herr : HasCenteredTestError μ) (θ b : Feature p) :
    fixedCoefficientRisk μ θ b = cleanOracleLoss μ +
      ENNReal.ofReal (quadraticLoss D (b - noiselessCoefficient D θ)) := by
  let g := fun s : LatentTest p => predict s.1.1 (b - θ)
  let ε : LatentTest p → ℝ := Prod.snd
  have hz : HasLaw (fun s : LatentTest p => s.1.1) (multivariateGaussian 0 D) μ :=
    measurePreserving_fst.hasLaw.fun_comp hdesign
  have hg : HasLaw g (gaussianReal 0 (quadraticLoss D (b - θ)).toNNReal) μ :=
    gaussianPredictionScore hz hD _
  obtain ⟨hg₂, hg₀, hvar⟩ := gaussianReal_zero_moments hg (quadraticLoss_nonneg hD _)
  have hε₂ : MemLp ε 2 μ := herr.1
  have hm : latentTestSigma p ≤ (inferInstance : MeasurableSpace (LatentTest p)) :=
    measurable_fst.comap_le
  have hpair : Measurable[latentTestSigma p] (Prod.fst : LatentTest p → Feature p × Feature p) :=
    comap_measurable Prod.fst
  have hg_meas : StronglyMeasurable[latentTestSigma p] g :=
    ((measurable_predict_fixed _).comp (measurable_fst.comp hpair)).stronglyMeasurable
  have hcross := integral_mul_condCentered hm hg_meas hg₂ hε₂ herr.2
  have hεg : (fun s => testResponse θ s - predict (testCovariate s) b) =ᵐ[μ] ε - g := by
    filter_upwards [testCovariate_eq_clean_noiseless hdesign] with s hs
    simp only [hs, testResponse, g, ε, Pi.sub_apply, predict_eq_inner, inner_sub_left]
    ring
  have hsecond : (∫ s, ((ε - g) s) ^ 2 ∂μ) =
      (∫ s, (ε s) ^ 2 ∂μ) + quadraticLoss D (b - θ) := by
    have he (s) : ((ε - g) s) ^ 2 = (ε s) ^ 2 + (g s) ^ 2 - 2 * (g s * ε s) := by
      simp only [Pi.sub_apply]
      ring
    simp_rw [he]
    rw [integral_sub (f := fun s => ε s ^ 2 + g s ^ 2) (g := fun s => 2 * (g s * ε s))
        (hε₂.integrable_sq.add hg₂.integrable_sq) ((hg₂.integrable_mul hε₂).const_mul 2),
      integral_add hε₂.integrable_sq hg₂.integrable_sq, integral_const_mul, hcross,
      mul_zero, sub_zero, ← variance_of_integral_eq_zero hg₂.aemeasurable hg₀, hvar]
  unfold fixedCoefficientRisk cleanOracleLoss
  calc
    _ = ∫⁻ s, ENNReal.ofReal (((ε - g) s) ^ 2) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hεg] with s hs
      exact congrArg (fun v : ℝ => ENNReal.ofReal (v ^ 2)) hs
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hε₂.sub hg₂).integrable_sq
          (ae_of_all μ fun _ => sq_nonneg _),
        ← ofReal_integral_eq_lintegral_ofReal hε₂.integrable_sq (ae_of_all μ fun _ => sq_nonneg _),
        hsecond, ENNReal.ofReal_add (integral_nonneg fun _ => sq_nonneg _)
          (quadraticLoss_nonneg hD _), quadraticLoss_sub_noiselessCoefficient hD]

/-- For a fresh independent test observation, integrating the fixed-coefficient identity
also covers measurable fits with infinite learning risk. -/
theorem noiselessPredictionRiskDecomposition (ρ : Measure (ObservedTraining n p))
    [IsProbabilityMeasure ρ] {μ : Measure (LatentTest p)} [IsProbabilityMeasure μ]
    {D : Covariance p} (hD : D.PosSemidef) (hdesign : HasTestDesign μ D 0)
    (herr : HasCenteredTestError μ) (θ : Feature p) (fit : ObservedTraining n p → Feature p)
    (hfit : Measurable fit) :
    freshPredictionRisk ρ μ θ fit = cleanOracleLoss μ +
      ∫⁻ s, ENNReal.ofReal (quadraticLoss D (fit s - noiselessCoefficient D θ)) ∂ρ := by
  unfold freshPredictionRisk
  have hloss : Measurable (fun s : ObservedTraining n p × LatentTest p =>
      ENNReal.ofReal ((testResponse θ s.2 - predict (testCovariate s.2) (fit s.1)) ^ 2)) := by
    unfold testResponse testCovariate predict dotProduct
    fun_prop
  rw [lintegral_prod _ hloss.aemeasurable]
  change (∫⁻ s, fixedCoefficientRisk μ θ (fit s) ∂ρ) = _
  simp_rw [noiselessFixedCoefficientRisk hD hdesign herr]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]

end Papers.arxiv_2612_42617
