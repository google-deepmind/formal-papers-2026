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

public import Papers.arxiv_2612_42617.GaussianReduction

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance

/-!
# Fixed-coefficient and fresh-test prediction risk

The response error is square integrable and conditionally centered given the
two latent features. It can depend on those features.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2612_42617

variable {p : ℕ}

theorem integral_mul_condCentered {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {g ε : Ω → ℝ} (hg : StronglyMeasurable[m] g) (hg₂ : MemLp g 2 μ) (hε₂ : MemLp ε 2 μ)
    (hε : μ[ε | m] =ᵐ[μ] 0) : ∫ s, g s * ε s ∂μ = 0 := by
  calc
    (∫ s, g s * ε s ∂μ) = ∫ s, (μ[(fun t => g t * ε t) | m]) s ∂μ :=
      (integral_condExp hm).symm
    _ = ∫ s, g s * (μ[ε | m]) s ∂μ :=
      integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hg
        (hg₂.integrable_mul hε₂) (hε₂.integrable (by norm_num)))
    _ = 0 := by
      have hzero : (fun s => g s * (μ[ε | m]) s) =ᵐ[μ] 0 := by
        filter_upwards [hε] with s hs
        simp [show (μ[ε | m]) s = 0 from hs]
      rw [integral_congr_ae hzero]
      simp

/-- The fixed-coefficient calculation. Only conditional centering and a finite
second moment are needed for the response error. -/
theorem fixedCoefficientRiskDecomposition (p : ℕ) : FixedCoefficientRiskStatement p := by
  intro μ D c θ b hμ hD hc hdesign herr
  let _ := hμ
  obtain ⟨hR, hA, hx, hAx⟩ := gaussianMeasurementReduction hD hc hdesign
  let β := predictiveCoefficient D c θ
  let v := fun s : LatentTest p => predict (latentRemainder D c s) θ
  let l := fun s : LatentTest p => predict (testCovariate s) (b - β)
  let g := v - l
  let ε : LatentTest p → ℝ := Prod.snd
  have hsig := (observedCovariance_posDef hD hc).posSemidef
  have hΔ : 0 ≤ measurementLoss D c θ :=
    quadraticLoss_latentRemainderCovariance D c θ ▸ quadraticLoss_nonneg hR θ
  have hQ : 0 ≤ quadraticLoss (observedCovariance D c) (b - β) :=
    quadraticLoss_nonneg hsig _
  have hv : HasLaw v (gaussianReal 0 (measurementLoss D c θ).toNNReal) μ := by
    rw [← quadraticLoss_latentRemainderCovariance]
    exact gaussianPredictionScore hA hR θ
  have hl : HasLaw l (gaussianReal 0 (quadraticLoss (observedCovariance D c) (b - β)).toNNReal) μ :=
    gaussianPredictionScore hx hsig (b - β)
  obtain ⟨hv₂, hv₀, hvVar⟩ := gaussianReal_zero_moments hv hΔ
  obtain ⟨hl₂, hl₀, hlVar⟩ := gaussianReal_zero_moments hl hQ
  have hv_l : IndepFun v l μ :=
    hAx.comp (measurable_predict_fixed θ) (measurable_predict_fixed (b - β))
  have hg₂ : MemLp g 2 μ := hv₂.sub hl₂
  have hg₀ : (∫ s, g s ∂μ) = 0 := by
    change (∫ s, v s - l s ∂μ) = 0
    rw [integral_sub (hv₂.integrable (by norm_num)) (hl₂.integrable (by norm_num)),
      hv₀, hl₀, sub_zero]
  have hgVar : Var[g; μ] =
      measurementLoss D c θ + quadraticLoss (observedCovariance D c) (b - β) := by
    change Var[v - l; μ] = _
    rw [variance_sub hv₂ hl₂, hv_l.covariance_eq_zero hv₂ hl₂, hvVar, hlVar,
      mul_zero, sub_zero]
  have hm : latentTestSigma p ≤ (inferInstance : MeasurableSpace (LatentTest p)) :=
    measurable_fst.comap_le
  have hpair : Measurable[latentTestSigma p] (Prod.fst : LatentTest p → Feature p × Feature p) :=
    comap_measurable Prod.fst
  have hx_meas : Measurable[latentTestSigma p] (testCovariate : LatentTest p → Feature p) :=
    (measurable_fst.comp hpair).add (measurable_snd.comp hpair)
  have hT_meas : Measurable (predictiveCoefficient D c) := by
    unfold predictiveCoefficient Matrix.mulVec dotProduct
    fun_prop
  have hA_meas : Measurable[latentTestSigma p] (latentRemainder D c) :=
    (measurable_fst.comp hpair).sub (hT_meas.comp hx_meas)
  have hg_meas : StronglyMeasurable[latentTestSigma p] g :=
    (((measurable_predict_fixed θ).comp hA_meas).sub
      ((measurable_predict_fixed (b - β)).comp hx_meas)).stronglyMeasurable
  have hε₂ : MemLp ε 2 μ := herr.1
  have hε₀ : (∫ s, ε s ∂μ) = 0 := by
    rw [← integral_condExp hm, integral_congr_ae herr.2]
    simp
  have hcross : cov[g, ε; μ] = 0 := by
    unfold covariance
    simp only [hg₀, hε₀, sub_zero]
    exact integral_mul_condCentered hm hg_meas hg₂ hε₂ herr.2
  have htotal₂ : MemLp (fun s => g s + ε s) 2 μ := hg₂.add hε₂
  have hmean : (∫ s, g s + ε s ∂μ) = 0 := by
    rw [integral_add (hg₂.integrable (by norm_num)) (hε₂.integrable (by norm_num)),
      hg₀, hε₀, add_zero]
  have hsecond : (∫ s, (g s + ε s) ^ 2 ∂μ) =
      (∫ s, ε s ^ 2 ∂μ) + measurementLoss D c θ +
        quadraticLoss (observedCovariance D c) (b - β) := by
    rw [← variance_of_integral_eq_zero htotal₂.aemeasurable hmean,
      variance_fun_add hg₂ hε₂, hcross, mul_zero, add_zero, hgVar,
      variance_of_integral_eq_zero hε₂.aemeasurable hε₀]
    ring
  have herror (s : LatentTest p) : testResponse θ s - predict (testCovariate s) b = g s + ε s := by
    simp only [testResponse, g, v, l, ε, Pi.sub_apply, predict_latentRemainder hD hc,
      predict_eq_inner, inner_sub_left, β]
    ring
  unfold fixedCoefficientRisk cleanOracleLoss
  simp_rw [herror]
  change (∫⁻ s, ENNReal.ofReal ((g s + ε s) ^ 2) ∂μ) =
    (∫⁻ s, ENNReal.ofReal (ε s ^ 2) ∂μ) + ENNReal.ofReal (measurementLoss D c θ) +
      ENNReal.ofReal (quadraticLoss (observedCovariance D c) (b - β))
  rw [← ofReal_integral_eq_lintegral_ofReal htotal₂.integrable_sq
      (ae_of_all μ fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hε₂.integrable_sq
      (ae_of_all μ fun _ => sq_nonneg _), hsecond,
    ENNReal.ofReal_add (add_nonneg (integral_nonneg fun _ => sq_nonneg _) hΔ) hQ,
    ENNReal.ofReal_add (integral_nonneg fun _ => sq_nonneg _) hΔ]

/-- Prediction risk of a measurable estimator on a fresh independent observation.
The identity is valid even when the learning risk is infinite. -/
theorem predictionRiskDecomposition (n p : ℕ) : PredictionRiskDecompositionStatement n p :=
  predictionRiskDecomposition_of_fixedCoefficientRisk (fixedCoefficientRiskDecomposition p)

end Papers.arxiv_2612_42617
