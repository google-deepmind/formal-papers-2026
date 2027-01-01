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

public import Papers.arxiv_2612_42617.InstanceOrbitLower
public import Papers.arxiv_2612_42617.InstanceLatentBound

/-! # Universal measurement lower bound for spectral filters (Proposition F.2) -/

@[expose] public section

open Matrix MeasureTheory
open scoped NNReal ENNReal MatrixOrder

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- The normal equations split the measurement loss into two squared errors.
This includes the minimum norm coefficient when the measurement error vanishes. -/
theorem measurementLoss_energy {D : Covariance p} (hD : D.PosSemidef) (c : ℝ≥0)
    (θ : Feature p) :
    let β := canonicalPredictiveCoefficient D c θ
    measurementLoss D c θ = (c : ℝ) * ‖β‖^2 + quadraticLoss D (θ - β) := by
  dsimp only
  rcases eq_zero_or_pos c with rfl | hc
  · rw [canonicalPredictiveCoefficient, ite_eq_left rfl, quadraticLoss,
      mulVec_sub_noiselessCoefficient hD]
    simp
  rw [canonicalPredictiveCoefficient, ite_eq_right hc.ne']
  let β := predictiveCoefficient D c θ
  let K := observedCovariance D c
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (observedCovariance_posDef hD hc).isUnit
  have hβ : K *ᵥ β.ofLp = D *ᵥ θ.ofLp := by
    change K *ᵥ (K⁻¹ * D) *ᵥ θ.ofLp = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv_cancel_left _ _ hu]
  have hres : D *ᵥ (θ - β).ofLp = (c : ℝ) • β.ofLp := by
    simp only [K, observedCovariance, isotropicCovariance, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec] at hβ
    rw [WithLp.ofLp_sub, Matrix.mulVec_sub, ← hβ, add_sub_cancel_left]
  have hΔ : measurementLoss D c θ = (c : ℝ) * (θ.ofLp ⬝ᵥ β.ofLp) := by
    have hcomm : K⁻¹ * D = D * K⁻¹ := by
      have hh := (Matrix.nonsing_inv_mul _ hu).trans (Matrix.mul_nonsing_inv _ hu).symm
      simpa [K, observedCovariance, isotropicCovariance, Matrix.mul_add, Matrix.add_mul] using hh
    change (c : ℝ) * (θ.ofLp ⬝ᵥ (D * K⁻¹) *ᵥ θ.ofLp) =
      (c : ℝ) * (θ.ofLp ⬝ᵥ (K⁻¹ * D) *ᵥ θ.ofLp)
    rw [hcomm]
  change _ = (c : ℝ) * ‖β‖^2 + quadraticLoss D (θ - β)
  have hnorm : β.ofLp ⬝ᵥ β.ofLp = ‖β‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, pow_two]
  rw [hΔ, quadraticLoss, hres, dotProduct_smul, WithLp.ofLp_sub, sub_dotProduct, hnorm]
  simp only [smul_eq_mul]
  ring

/-- No bound on the signal norm or on the measurement variance is needed. -/
theorem measurement_energy_le_loss {D : Covariance p} (hD : D.PosSemidef) (c : ℝ≥0)
    (θ : Feature p) :
    (c : ℝ) * ‖predictiveCoefficient D c θ‖^2 ≤ measurementLoss D c θ := by
  rcases eq_zero_or_pos c with rfl | hc
  · simp
  rw [measurementLoss_energy hD, canonicalPredictiveCoefficient, ite_eq_right hc.ne']
  exact le_add_of_nonneg_right (quadraticLoss_nonneg hD _)

/-- With positive measurement variance, any nonzero coefficient supplies the
positive residual variance needed in the Gaussian testing argument. -/
theorem residualVariance_pos_of_coefficient {D : Covariance p} (hD : D.PosSemidef)
    {c : ℝ≥0} (hc : 0 < c) (θ : Feature p) (σsq : ℝ≥0)
    (hb : predictiveCoefficient D c θ ≠ 0) :
    0 < gaussianResponseVariance D c θ σsq := by
  have hΔ := (mul_pos (NNReal.coe_pos.mpr hc) (sq_pos_of_pos (norm_pos_iff.mpr hb))).trans_le
    (measurement_energy_le_loss hD c θ)
  rw [← NNReal.coe_pos, gaussianResponseVariance_coe _ _ _ _ hΔ.le]
  exact add_pos_of_nonneg_of_pos σsq.val_nonneg hΔ

/-- The ratio in the joint KL bound is at most one for every signal.
If the denominator vanishes then both the coefficient energy and the ratio are zero. -/
theorem measurement_response_ratio_le_one {D : Covariance p} (hD : D.PosSemidef)
    (c : ℝ≥0) (θ : Feature p) (σsq : ℝ≥0) :
    (c : ℝ) * ‖predictiveCoefficient D c θ‖^2 / (gaussianResponseVariance D c θ σsq : ℝ) ≤ 1 := by
  have h := measurement_energy_le_loss hD c θ
  have hΔ := (mul_nonneg c.val_nonneg (sq_nonneg _)).trans h
  rw [gaussianResponseVariance_coe _ _ _ _ hΔ]
  have hnn : 0 ≤ (σsq : ℝ) + measurementLoss D c θ := add_nonneg σsq.val_nonneg hΔ
  rcases hnn.eq_or_lt with hz | hp
  · rw [← hz, div_zero]
    exact zero_le_one
  exact (div_le_one hp).mpr (h.trans (le_add_of_nonneg_left σsq.val_nonneg))

/-- The coefficient in the joint KL bound is at most three, independently of
the signal, measurement variance, spectrum and response variance. -/
theorem instanceTestingKL_factor_le_three {D : Covariance p} (hD : D.PosSemidef)
    (c : ℝ≥0) (θ : Feature p) (σsq : ℝ≥0) :
    3/2 * (1 + (c : ℝ) * ‖predictiveCoefficient D c θ‖^2 /
      (gaussianResponseVariance D c θ σsq : ℝ)) ≤ 3 := by
  linarith only [measurement_response_ratio_le_one hD c θ σsq]

/-- Count the weak directions, including ties at the measurement variance.
A tie contributes both to this count and to the latent count at c. -/
noncomputable def weakEigenvalueCount (d : Fin p → ℝ) (c : ℝ≥0) : ℕ :=
  (Finset.univ.filter fun i => d i ≤ (c : ℝ)).card

/-- Numerical constant obtained by taking ε = log(2)/192 in the packing bound. -/
theorem instanceMeasurementConstant_pos : 0 < Real.log 2 / 24576 := by positivity

/-- Proposition F.2 for the unrestricted spectral benchmark, with one universal
constant. The zero measurement case is included by the vanishing of the rate.
Response variance may be zero, and the signal need not satisfy a source condition. -/
theorem allSpectralInstanceRisk_measurement_universal {μ : Measure (LatentTraining n p)}
    (hn : 0 < n) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (θ : Feature p)
    (c σsq : ℝ≥0) (hcard : 4 ≤ weakEigenvalueCount d c)
    (V : Covariance p) (hV : V * Vᵀ = 1)
    (hμ : AdmissibleTraining μ (V * diagonal d * Vᵀ) c σsq) :
    ENNReal.ofReal (Real.log 2 / 24576 * min 1 ((weakEigenvalueCount d c : ℝ) / n) *
      instancePerturbationRate d θ c) ≤
      allSpectralInstanceRisk μ (V * diagonal d * Vᵀ) (rotateFeature V θ) c := by
  rcases eq_zero_or_pos c with rfl | hc
  · simp
  have hD := posSemidef_diagonal_iff.mpr hd
  have he : 0 < Real.log 2 / 192 := by positivity
  have he₁ : Real.log 2 / 192 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [show Real.log 2 / 24576 = Real.log 2 / 192 / 128 by ring]
  refine allSpectralInstanceRisk_measurement_lower_of_residual hn d hd θ hc
    (residualVariance_pos_of_coefficient hD hc θ σsq) hcard he he₁ ?_ V hV hμ
  exact (mul_le_mul_of_nonneg_left (instanceTestingKL_factor_le_three hD c θ σsq)
    he.le).trans_eq (by ring)

/-- The displayed quadratic form is unchanged in the original coordinates. -/
theorem instanceMeasurementRate_in_basis (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (θ : Feature p) {c : ℝ≥0} (hc : 0 < c) (V : Covariance p) (hV : V * Vᵀ = 1) :
    let D := V * diagonal d * Vᵀ
    instancePerturbationRate d θ c = (c : ℝ)^2 *
      quadraticLoss (observedCovariance D c)⁻¹ (predictiveCoefficient D c (rotateFeature V θ)) := by
  dsimp only
  rw [instancePerturbationRate_eq_quadraticLoss d hd θ hc, predictiveCoefficient_rotate _ _ c θ hV,
    observedCovariance_orthogonal V hV, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.inv_eq_left_inv hV, Matrix.inv_eq_right_inv hV, ← Matrix.mul_assoc,
    quadraticLoss_orthogonal V hV]

/-- The paper's statement for every deterministic Borel filter on [0,∞).
The risk is allowed to be infinite. -/
theorem spectral_measurement_lower {μ : Measure (LatentTraining n p)}
    (hn : 0 < n) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (θ : Feature p)
    {c : ℝ≥0} (hc : 0 < c) (σsq : ℝ≥0) (hcard : 4 ≤ weakEigenvalueCount d c)
    (V : Covariance p) (hV : V * Vᵀ = 1)
    (hμ : AdmissibleTraining μ (V * diagonal d * Vᵀ) c σsq)
    {f : ℝ≥0 → ℝ} (hf : Measurable f) :
    let D := V * diagonal d * Vᵀ
    let u := rotateFeature V θ
    ENNReal.ofReal (Real.log 2 / 24576 * min 1 ((weakEigenvalueCount d c : ℝ) / n) *
      ((c : ℝ)^2 * quadraticLoss (observedCovariance D c)⁻¹ (predictiveCoefficient D c u))) ≤
      modelLearningRisk (observedTrainingLaw μ u) D c u
        (spectralEstimator (fun x => f x.toNNReal)) := by
  dsimp only
  rw [← instanceMeasurementRate_in_basis d hd θ hc V hV]
  exact (allSpectralInstanceRisk_measurement_universal hn d hd θ c σsq hcard V hV hμ).trans
    (allSpectralInstanceRisk_le_filter _ _ _ _ (hf.comp (by fun_prop)))

/-- Combining F.1 and F.2 before the asymptotic comparison of the two rates.
The tail fraction is retained. There is no hypothesis on the aspect ratio,
the upper source inequality or the effective dimension. -/
theorem allSpectralInstanceRisk_joint_lower {μ : Measure (LatentTraining n p)}
    (hn : 0 < n) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (θ : Feature p)
    {ν L : ℝ} (hν : 0 ≤ ν) (hL : 0 < L)
    (hs : ∀ i, 0 < d i → L * d i ^ (ν - 1) / eigenvalueCountAt d (d i) ≤ (θ i) ^ 2)
    (c σsq : ℝ≥0) (hcard : c ≠ 0 → 4 ≤ weakEigenvalueCount d c)
    (V : Covariance p) (hV : V * Vᵀ = 1)
    (hμ : AdmissibleTraining μ (V * diagonal d * Vᵀ) c σsq) :
    ENNReal.ofReal (max (L / (1 + L) * instanceLatentRate n d c σsq ν)
      (Real.log 2 / 24576 * min 1 ((weakEigenvalueCount d c : ℝ) / n) *
        instancePerturbationRate d θ c)) ≤
      allSpectralInstanceRisk μ (V * diagonal d * Vᵀ) (rotateFeature V θ) c := by
  rw [ENNReal.ofReal_max]
  refine max_le (allSpectralInstanceRisk_latent_lower hn d hd V hV hν hL hs c σsq hμ) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  exact allSpectralInstanceRisk_measurement_universal hn d hd θ c σsq (hcard hc) V hV hμ

end Papers.arxiv_2612_42617
