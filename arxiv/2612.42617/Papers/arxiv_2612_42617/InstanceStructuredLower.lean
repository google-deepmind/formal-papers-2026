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

public import Papers.arxiv_2612_42617.InstanceGainBias
public import Papers.arxiv_2612_42617.InstanceGainVariance
public import Papers.arxiv_2612_42617.InstanceSource
public import Papers.arxiv_2612_42617.InstanceComparator

/-! # Structured lower bound for prediction at a fixed instance -/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal NNReal MatrixOrder

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- The diagonal of the expected spectral response in the population eigenbasis. -/
noncomputable def gaussianMeanGain (n : ℕ) (s : Fin p → ℝ) (f : ℝ → ℝ) (i : Fin p) : ℝ :=
  ∫ X, cfc (fun t => t*f t) (sampleCovariance X) i i ∂gaussianRows n (diagonal s)

/-- Multiplying the squared observed coefficient by its feature variance gives the
instance energy, including null coordinates and the noiseless representative. -/
theorem observed_sq_mul_eigenvalue_eq_instanceEnergy (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (θ : Feature p) (c : ℝ≥0) (i : Fin p) :
    ((c : ℝ)+d i) * (sourceObserved d c 1 θ i)^2 = instanceCoordinateEnergy d θ c i := by
  rcases eq_zero_or_pos c with rfl | hc
  · by_cases hi : d i = 0
    · simp [sourceObserved, instanceCoordinateEnergy, hi]
    · simp [sourceObserved, instanceCoordinateEnergy]
      field_simp
  · have hc' : (c : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hc).ne'
    have hden : 0 < d i + (c : ℝ) := add_pos_of_nonneg_of_pos (hd i) hc
    simp only [sourceObserved, ite_eq_right hc', WithLp.ofLp_toLp, diagonalSource_one,
      instanceCoordinateEnergy]
    rw [add_comm (c : ℝ)]
    field_simp

/-- Nonnegativity of the extra variance from observing a noisy feature. -/
private theorem measurementLoss_nonneg_of_psd {D : Covariance p} (hD : D.PosSemidef)
    (c : ℝ≥0) (θ : Feature p) : 0 ≤ measurementLoss D c θ := by
  rcases eq_zero_or_pos c with rfl | hc
  · simp
  · exact (gaussianRemainder_training 1 p (gaussianLatentLaw 1 D c 0) D c θ inferInstance
      hD hc (gaussianLatentLaw_design 1 D c 0)).2.1

/-- Actual learning risk at an arbitrary fixed signal and orthogonal orientation
reduces to a diagonal Gaussian design. The noise distribution only enters through
its conditional moments. -/
theorem fixedSignal_spectralRisk {μ : Measure (LatentTraining n p)}
    (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (U : Covariance p) (hU : U * Uᵀ = 1)
    (θ : Feature p) (c σsq : ℝ≥0) (hadm : AdmissibleTraining μ (U * diagonal d * Uᵀ) c σsq)
    {f : ℝ → ℝ} (hf : Measurable f) :
    let K := diagonal fun i => (c : ℝ) + d i
    modelLearningRisk (observedTrainingLaw μ (rotateFeature U θ)) (U * diagonal d * Uᵀ) c
      (rotateFeature U θ) (spectralEstimator f) =
      ∫⁻ X, ENNReal.ofReal (spectralRiskAtDesign f K (sourceObserved d c 1 θ)
        (σsq + measurementLoss (diagonal d) c θ) X) ∂gaussianRows n K := by
  have hrisk := orientedSource_spectralLearningRisk d hd U hU 1 θ c σsq hadm hf
  simp only [diagonalSource_one, observedCovariance_diagonal] at hrisk
  rcases eq_zero_or_pos c with rfl | hc
  · simpa using hrisk
  · simpa only [ite_eq_right hc.ne'] using hrisk

/-- Finite-sample lower bound on actual risk at any fixed signal. The response
variance in the gain penalty includes the additional variance from measurement.
The unrestricted extended-risk inequality also covers filters with infinite risk. -/
theorem fixedInstance_meanGain_risk_lower {μ : Measure (LatentTraining n p)}
    (hn : 0 < n) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (U : Covariance p) (hU : U * Uᵀ = 1)
    (θ : Feature p) (c σsq : ℝ≥0) (hadm : AdmissibleTraining μ (U * diagonal d * Uᵀ) c σsq)
    {f : ℝ → ℝ} (hf : Measurable f) :
    let g := gaussianMeanGain n (fun i => (c : ℝ) + d i) f
    let v := (σsq : ℝ) + measurementLoss (diagonal d) c θ
    ENNReal.ofReal (∑ i, (instanceCoordinateEnergy d θ c i * (1-g i)^2 + v/n * (g i)^2)) ≤
      modelLearningRisk (observedTrainingLaw μ (rotateFeature U θ)) (U * diagonal d * Uᵀ) c
        (rotateFeature U θ) (spectralEstimator f) := by
  let s := fun i => (c : ℝ) + d i
  let β := sourceObserved d c 1 θ
  let g := gaussianMeanGain n s f
  let v := (σsq : ℝ) + measurementLoss (diagonal d) c θ
  have hs (i) : 0 ≤ s i := add_nonneg c.val_nonneg (hd i)
  have hv : 0 ≤ v := add_nonneg σsq.val_nonneg (measurementLoss_nonneg_of_psd
    (posSemidef_diagonal_iff.mpr hd) c θ)
  change ENNReal.ofReal (∑ i, (instanceCoordinateEnergy d θ c i*(1-g i)^2 + v/n*(g i)^2)) ≤ _
  rw [fixedSignal_spectralRisk d hd U hU θ c σsq hadm hf]
  change _ ≤ ∫⁻ X, ENNReal.ofReal (spectralRiskAtDesign f (diagonal s)
    β v X) ∂gaussianRows n (diagonal s)
  rw [lintegral_spectralRiskAtDesign hf (posSemidef_diagonal_iff.mpr hs) β hv,
    Finset.sum_add_distrib]
  simp_rw [← observed_sq_mul_eigenvalue_eq_instanceEnergy d hd θ c]
  rw [ENNReal.ofReal_add (Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (hs i) (sq_nonneg _)) (sq_nonneg _))
    (Finset.sum_nonneg fun i _ => mul_nonneg (div_nonneg hv (Nat.cast_nonneg n)) (sq_nonneg (g i)))]
  exact add_le_add (gaussian_meanGain_bias_lower n s hs β hf)
    (gaussian_meanGain_variance_lower hn hs hf hv)

/-- At finite learning risk and positive response variance the diagonal gains really
are integrable expectations, including when the population covariance is singular. -/
theorem fixedInstance_integrable_gain_of_finite_risk {μ : Measure (LatentTraining n p)}
    (hn : 0 < n) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (U : Covariance p) (hU : U * Uᵀ = 1)
    (θ : Feature p) (c σsq : ℝ≥0) (hσ : 0 < σsq)
    (hadm : AdmissibleTraining μ (U * diagonal d * Uᵀ) c σsq) {f : ℝ → ℝ} (hf : Measurable f)
    (hfinite : modelLearningRisk (observedTrainingLaw μ (rotateFeature U θ))
      (U * diagonal d * Uᵀ) c (rotateFeature U θ) (spectralEstimator f) ≠ ⊤) (i : Fin p) :
    Integrable (fun X : Design n p => cfc (fun t => t*f t) (sampleCovariance X) i i)
      (gaussianRows n (diagonal fun j => (c : ℝ) + d j)) := by
  let s := fun j => (c : ℝ) + d j
  let v := (σsq : ℝ) + measurementLoss (diagonal d) c θ
  have hv : 0 < v := add_pos_of_pos_of_nonneg hσ (measurementLoss_nonneg_of_psd
    (posSemidef_diagonal_iff.mpr hd) c θ)
  have hs (j) : 0 ≤ s j := add_nonneg c.val_nonneg (hd j)
  rw [fixedSignal_spectralRisk d hd U hU θ c σsq hadm hf,
    lintegral_spectralRiskAtDesign hf (posSemidef_diagonal_iff.mpr hs) _ hv.le] at hfinite
  exact integrable_coordinate_filterGain_of_variance_ne_top hn hs hf hv
    (ne_top_of_le_ne_top hfinite le_add_self) i

/-- Minimizing the coordinate bias–variance quadratic gives the harmonic
expression in the paper. If both its arguments are zero the contribution is zero. -/
private theorem coordinate_harmonic_le_gainLoss {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (g : ℝ) :
    a*b/(a+b) ≤ a*(1-g)^2 + b*g^2 := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hzero | hpos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0]
  · apply (div_le_iff₀ hpos).mpr
    nlinarith only [sq_nonneg ((a+b)*g - a)]

/-- The optimized coordinate lower bound in the paper, before imposing any condition on
the signal. It holds uniformly over deterministic measurable spectral filters. -/
theorem fixedInstance_coordinate_risk_lower {μ : Measure (LatentTraining n p)}
    (hn : 0 < n) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (U : Covariance p) (hU : U * Uᵀ = 1)
    (θ : Feature p) (c σsq : ℝ≥0) (hadm : AdmissibleTraining μ (U * diagonal d * Uᵀ) c σsq)
    {f : ℝ → ℝ} (hf : Measurable f) :
    let v := ((σsq : ℝ) + measurementLoss (diagonal d) c θ)/n
    let α := instanceCoordinateEnergy d θ c
    ENNReal.ofReal (∑ i, α i*v/(α i+v)) ≤
      modelLearningRisk (observedTrainingLaw μ (rotateFeature U θ)) (U*diagonal d*Uᵀ) c
        (rotateFeature U θ) (spectralEstimator f) := by
  let v := ((σsq : ℝ) + measurementLoss (diagonal d) c θ)/n
  have hv : 0 ≤ v := div_nonneg (add_nonneg σsq.val_nonneg
    (measurementLoss_nonneg_of_psd (posSemidef_diagonal_iff.mpr hd) c θ)) (Nat.cast_nonneg n)
  have hα (i) : 0 ≤ instanceCoordinateEnergy d θ c i := by
    unfold instanceCoordinateEnergy
    positivity [hd i]
  exact (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum
    (fun i _ => coordinate_harmonic_le_gainLoss (hα i) hv
      (gaussianMeanGain n (fun j => (c : ℝ)+d j) f i)))).trans
    (fixedInstance_meanGain_risk_lower hn d hd U hU θ c σsq hadm hf)

/-- The paper's structured lower-bound proposition for every Borel spectral filter, in
any orientation and at every positive sample size. Local filter regularity,
positive measurement variance and spectral decay assumptions are unnecessary. -/
theorem fixedInstance_structured_risk_lower {μ : Measure (LatentTraining n p)}
    (hn : 0 < n) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (U : Covariance p) (hU : U * Uᵀ = 1)
    {θ : Feature p} {ν L H B : ℝ} (hsource : TwoSidedInstanceSource d θ ν L H B)
    (c σsq : ℝ≥0) (hadm : AdmissibleTraining μ (U * diagonal d * Uᵀ) c σsq)
    {f : ℝ → ℝ} (hf : Measurable f) :
    ENNReal.ofReal ((min L 1 / 2) * classStructuredRate n {d} c σsq ν 1) ≤
      modelLearningRisk (observedTrainingLaw μ (rotateFeature U θ)) (U*diagonal d*Uᵀ) c
        (rotateFeature U θ) (spectralEstimator f) := by
  let g := gaussianMeanGain n (fun i => (c : ℝ) + d i) f
  have hsum := instanceStructuredRate_le_coordinateGainLoss (n := n) hd hsource c σsq g
  have hv : (σsq : ℝ) ≤ σsq + measurementLoss (diagonal d) c θ :=
    le_add_of_nonneg_right (measurementLoss_nonneg_of_psd (posSemidef_diagonal_iff.mpr hd) c θ)
  refine (ENNReal.ofReal_le_ofReal (hsum.trans ?_)).trans
    (fixedInstance_meanGain_risk_lower hn d hd U hU θ c σsq hadm hf)
  exact Finset.sum_le_sum fun i _ => add_le_add_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hv
      (Nat.cast_nonneg n)) (sq_nonneg (g i))) _

/-- Infimizing over the paper's locally regular spectral class preserves the same
constant, including under the rescaled-window convention at zero measurement noise. -/
theorem instanceSpectralRisk_structured_lower {μ : Measure (LatentTraining n p)}
    (hn : 0 < n) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (U : Covariance p) (hU : U * Uᵀ = 1)
    {θ : Feature p} {ν L H B : ℝ} (hsource : TwoSidedInstanceSource d θ ν L H B)
    (c σsq : ℝ≥0) (hadm : AdmissibleTraining μ (U * diagonal d * Uᵀ) c σsq) (M : ℝ≥0) (lo hi : ℝ) :
    ENNReal.ofReal ((min L 1 / 2) * classStructuredRate n {d} c σsq ν 1) ≤
      instanceSpectralRisk μ (U*diagonal d*Uᵀ) (rotateFeature U θ) c M lo hi :=
  le_iInf fun f => fixedInstance_structured_risk_lower hn d hd U hU hsource c σsq hadm f.property.1

/-- At zero measurement variance the perturbation functional vanishes, so the
structured inequality supplies the full fixed-instance lower rate at this endpoint. -/
theorem noiseless_instanceSpectralRisk_lower {μ : Measure (LatentTraining n p)}
    (hn : 0 < n) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (U : Covariance p) (hU : U * Uᵀ = 1)
    {θ : Feature p} {ν L H B : ℝ} (hsource : TwoSidedInstanceSource d θ ν L H B)
    (σsq : ℝ≥0) (hadm : AdmissibleTraining μ (U * diagonal d * Uᵀ) 0 σsq) (M : ℝ≥0) (lo hi : ℝ) :
    ENNReal.ofReal ((min L 1 / 2) *
      (classStructuredRate n {d} 0 σsq ν 1 + instancePerturbationRate d θ 0)) ≤
      instanceSpectralRisk μ (U*diagonal d*Uᵀ) (rotateFeature U θ) 0 M lo hi := by
  simpa only [instancePerturbationRate_zero, add_zero] using
    instanceSpectralRisk_structured_lower hn d hd U hU hsource 0 σsq hadm M lo hi

end Papers.arxiv_2612_42617
