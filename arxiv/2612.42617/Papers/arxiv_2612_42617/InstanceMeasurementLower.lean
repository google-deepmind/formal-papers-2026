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

public import Papers.arxiv_2612_42617.InstanceStructuredLower
public import Papers.arxiv_2612_42617.SpectralUpperRate
public import Papers.arxiv_2612_42617.InstanceWindowBias
public import Papers.arxiv_2612_42617.InstanceWindowVariance

/-! # From expected bulk spectral mass to a lower bound on measurement risk -/

@[expose] public section

open MeasureTheory Matrix Set
open scoped ENNReal NNReal MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

theorem instancePerturbationRate_nonneg (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (θ : Feature p) (c : ℝ≥0) : 0 ≤ instancePerturbationRate d θ c :=
  Finset.sum_nonneg fun i _ => by dsimp [instancePerturbationRate]; positivity [hd i]

/-- The instance perturbation functional is at most one quarter of the additional
oracle loss. The factor follows coordinate by coordinate from (d-c)² ≥ 0. -/
theorem four_mul_instancePerturbationRate_le_measurementLoss (d : Fin p → ℝ)
    (hd : ∀ i, 0 ≤ d i) (θ : Feature p) (c : ℝ≥0) :
    4 * instancePerturbationRate d θ c ≤ measurementLoss (diagonal d) c θ := by
  rcases eq_zero_or_pos c with rfl | hc
  · simp
  rw [measurementLoss_diagonal_eq_sum d hd hc θ, instancePerturbationRate, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hden : 0 < d i + (c : ℝ) := add_pos_of_nonneg_of_pos (hd i) hc
  rw [add_comm (c : ℝ) (d i)]
  have hscalar : 4*(c : ℝ)*d i ≤ (d i+c)^2 := by nlinarith only [sq_nonneg (d i-(c : ℝ))]
  calc 4*((c : ℝ)^2*d i^2*(θ i)^2/(d i+c)^3) =
      ((c : ℝ)*d i*(θ i)^2/(d i+c)^3)*(4*c*d i) := by ring
    _ ≤ ((c : ℝ)*d i*(θ i)^2/(d i+c)^3)*(d i+c)^2 :=
      mul_le_mul_of_nonneg_left hscalar (by positivity [hd i])
    _ = _ := by field_simp

/-- Rewriting the weighted coordinate masses uses the actual observed coefficient,
with its attenuation relative to the latent coefficient. -/
private theorem instancePerturbationRate_eq_observed_sum (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (θ : Feature p) {c : ℝ≥0} (hc : 0 < c) :
    instancePerturbationRate d θ c =
      (c : ℝ) * ∑ i, (sourceObserved d c 1 θ i)^2 / (1 + d i/c) := by
  rw [instancePerturbationRate_eq_quadraticLoss d hd θ hc, diagonalCutoffPenalty_eq_sum d hd hc,
    sourceObserved_eq_predictive d hd hc, diagonalSource_one, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hc' : 0 < (c : ℝ) := hc
  rw [show 1 + d i/(c : ℝ) = (d i+c)/c by field_simp; ring]
  rw [div_div_eq_mul_div]
  ring

/-- The two window estimates used by the paper at a single sample size, stated under
the actual Gaussian design with eigenvalues c+d. The same interval and its
positive constants are used for every filter in the comparison. -/
structure HasInstanceWindowMass (n : ℕ) (d : Fin p → ℝ) (c : ℝ≥0) (J : Set ℝ)
    (coordMass traceMass : ℝ) : Prop where
  coordinate : ∀ i, coordMass/(1 + d i / (c : ℝ)) ≤
    ∫ X, coordinateWindowMass ((c : ℝ)⁻¹ • sampleCovariance X) i J
      ∂gaussianRows n (diagonal fun j => (c : ℝ) + d j)
  traceBound : traceMass*n ≤ ∫ X, (cfc (J.indicator (fun _ => (1 : ℝ)))
      ((c : ℝ)⁻¹ • sampleCovariance X)).trace
      ∂gaussianRows n (diagonal fun j => (c : ℝ) + d j)

/-- Summing all reciprocal population scales gives p minus the clean effective
dimension at the measurement variance. -/
theorem sum_inv_measurementScale_eq (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) {c : ℝ≥0} (hc : 0 < c) :
    ∑ i, (1 + d i/(c : ℝ))⁻¹ = p - effectiveDimension (diagonal d) c := by
  have hcℝ : 0 < (c : ℝ) := hc
  rw [effectiveDimension_eq_trace_whitened (posSemidef_diagonal_iff.mpr hd) hcℝ,
    trace_whitenedPopulation_diagonal d hd hcℝ]
  have hid (i : Fin p) : (1+d i/(c : ℝ))⁻¹ = 1-d i/(d i+c) := by
    have hden : 0 < d i + (c : ℝ) := add_pos_of_nonneg_of_pos (hd i) hcℝ
    rw [show 1 + d i/(c : ℝ) = (d i+c)/c by field_simp; ring, inv_div]
    field_simp
    ring
  simp_rw [hid]
  simp [Finset.sum_sub_distrib]

/-- The trace estimate follows from the coordinate estimate as soon as a
positive fraction of the sample size is left after subtracting the effective dimension. -/
theorem hasInstanceWindowMass_of_coordinate (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    {c : ℝ≥0} (hc : 0 < c) {J : Set ℝ} (hJ : MeasurableSet J) {a g : ℝ} (ha : 0 ≤ a)
    (hcount : g * n ≤ p - effectiveDimension (diagonal d) c)
    (hcoord : ∀ i, a / (1 + d i / (c : ℝ)) ≤ ∫ X, coordinateWindowMass
      ((c : ℝ)⁻¹ • sampleCovariance X) i J ∂gaussianRows n (diagonal fun j => (c : ℝ) + d j)) :
    HasInstanceWindowMass n d c J a (a*g) := by
  refine ⟨hcoord, ?_⟩
  let S (X : Design n p) := (c : ℝ)⁻¹ • sampleCovariance X
  let ρ := gaussianRows n (diagonal fun j => (c : ℝ) + d j)
  have hm : Measurable S := continuous_sampleCovariance.measurable.const_smul (c : ℝ)⁻¹
  have hS (X : Design n p) : (S X).IsHermitian :=
    ((sampleCovariance_posSemidef X).smul (inv_nonneg.mpr c.val_nonneg)).isHermitian
  change a*g*n ≤ ∫ X, ∑ i, coordinateWindowMass (S X) i J ∂ρ
  rw [integral_finsetSum _ (fun i _ => integrable_coordinateWindowMass hm hS i hJ), mul_assoc]
  calc a*(g*n) ≤ a*(p-effectiveDimension (diagonal d) c) := mul_le_mul_of_nonneg_left hcount ha
    _ = ∑ i, a/(1+d i/(c : ℝ)) := by rw [← sum_inv_measurementScale_eq d hd hc, Finset.mul_sum]; rfl
    _ ≤ _ := Finset.sum_le_sum fun i _ => hcoord i

/-- Every locally regular spectral filter pays the fixed-instance measurement rate
when the common rescaled interval satisfies the two expected mass bounds. -/
theorem fixedInstance_measurement_risk_lower_of_windowMass {μ : Measure (LatentTraining n p)}
    (hn : 0 < n) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (U : Covariance p) (hU : U * Uᵀ = 1)
    (θ : Feature p) (c σsq : ℝ≥0) (hc : 0 < c)
    (hadm : AdmissibleTraining μ (U * diagonal d * Uᵀ) c σsq)
    {M : ℝ≥0} {lo hi E δ a b : ℝ} (hδ : 0 < δ) (hleft : 0 < E - δ)
    (hJ : Icc (E - δ) (E + δ) ⊆ Icc lo hi) (hr : (M : ℝ) * δ ≤ 1 / 4)
    (hb : 0 < b) (hmass : HasInstanceWindowMass n d c (Icc (E - δ) (E + δ)) a b)
    {f : ℝ → ℝ} (hf : f ∈ locallyRegularSpectralClass lo hi M c) :
    ENNReal.ofReal (min (a/16) (b/(4*(E+δ))) * instancePerturbationRate d θ c) ≤
      modelLearningRisk (observedTrainingLaw μ (rotateFeature U θ)) (U*diagonal d*Uᵀ) c
        (rotateFeature U θ) (spectralEstimator f) := by
  let s := fun i => (c : ℝ)+d i
  let β := sourceObserved d c 1 θ
  let W := instancePerturbationRate d θ c
  let v := (σsq : ℝ) + measurementLoss (diagonal d) c θ
  have hs (i) : (c : ℝ) ≤ s i := le_add_of_nonneg_right (hd i)
  have hW : 0 ≤ W := instancePerturbationRate_nonneg d hd θ c
  have hfour : 4*W ≤ v := (four_mul_instancePerturbationRate_le_measurementLoss d hd θ c).trans
    (le_add_of_nonneg_left σsq.val_nonneg)
  have hv : 0 ≤ v := (mul_nonneg (by norm_num) hW).trans hfour
  have hhi : 0 < E+δ := by linarith
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hc' : 0 < (c : ℝ) := hc
  rw [fixedSignal_spectralRisk d hd U hU θ c σsq hadm hf.1]
  change ENNReal.ofReal (min (a/16) (b/(4*(E+δ))) * W) ≤
    ∫⁻ X, ENNReal.ofReal (spectralRiskAtDesign f (diagonal s) β v X) ∂gaussianRows n (diagonal s)
  rw [lintegral_spectralRiskAtDesign hf.1 (posSemidef_diagonal_iff.mpr (fun i =>
    c.val_nonneg.trans (hs i))) β hv]
  rcases filterResponse_window_dichotomy hf hδ.le hJ hr with hres | hresp
  · refine (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right
      (min_le_left _ _) hW).trans ?_)).trans
      ((gaussian_window_bias_lower n s hc' hs β measurableSet_Icc hres).trans le_self_add)
    calc (a/16)*W = ((c : ℝ)/16) * ∑ i, (β i)^2*(a/(1+d i/(c : ℝ))) := by
            dsimp only [W, β]
            rw [instancePerturbationRate_eq_observed_sum d hd θ hc, ← mul_assoc,
              Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hmass.coordinate i) (sq_nonneg _)) (by positivity)
  · refine (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right
      (min_le_right _ _) hW).trans ?_)).trans
      ((gaussian_window_variance_lower hn hc' hs hleft (by linarith) hv hresp).trans le_add_self)
    calc b/(4*(E+δ))*W ≤ b/(4*(E+δ))*(v/4) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (v/(16*n*(E+δ)))*(b*n) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass.traceBound (by positivity)

/-- Infimizing over filters preserves the measurement lower bound because the
window and its mass constants were fixed before the filter was chosen. -/
theorem instanceSpectralRisk_measurement_lower_of_windowMass {μ : Measure (LatentTraining n p)}
    (hn : 0 < n) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (U : Covariance p) (hU : U * Uᵀ = 1)
    (θ : Feature p) (c σsq : ℝ≥0) (hc : 0 < c)
    (hadm : AdmissibleTraining μ (U * diagonal d * Uᵀ) c σsq)
    {M : ℝ≥0} {lo hi E δ a b : ℝ} (hδ : 0 < δ) (hleft : 0 < E - δ)
    (hJ : Icc (E - δ) (E + δ) ⊆ Icc lo hi) (hr : (M : ℝ) * δ ≤ 1 / 4)
    (hb : 0 < b) (hmass : HasInstanceWindowMass n d c (Icc (E - δ) (E + δ)) a b) :
    ENNReal.ofReal (min (a/16) (b/(4*(E+δ))) * instancePerturbationRate d θ c) ≤
      instanceSpectralRisk μ (U*diagonal d*Uᵀ) (rotateFeature U θ) c M lo hi :=
  le_iInf fun f => fixedInstance_measurement_risk_lower_of_windowMass hn d hd U hU θ c σsq hc
    hadm hδ hleft hJ hr hb hmass f.property

/-- The structured and measurement terms give one finite-sample lower bound for
the comparator, conditional on the expected spectral mass of the window. -/
theorem instanceSpectralRisk_total_lower_of_windowMass {μ : Measure (LatentTraining n p)}
    (hn : 0 < n) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (U : Covariance p) (hU : U * Uᵀ = 1)
    {θ : Feature p} {ν L H B : ℝ} (hsource : TwoSidedInstanceSource d θ ν L H B)
    (c σsq : ℝ≥0) (hc : 0 < c) (hadm : AdmissibleTraining μ (U * diagonal d * Uᵀ) c σsq)
    {M : ℝ≥0} {lo hi E δ a b : ℝ} (hδ : 0 < δ) (hleft : 0 < E - δ)
    (hJ : Icc (E - δ) (E + δ) ⊆ Icc lo hi) (hr : (M : ℝ) * δ ≤ 1 / 4)
    (ha : 0 < a) (hb : 0 < b) (hmass : HasInstanceWindowMass n d c (Icc (E - δ) (E + δ)) a b) :
    ENNReal.ofReal ((min (min L 1 / 2) (min (a/16) (b/(4*(E+δ)))) / 2) *
      (classStructuredRate n {d} c σsq ν 1 + instancePerturbationRate d θ c)) ≤
      instanceSpectralRisk μ (U*diagonal d*Uᵀ) (rotateFeature U θ) c M lo hi := by
  let S := classStructuredRate n {d} c σsq ν 1
  let W := instancePerturbationRate d θ c
  let s := min L 1 / 2
  let t := min (a/16) (b/(4*(E+δ)))
  have hhi : 0 < E+δ := by linarith
  have hs : 0 ≤ s := by dsimp [s]; positivity [hsource.positiveLower]
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hmin := le_min hs ht
  have hS : 0 ≤ S := classStructuredRate_nonneg ⟨d, rfl⟩ c σsq ν 1
  have hW : 0 ≤ W := instancePerturbationRate_nonneg d hd θ c
  change ENNReal.ofReal ((min s t / 2)*(S+W)) ≤ _
  rcases le_total S W with h | h
  · refine (ENNReal.ofReal_le_ofReal ?_).trans
      (instanceSpectralRisk_measurement_lower_of_windowMass hn d hd U hU θ
        c σsq hc hadm hδ hleft hJ hr hb hmass)
    change (min s t / 2)*(S+W) ≤ t*W
    linarith only [mul_le_mul_of_nonneg_left h hmin,
      mul_le_mul_of_nonneg_right (min_le_right s t) hW]
  · refine (ENNReal.ofReal_le_ofReal ?_).trans
      (instanceSpectralRisk_structured_lower hn d hd U hU hsource c σsq hadm M lo hi)
    change (min s t / 2)*(S+W) ≤ s*S
    linarith only [mul_le_mul_of_nonneg_left h hmin,
      mul_le_mul_of_nonneg_right (min_le_left s t) hS]

/-- In the small-effective-dimension regime, a single family of expected coordinate
mass bounds suffices for the two-term lower bound. A lower aspect ratio φ and
effective dimension at most φn/2 give trace mass at least aφn/2. -/
theorem instanceSpectralRisk_total_lower_of_coordinateMass {μ : Measure (LatentTraining n p)}
    (hn : 0 < n) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (U : Covariance p) (hU : U * Uᵀ = 1)
    {θ : Feature p} {ν L H B : ℝ} (hsource : TwoSidedInstanceSource d θ ν L H B)
    (c σsq : ℝ≥0) (hc : 0 < c) (hadm : AdmissibleTraining μ (U * diagonal d * Uᵀ) c σsq)
    {M : ℝ≥0} {lo hi E δ a φ : ℝ} (hδ : 0 < δ) (hleft : 0 < E - δ)
    (hJ : Icc (E - δ) (E + δ) ⊆ Icc lo hi) (hr : (M : ℝ) * δ ≤ 1 / 4)
    (ha : 0 < a) (hφ : 0 < φ) (haspect : φ * n ≤ p)
    (heff : effectiveDimension (diagonal d) c ≤ φ * n / 2)
    (hcoord : ∀ i, a / (1 + d i / (c : ℝ)) ≤ ∫ X, coordinateWindowMass
      ((c : ℝ)⁻¹ • sampleCovariance X) i (Icc (E - δ) (E + δ))
      ∂gaussianRows n (diagonal fun j => (c : ℝ) + d j)) :
    ENNReal.ofReal ((min (min L 1 / 2) (min (a/16) (a*(φ/2)/(4*(E+δ)))) / 2) *
      (classStructuredRate n {d} c σsq ν 1 + instancePerturbationRate d θ c)) ≤
      instanceSpectralRisk μ (U*diagonal d*Uᵀ) (rotateFeature U θ) c M lo hi := by
  have hcount : φ/2*n ≤ p-effectiveDimension (diagonal d) c := by linarith
  exact instanceSpectralRisk_total_lower_of_windowMass hn d hd U hU hsource c σsq hc hadm
    hδ hleft hJ hr ha (by positivity) (hasInstanceWindowMass_of_coordinate d hd hc
      measurableSet_Icc ha.le hcount hcoord)

end Papers.arxiv_2612_42617
