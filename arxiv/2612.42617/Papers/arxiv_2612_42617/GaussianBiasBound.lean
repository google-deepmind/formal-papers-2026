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

public import Papers.arxiv_2612_42617.GoodEventBias
public import Papers.arxiv_2612_42617.GaussianEffectiveRank
public import Papers.arxiv_2612_42617.ExpectedLinearWord
public import Papers.arxiv_2612_42617.EffectiveDimension

/-! # Averaging the realized prediction bias over a Gaussian design -/

@[expose] public section

open Matrix MeasureTheory Set
open scoped MatrixOrder Matrix.Norms.L2Operator ENNReal

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- Probability budget for failure of one regularized covariance comparison. -/
noncomputable def gaussianComparisonError (n : ℕ) : ℝ := Real.exp (-((n : ℝ) / (32 * 7200^2)))

/-- Coefficient of the localized squared norm in the expected resolvent bias. -/
noncomputable def gaussianBiasFluctuation (n k : ℕ) (K : Covariance p) (r : ℝ) : ℝ :=
  let B := whitenedPopulation K r
  4 * (((k + 1 : ℝ)^2 / n) * (2 * (B * B).trace) +
    (resolventRemainderConstant k)^2 * (384 * Real.exp 1 * 7200^4) *
    (effectiveDimension K r / n)^2)

/-- Finite-sample budget for the bias before thresholding. -/
noncomputable def gaussianResolventBiasBudget (n k : ℕ) (K :
    Covariance p) (r : ℝ) (β : Feature p) : ℝ :=
  let P := regularizedPopulation K r
  let L := r • P⁻¹
  let z := rotateFeature (CFC.sqrt P) β
  2 * quadraticLoss (whitenedPopulation K r) (rotateFeature (L^(k+1)) z) +
    gaussianBiasFluctuation n k K r * ‖rotateFeature L z‖^2 +
    ‖K‖ * ‖β‖^2 * gaussianComparisonError n

private theorem integrate_on_good_event {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {bad : Set Ω} (hb : MeasurableSet bad) (hg : Integrable g μ)
    (hg₀ : ∀ x, 0 ≤ g x) {U T e : ℝ} (hU : 0 ≤ U) (hT : (∫ x, g x ∂μ) ≤ T)
    (he₀ : 0 ≤ e) (he : μ bad ≤ ENNReal.ofReal e)
    (hgood : ∀ x ∉ bad, f x ≤ g x) (hbad : ∀ x ∈ bad, f x ≤ U) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal (T + U * e) := by
  have hT₀ : 0 ≤ T := (integral_nonneg hg₀).trans hT
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (g x) + bad.indicator (fun _ => ENNReal.ofReal U) x ∂μ := by
      apply lintegral_mono
      intro x
      dsimp only
      by_cases h : x ∈ bad
      · rw [Set.indicator_of_mem h]
        exact (ENNReal.ofReal_le_ofReal (hbad x h)).trans le_add_self
      · rw [Set.indicator_of_notMem h, add_zero]
        exact ENNReal.ofReal_le_ofReal (hgood x h)
    _ = ENNReal.ofReal (∫ x, g x ∂μ) + ENNReal.ofReal U * μ bad := by
      rw [lintegral_add_right (fun x => ENNReal.ofReal (g x)) (measurable_const.indicator hb),
        lintegral_indicator_const hb,
        ← ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ hg₀)]
    _ ≤ ENNReal.ofReal T + ENNReal.ofReal U * ENNReal.ofReal e :=
      add_le_add (ENNReal.ofReal_le_ofReal hT) (by gcongr)
    _ = _ := by rw [← ENNReal.ofReal_mul hU, ENNReal.ofReal_add hT₀ (mul_nonneg hU he₀)]


private theorem regularized_bad_event {K : Covariance p} (hK : K.PosSemidef) {r : ℝ} (hr : 0 < r)
    (hn : 0 < n) (hsize : effectiveDimension K r / n ≤ 1 / (32 * 7200 ^ 2))
    (hu : 1 ≤ (n : ℝ) / (32 * 7200 ^ 2)) :
    gaussianRows n K {X | 1/2 < ‖regularizedDeviation K r X‖} ≤
      ENNReal.ofReal (gaussianComparisonError n) :=
  covariance_badEvent_le (regularizedDeviation_tail_of_effectiveRank gaussianEffectiveRankTail
    (by norm_num) hn hK hr) (by norm_num) hn hsize hu

/-- Expected unthresholded bias, with an explicit exceptional-event remainder. -/
theorem gaussian_resolventBias_bound (k : ℕ) {K : Covariance p} (hK : K.PosSemidef)
    {r : ℝ} (hr : 0 < r) (hn : 0 < n) (β : Feature p)
    (hsize : effectiveDimension K r / n ≤ 1 / (32 * 7200 ^ 2)) (hu :
      1 ≤ (n : ℝ) / (32 * 7200 ^ 2)) :
    (∫⁻ X, ENNReal.ofReal (quadraticLoss K (rotateFeature
      ((r • (regularizedPopulation (sampleCovariance X) r)⁻¹)^(k+1)) β)) ∂gaussianRows n K)
      ≤ ENNReal.ofReal (gaussianResolventBiasBudget n k K r β) := by
  let μ := gaussianRows n K
  let P := regularizedPopulation K r
  let B := whitenedPopulation K r
  let L := r • P⁻¹
  let z := rotateFeature (CFC.sqrt P) β
  let w := rotateFeature L z
  let A := quadraticLoss B (rotateFeature (L^(k+1)) z)
  let F (X : Design n p) := quadraticLoss B (rotateFeature (resolventLinearWord L
    (regularizedDeviation K r X) k) w)
  let V (X : Design n p) := ‖regularizedDeviation K r X‖^4
  let J := 4 * (resolventRemainderConstant k)^2 * ‖w‖^2
  let g (X : Design n p) := 2*A + 4*F X + J*V X
  have hB := whitenedPopulation_posSemidef hK r
  have hA : 0 ≤ A := quadraticLoss_nonneg hB _
  have hF (X) : 0 ≤ F X := quadraticLoss_nonneg hB _
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  obtain ⟨hFi, hFm⟩ := expected_resolventLinearWord_bound hn hK hr k w
  change Integrable F μ at hFi
  change (∫ X, F X ∂μ) ≤ ((k+1:ℝ)^2 / n) * (2*(B*B).trace) * ‖w‖^2 at hFm
  obtain ⟨hVi, hVm⟩ := gaussian_regularizedDeviation_fourthMoment hn hK hr
    (le_trans hsize (by norm_num : (1:ℝ)/(32*7200^2) ≤ 1))
  change Integrable V μ at hVi
  change (∫ X, V X ∂μ) ≤ 384 * Real.exp 1 * 7200^4 * (effectiveDimension K r / n)^2 at hVm
  have hgi : Integrable g μ := ((integrable_const _).add (hFi.const_mul 4)).add (hVi.const_mul J)
  have hgm : (∫ X, g X ∂μ) ≤ 2*A + gaussianBiasFluctuation n k K r * ‖w‖^2 := by
    dsimp only [g]
    rw [integral_add (f := fun X => 2*A + 4*F X) (g := fun X =>
      J*V X) ((integrable_const _).add (hFi.const_mul 4)) (hVi.const_mul J),
      integral_add (f := fun _ => 2*A) (g := fun X => 4*F X) (integrable_const _)
        (hFi.const_mul 4), integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_const_mul]
    calc _ ≤ 2*A + 4*(((k+1:ℝ)^2 / n) * (2*(B*B).trace) * ‖w‖^2) +
             J * (384 * Real.exp 1 * 7200^4 * (effectiveDimension K r / n)^2) := by gcongr
         _ = _ := by unfold gaussianBiasFluctuation; dsimp only [B, J]; ring
  apply integrate_on_good_event (bad := {X | 1/2 < ‖regularizedDeviation K r X‖})
    (measurableSet_lt measurable_const (continuous_regularizedDeviation K r).norm.measurable) hgi
    (fun X => by dsimp only [g, V]; positivity [hF X]) (by positivity) hgm (Real.exp_nonneg _)
      (regularized_bad_event hK hr hn hsize hu)
  · intro X hX
    have hx := tikhonovResolvent_bias_goodEvent k hK hr X β (le_of_not_gt hX)
    apply hx.trans_eq
    dsimp only [g, V, F, A, P, B, L, z, w, J]
    ring
  · exact fun X _ => tikhonovResolvent_bias_uniform _ hr K X β


/-- The additional bias from a hard cutoff can be integrated on its own comparison event. -/
private theorem thresholdBias_integrate {K : Covariance p} (hK : K.PosSemidef)
    {r : ℝ} (hr : 0 < r) (q : ℕ) (a : ℝ) (β : Feature p) (ρ : Measure (Design n p))
    [IsProbabilityMeasure ρ] {bad : Set (Design n p)} (hb : MeasurableSet bad)
    {T e V : ℝ} (hT : 0 ≤ T) (he : ρ bad ≤ ENNReal.ofReal e) (he₀ : 0 ≤ e)
    (hres : (∫⁻ X, ENNReal.ofReal (quadraticLoss K (rotateFeature
      ((r • (regularizedPopulation (sampleCovariance X) r)⁻¹) ^ q) β)) ∂ρ) ≤ ENNReal.ofReal V)
    (hV : 0 ≤ V)
    (hgood : ∀ X ∉ bad, quadraticLoss K (spectralBias (thresholdTikhonov q r a) β X) ≤
      2 * quadraticLoss K (rotateFeature ((r • (regularizedPopulation
        (sampleCovariance X) r)⁻¹) ^ q) β) + T) :
    (∫⁻ X, ENNReal.ofReal (quadraticLoss K (spectralBias (thresholdTikhonov q r a) β X)) ∂ρ) ≤
      ENNReal.ofReal (2*V + T + ‖K‖ * ‖β‖^2 * e) := by
  let f (X : Design n p) := quadraticLoss K (rotateFeature ((r • (regularizedPopulation
    (sampleCovariance X) r)⁻¹)^q) β)
  let U := ‖K‖ * ‖β‖^2
  have hf X : 0 ≤ f X := quadraticLoss_nonneg hK _
  have hU : 0 ≤ U := by dsimp [U]; positivity
  calc
    _ ≤ ∫⁻ X, ((2:ℝ≥0∞) * ENNReal.ofReal (f X) + ENNReal.ofReal T) +
          bad.indicator (fun _ => ENNReal.ofReal U) X ∂ρ := by
      apply lintegral_mono
      intro X
      dsimp only
      by_cases hx : X ∈ bad
      · rw [Set.indicator_of_mem hx]
        exact (ENNReal.ofReal_le_ofReal (thresholdTikhonov_bias_uniform
          q hr a K X β)).trans le_add_self
      · rw [Set.indicator_of_notMem hx, add_zero]
        have hg := ENNReal.ofReal_le_ofReal (hgood X hx)
        change _ ≤ ENNReal.ofReal (2*f X + T) at hg
        simpa only [ENNReal.ofReal_add (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hf X)) hT,
          ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat] using hg
    _ = (2:ℝ≥0∞) * (∫⁻ X, ENNReal.ofReal (f X) ∂ρ) + ENNReal.ofReal T +
      ENNReal.ofReal U * ρ bad := by
      rw [lintegral_add_right _ (measurable_const.indicator hb), lintegral_indicator_const hb,
        lintegral_add_right _ (measurable_const (a := ENNReal.ofReal T)), lintegral_const,
        measure_univ, mul_one, lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ (2:ℝ≥0∞) * ENNReal.ofReal V + ENNReal.ofReal T + ENNReal.ofReal U *
      ENNReal.ofReal e := by gcongr
    _ = _ := by rw [ENNReal.ofReal_add (by positivity) (mul_nonneg hU he₀),
              ENNReal.ofReal_add (by positivity) hT, ENNReal.ofReal_mul hU,
                ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
                simp [U]

/-- Any nonnegative cutoff, also zero, admits a deterministic scalar penalty.
This is the branch used when the affected dimension is large. -/
theorem thresholdBias_expected_uniform {K : Covariance p} (hK : K.PosSemidef)
    {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (q : ℕ) (β : Feature p)
    (ρ : Measure (Design n p)) [IsProbabilityMeasure ρ] {V : ℝ} (hV : 0 ≤ V)
    (hres : (∫⁻ X, ENNReal.ofReal (quadraticLoss K (rotateFeature
      ((r • (regularizedPopulation (sampleCovariance X) r)⁻¹) ^ q) β)) ∂ρ) ≤ ENNReal.ofReal V) :
    (∫⁻ X, ENNReal.ofReal (quadraticLoss K (spectralBias (thresholdTikhonov q r a) β X)) ∂ρ) ≤
      ENNReal.ofReal (2*V + 2*‖K‖*(min 1 (q*(a/r))*‖β‖)^2) := by
  have h := thresholdBias_integrate hK hr q a β ρ (bad := ∅) MeasurableSet.empty
    (T := 2*‖K‖*(min 1 (q*(a/r))*‖β‖)^2) (by positivity) (e := 0) (by simp) le_rfl hres hV
    (fun X _ => (thresholdTikhonov_bias_split_bound q hr a hK X β).trans (by
      have hstep := cutoffIncrement_quadraticLoss_uniform q hr ha
        (sampleCovariance_posSemidef X) K β
      linarith))
  simpa using h

/-- The localized cutoff cost at a positive second regularization scale.
The regularization scale r for the estimator itself can be chosen independently. -/
theorem gaussian_thresholdBias_expected_local {K : Covariance p} (hK : K.PosDef)
    {r δ a : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hn : 0 < n) (q : ℕ) (β : Feature p)
    (hsize : effectiveDimension K δ / n ≤ 1 / (32 * 7200 ^ 2)) (hu : 1 ≤ (n : ℝ) / (32 * 7200 ^ 2))
    {V : ℝ} (hV : 0 ≤ V)
    (hres : (∫⁻ X, ENNReal.ofReal (quadraticLoss K (rotateFeature
      ((r • (regularizedPopulation (sampleCovariance X) r)⁻¹) ^ q) β)) ∂gaussianRows n K) ≤
        ENNReal.ofReal V) :
    (∫⁻ X, ENNReal.ofReal (quadraticLoss K (spectralBias (thresholdTikhonov
      q r a) β X)) ∂gaussianRows n K) ≤
      ENNReal.ofReal (2*V + 8*(a+δ)^2*quadraticLoss K⁻¹ β + ‖K‖ *
        ‖β‖^2 * gaussianComparisonError n) :=
  thresholdBias_integrate hK.posSemidef hr q a β _ (bad := {X | 1/2 < ‖regularizedDeviation K δ X‖})
    (measurableSet_lt measurable_const (continuous_regularizedDeviation K δ).norm.measurable)
    (mul_nonneg (by positivity) (quadraticLoss_nonneg hK.inv.posSemidef β))
    (regularized_bad_event hK.posSemidef hδ hn hsize hu) (Real.exp_nonneg _) hres hV
    (fun X hx => thresholdTikhonov_bias_goodEvent q hr hδ hK X β (le_of_not_gt hx))

end Papers.arxiv_2612_42617
