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

public import Papers.arxiv_2612_42617.CrossoverLatentRate
public import Papers.arxiv_2612_42617.GaussianEffectiveRank

/-!
# Covariance concentration at the class tuning (Lemma E.3)

The population covariance may be singular.
The sample size threshold uses the effective dimension at twice the clean
crossover, so it works simultaneously for all measurement variances.
-/

@[expose] public section

open Matrix MeasureTheory Filter
open scoped NNReal ENNReal MatrixOrder Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

private theorem deviation_probability_of_tail {K : Covariance p} {r a u : ℝ}
    (hb : gaussianRows n K {X | a < ‖regularizedDeviation K r X‖} ≤
      ENNReal.ofReal (Real.exp (-u))) :
    1 - ENNReal.ofReal (Real.exp (-u)) ≤
      gaussianRows n K {X | ‖regularizedDeviation K r X‖ ≤ a} := by
  let G := {X : Design n p | ‖regularizedDeviation K r X‖ ≤ a}
  have hG : MeasurableSet G :=
    measurableSet_le (continuous_regularizedDeviation K r).norm.measurable measurable_const
  have hcompl : Gᶜ = {X | a < ‖regularizedDeviation K r X‖} := by ext; simp [G]
  rw [← hcompl] at hb
  calc 1 - _ ≤ 1 - gaussianRows n K Gᶜ := tsub_le_tsub_left hb _
       _ = gaussianRows n K G := by
         rw [← prob_compl_eq_one_sub hG.compl, compl_compl]
/-- Lemma E.3(i) with an absolute constant, for every positive regularization. -/
theorem gaussian_covariance_concentration (hn : 0 < n) {K : Covariance p}
    (hK : K.PosSemidef) {r u : ℝ} (hr : 0 < r) (hu : 1 ≤ u) :
    1 - ENNReal.ofReal (Real.exp (-u)) ≤ gaussianRows n K
      {X | ‖regularizedDeviation K r X‖ ≤
        7200 * max (Real.sqrt ((effectiveDimension K r + u) / n))
          ((effectiveDimension K r + u) / n)} :=
  deviation_probability_of_tail
    (regularizedDeviation_tail_of_effectiveRank gaussianEffectiveRankTail
      (by norm_num) hn hK hr u hu)

/-- The norm inequality and both Loewner comparisons hold on the same event. -/
theorem gaussian_covariance_comparison (hn : 0 < n) {K : Covariance p}
    (hK : K.PosSemidef) {r : ℝ} (hr : 0 < r)
    (hd : effectiveDimension K r / n ≤ 1 / (32 * 7200 ^ 2))
    (hu : 1 ≤ (n : ℝ) / (32 * 7200 ^ 2)) :
    1 - ENNReal.ofReal (Real.exp (-((n : ℝ) / (32 * 7200 ^ 2)))) ≤
      gaussianRows n K {X | ‖regularizedDeviation K r X‖ ≤ 1/2 ∧
        (1/2 : ℝ) • regularizedPopulation K r ≤ regularizedPopulation (sampleCovariance X) r ∧
        regularizedPopulation (sampleCovariance X) r ≤ (3/2 : ℝ) • regularizedPopulation K r} := by
  have hb := covariance_badEvent_le
    (regularizedDeviation_tail_of_effectiveRank gaussianEffectiveRankTail (by norm_num) hn hK hr)
    (by norm_num) hn hd hu
  exact (deviation_probability_of_tail hb).trans
    (measure_mono fun X hX => ⟨hX, regularizedSample_sandwich_half X hK hr hX⟩)

/-- Apply the clean effective dimension assumption at the smaller scale s.
This avoids any upper constraint on the actual regularization r. -/
theorem effectiveDimension_div_le_earlier_count {spectra : Set (Fin p → ℝ)}
    {d : Fin p → ℝ} (hmem : d ∈ spectra) (hd : ∀ i, 0 ≤ d i)
    (U : Covariance p) (hU : U * Uᵀ = 1) (c : ℝ≥0) {E t₁ s r φ : ℝ}
    (heff : HasEffectiveDimensionBound spectra E t₁) (hE : 0 ≤ E)
    (hs : 0 < s) (hs₁ : s ≤ t₁) (hsr : s ≤ r) (hφ : (p : ℝ) / n ≤ φ) :
    effectiveDimension (observedCovariance (U * diagonal d * Uᵀ) c) r / n ≤
      E * ((classEigenvalueCount spectra s : ℝ) / n) + φ * ((c : ℝ) / r) := by
  have hr := hs.trans_le hsr
  have hD := posSemidef_diagonal_iff.mpr hd
  have hmono : effectiveDimension (diagonal d) r ≤ effectiveDimension (diagonal d) s := by
    rw [effectiveDimension_eq_trace_whitened hD hr, trace_whitenedPopulation_diagonal d hd hr,
      effectiveDimension_eq_trace_whitened hD hs, trace_whitenedPopulation_diagonal d hd hs]
    exact Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_left (hd i)
      (add_pos_of_nonneg_of_pos (hd i) hs) (by gcongr)
  have hcount : (eigenvalueCountAt d s : ℝ) ≤ classEigenvalueCount spectra s := by
    exact_mod_cast eigenvalueCountAt_le_class hmem s
  have hclean := hmono.trans ((heff d hmem s hs hs₁).trans (mul_le_mul_of_nonneg_left hcount hE))
  calc effectiveDimension _ r / n
      ≤ (effectiveDimension (diagonal d) r + p * ((c : ℝ) / r)) / n :=
        div_le_div_of_nonneg_right (effectiveDimension_observed_le d hd U hU c hr) (by positivity)
    _ ≤ (E * classEigenvalueCount spectra s + p * ((c : ℝ) / r)) / n := by gcongr
    _ = E * ((classEigenvalueCount spectra s : ℝ) / n) + ((p : ℝ) / n) * (c / r) := by ring
    _ ≤ _ := by gcongr

/-- Retain the square of the normalized class count in the fourth moment.
The final weakening to the paper's rate will only require η ≤ 1. -/
theorem gaussian_covariance_fourthMoment_count (hn : 0 < n) {K : Covariance p}
    (hK : K.PosSemidef) {r η x L : ℝ} (hr : 0 < r)
    (hsmall : effectiveDimension K r / n ≤ 1)
    (hcount : effectiveDimension K r / n ≤ L * (η + x)) :
    Integrable (fun X => ‖regularizedDeviation K r X‖ ^ 4) (gaussianRows n K) ∧
    (∫ X, ‖regularizedDeviation K r X‖ ^ 4 ∂gaussianRows n K) ≤
      (768 * Real.exp 1 * 7200 ^ 4 * L ^ 2) * (η ^ 2 + x ^ 2) := by
  obtain ⟨hi, hb⟩ := gaussian_regularizedDeviation_fourthMoment hn hK hr hsmall
  have h₀ : 0 ≤ effectiveDimension K r / n := by
    rw [effectiveDimension_eq_trace_whitened hK hr]
    exact div_nonneg (whitenedPopulation_posSemidef hK r).trace_nonneg (by positivity)
  have hsep : (η + x)^2 ≤ 2 * (η^2 + x^2) := by nlinarith [sq_nonneg (η - x)]
  refine ⟨hi, hb.trans ?_⟩
  calc 384 * Real.exp 1 * 7200 ^ 4 * (effectiveDimension K r / n)^2
      ≤ 384 * Real.exp 1 * 7200 ^ 4 * (L * (η + x))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ hcount 2) (by positivity)
    _ = (384 * Real.exp 1 * 7200 ^ 4 * L ^ 2) * (η + x)^2 := by ring
    _ ≤ (384 * Real.exp 1 * 7200 ^ 4 * L ^ 2) * (2 * (η^2 + x^2)) := by gcongr
    _ = _ := by ring

/-- Lemma E.3(ii)–(iii) for the paper's crossover.
One sample size threshold works for every spectrum, orientation, A above
the threshold and nonnegative measurement variance c.
The probability bound refers to each design law separately. -/
theorem tuned_covariance_concentration {dim : ℕ → ℕ}
    {spectra : (n : ℕ) → Set (Fin (dim n) → ℝ)} {R ν σsq D φ E t₁ : ℝ}
    (hR : 0 < R) (hν : 0 < ν) (hσ : 0 < σsq) (hφ : 0 < φ)
    (hE : 0 ≤ E) (ht₁ : 0 < t₁)
    (hp : ∀ᶠ n in atTop, (dim n : ℝ) / n ≤ φ)
    (hne : ∀ᶠ n in atTop, (spectra n).Nonempty)
    (hd : ∀ᶠ n in atTop, ∀ d ∈ spectra n, (∀ i, 0 ≤ d i ∧ d i ≤ D) ∧ ∃ i, 0 < d i)
    (htr : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ d ∈ spectra n, (∑ i, d i) / (dim n : ℝ) ≤ ε)
    (heff : ∀ᶠ n in atTop, HasEffectiveDimensionBound (spectra n) E t₁) :
    let t := fun n => cleanCrossoverScale n (spectra n) R ν σsq
    let η := fun n => (classEigenvalueCount (spectra n) (2 * t n) : ℝ) / n
    ∃ δ : ℝ, 0 < δ ∧ ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∃ L : ℝ, 0 < L ∧
    ∀ᶠ n in atTop, ∀ d ∈ spectra n, ∀ U : Covariance (dim n), U * Uᵀ = 1 →
      ∀ A : ℝ, A₀ ≤ A → ∀ c : ℝ≥0,
      let K := observedCovariance (U * diagonal d * Uᵀ) c
      let r := A * max (t n) (c : ℝ)
      let Z := fun X : Design n (dim n) => ‖regularizedDeviation K r X‖
      0 < r ∧
      (1 - ENNReal.ofReal (Real.exp (-(δ * n))) ≤
        gaussianRows n K {X | Z X ≤ 1/2 ∧
          (1/2 : ℝ) • regularizedPopulation K r ≤ regularizedPopulation (sampleCovariance X) r ∧
          regularizedPopulation (sampleCovariance X) r ≤ (3/2 : ℝ) • regularizedPopulation K r}) ∧
      Integrable (fun X => Z X ^ 4) (gaussianRows n K) ∧
      (∫ X, Z X ^ 4 ∂gaussianRows n K) ≤ L * ((η n)^2 + ((c : ℝ) / r)^2) ∧
      (∫ X, Z X ^ 4 ∂gaussianRows n K) ≤ L * (η n + ((c : ℝ) / r)^2) := by
  intro t η
  let δ : ℝ := 1 / (32 * 7200 ^ 2)
  let L := 768 * Real.exp 1 * 7200 ^ 4 * (max E φ)^2
  have hδ : 0 < δ := by unfold δ; norm_num
  have hL : 0 < L := by
    have hm : 0 < max E φ := lt_max_of_lt_right hφ
    unfold L
    positivity
  refine ⟨δ, hδ, max 2 (φ / (δ/2)), le_max_left .., L, hL, ?_⟩
  have hbound : ∀ᶠ n in atTop, ∀ d ∈ spectra n, ∀ i, 0 ≤ d i ∧ d i ≤ D :=
    hd.mono fun _ h d hm => (h d hm).1
  have hex : ∀ᶠ n in atTop, ∃ d ∈ spectra n, ∃ i, 0 < d i := by
    filter_upwards [hne, hd] with n h h'
    obtain ⟨d, hm⟩ := h
    exact ⟨d, hm, (h' d hm).2⟩
  obtain ⟨ht, hlim, _⟩ := crossover_limits_of_vanishingTrace hR hν hσ ht₁ hbound hex hp
    heff (hasVanishingTrace_of_trace_div_dimension hφ hp htr)
  have hη : Tendsto η atTop (𝓝 0) := cleanCrossover_countRatio_tendsto_zero
    (R := R) (spectra := spectra) (Eventually.of_forall fun _ => rfl) ht hlim hν hσ
  have hscale : Tendsto (fun n => 2 * t n) atTop (𝓝 0) := by simpa using hlim.const_mul 2
  have hmass : Tendsto (fun n => E * η n) atTop (𝓝 0) := by simpa using hη.const_mul E
  have hu : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) / (32 * 7200 ^ 2) := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (32 * 7200 ^ 2))] with n hn
    exact (one_le_div (by norm_num : (0 : ℝ) < 32 * 7200 ^ 2)).mpr hn
  filter_upwards [ht, hp, hbound, heff, eventually_gt_atTop (0:ℕ), hu,
    hscale.eventually_le_const ht₁, hmass.eventually_le_const (half_pos hδ),
    hη.eventually_le_const zero_lt_one] with n ht' hp' hd' he hn hu' hs hmass' hη'
  intro d hmem U hU A hA c K r Z
  obtain ⟨hA₂, hAδ⟩ := max_le_iff.mp hA
  have hA₀ : 0 < A := by linarith
  have hm : 0 < max (t n) (c : ℝ) := lt_max_of_lt_left ht'
  have hr : 0 < r := mul_pos hA₀ hm
  have hsr : 2 * t n ≤ r := mul_le_mul hA₂ (le_max_left ..) ht'.le hA₀.le
  have hd₀ : ∀ i, 0 ≤ d i := fun i => (hd' d hmem i).1
  have hD : (U * diagonal d * Uᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_diagonal_iff.mpr hd₀).mul_mul_conjTranspose_same U
  have hK : K.PosSemidef := observedCovariance_posSemidef_of_nonneg hD c
  have hcount : effectiveDimension K r / n ≤ E * η n + φ * ((c : ℝ) / r) :=
    effectiveDimension_div_le_earlier_count hmem hd₀ U hU c he hE (mul_pos two_pos ht') hs hsr hp'
  have hc : (c : ℝ) / r ≤ 1 / A := by
    apply (div_le_iff₀ hr).mpr
    dsimp only [r]
    rw [← mul_assoc, one_div_mul_cancel hA₀.ne', one_mul]
    exact le_max_right ..
  have hnoise : φ * ((c : ℝ) / r) ≤ δ/2 := by
    refine (mul_le_mul_of_nonneg_left hc hφ.le).trans ?_
    rw [mul_one_div, div_le_iff₀ hA₀, mul_comm]
    exact (div_le_iff₀ (half_pos hδ)).mp hAδ
  have hsmall : effectiveDimension K r / n ≤ δ :=
    hcount.trans ((add_le_add hmass' hnoise).trans_eq (add_halves δ))
  have hcomp := gaussian_covariance_comparison hn hK hr hsmall hu'
  rw [show (n:ℝ) / (32 * 7200 ^ 2) = δ * n by unfold δ; ring] at hcomp
  have hη₀ : 0 ≤ η n := by dsimp [η]; positivity
  have hdim : effectiveDimension K r / n ≤ max E φ * (η n + (c : ℝ) / r) := by
    refine hcount.trans ?_
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) hη₀)
      (mul_le_mul_of_nonneg_right (le_max_right ..) (div_nonneg c.val_nonneg hr.le))
  obtain ⟨hi, hfour⟩ := gaussian_covariance_fourthMoment_count hn hK hr
    (hsmall.trans (by unfold δ; norm_num)) hdim
  refine ⟨hr, hcomp, hi, hfour, hfour.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (add_le_add
    (by nlinarith [mul_nonneg hη₀ (sub_nonneg.mpr hη')]) le_rfl) hL.le

end Papers.arxiv_2612_42617
