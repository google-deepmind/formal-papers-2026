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

public import Papers.arxiv_2612_42617.SourceBiasBounds
public import Papers.arxiv_2612_42617.GaussianEffectiveRank
public import Papers.arxiv_2612_42617.GoodEventBias

/-! # The two affected-dimension regimes for hard thresholding -/

@[expose] public section

open Matrix MeasureTheory Filter
open scoped NNReal ENNReal MatrixOrder Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- At the cutoff comparison scale, the isotropic contribution per coordinate
is bounded by 1/(1+γ). This retains the denominator needed in the paper. -/
theorem effectiveDimension_at_noiseScale_le (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (U : Covariance p) (hU : U * Uᵀ = 1) {c : ℝ≥0} (hc : 0 < c) {γ : ℝ} (hγ : 0 < γ) :
    effectiveDimension (observedCovariance (U * diagonal d * Uᵀ) c) (γ*c) ≤
      (p : ℝ)/(1+γ) + effectiveDimension (diagonal d) (γ*c) := by
  have hc' : 0 < (c:ℝ) := hc
  have hr : 0 < γ*(c:ℝ) := mul_pos hγ hc'
  rw [effectiveDimension_observed_oriented d hd U hU c hr,
    effectiveDimension_eq_trace_whitened (posSemidef_diagonal_iff.mpr hd) hr,
    trace_whitenedPopulation_diagonal d hd hr]
  calc _ ≤ ∑ i, (1/(1+γ) + d i/(d i+γ*c)) := by
         apply Finset.sum_le_sum
         intro i _
         have hden : 0 < (c:ℝ)+d i+γ*c := by linarith [hd i]
         have hfirst : (c:ℝ) / (c+d i+γ*c) ≤ 1/(1+γ) := by
           rw [div_le_div_iff₀ hden (by linarith)]
           linarith [hd i]
         have hsecond : d i / ((c:ℝ)+d i+γ*c) ≤ d i/(d i+γ*c) :=
           div_le_div_of_nonneg_left (hd i) (by linarith [hd i]) (by linarith)
         rw [add_div]; exact add_le_add hfirst hsecond
       _ = _ := by simp [Finset.sum_add_distrib, div_eq_mul_inv]

/-- Compare the clean effective dimension at two positive scales without any
ordering of the scales and without assuming spectral continuity. -/
theorem scaled_effectiveDimension_compare (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    a * effectiveDimension (diagonal d) a ≤ (a+s) * effectiveDimension (diagonal d) s := by
  rw [effectiveDimension_eq_trace_whitened (posSemidef_diagonal_iff.mpr hd) ha,
    effectiveDimension_eq_trace_whitened (posSemidef_diagonal_iff.mpr hd) hs,
    trace_whitenedPopulation_diagonal d hd ha, trace_whitenedPopulation_diagonal d hd hs,
    Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by linarith [hd i]) (by linarith [hd i])]
  nlinarith [mul_nonneg (sq_nonneg (d i)) hs.le, mul_nonneg (sq_nonneg a) (hd i)]

/-- A large observed effective dimension forces c/t to be of order η, where
η is the normalized class count at 2t. Only the clean spectral assumption at
2t is used. The bound is uniform in the orientation and in c>0. -/
theorem highAffectedDimension_ratio_le {spectra : Set (Fin p → ℝ)} {d : Fin p → ℝ}
    (hmem : d ∈ spectra) (hd : ∀ i, 0 ≤ d i) (U : Covariance p) (hU : U * Uᵀ = 1)
    {c : ℝ≥0} (hc : 0 < c) {γ δ t E t₁ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (ht : 0 < t)
    (hn : 0 < n) (hE : 0 ≤ E) (heff : HasEffectiveDimensionBound spectra E t₁) (ht₁ : 2 * t ≤ t₁)
    (hφ : (p : ℝ) / n / (1 + γ) ≤ δ / 2)
    (hη : E * ((classEigenvalueCount spectra (2 * t) : ℝ) / n) ≤ δ / 4)
    (hhigh : δ < effectiveDimension (observedCovariance (U * diagonal d * Uᵀ) c) (γ * c) / n) :
    (c:ℝ)/t ≤ (8*E/(γ*δ)) * ((classEigenvalueCount spectra (2*t) : ℝ)/n) := by
  let a := γ*(c:ℝ)
  let η := (classEigenvalueCount spectra (2*t):ℝ)/n
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have ha : 0<a := mul_pos hγ (show 0<(c:ℝ) from hc)
  have hsplit := div_le_div_of_nonneg_right (effectiveDimension_at_noiseScale_le
    d hd U hU hc hγ) hn'.le
  rw [add_div, div_right_comm (p:ℝ) (1+γ)] at hsplit
  have hh : δ/2 ≤ effectiveDimension (diagonal d) a / n := by linarith
  have hsmall : effectiveDimension (diagonal d) (2*t) / n ≤ E*η := by
    dsimp [η]; rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hn'.le
    exact (heff d hmem _ (by linarith) ht₁).trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast eigenvalueCountAt_le_class hmem (2*t)) hE)
  have hcomp := div_le_div_of_nonneg_right (scaled_effectiveDimension_compare d hd ha
    (s := 2*t) (by linarith)) hn'.le
  rw [mul_div_assoc, mul_div_assoc] at hcomp
  have h₁ : a*(δ/2) ≤ (a+2*t)*(E*η) := (mul_le_mul_of_nonneg_left hh ha.le).trans
    (hcomp.trans (mul_le_mul_of_nonneg_left hsmall (by linarith)))
  have h₂ : a*δ/4 ≤ 2*t*(E*η) := by
    have hh' : a*(E*η) ≤ a*(δ/4) := mul_le_mul_of_nonneg_left hη ha.le
    linarith [show (a+2*t)*(E*η)=a*(E*η)+2*t*(E*η) by ring]
  change (c:ℝ)/t ≤ (8*E/(γ*δ))*η
  rw [div_le_iff₀ ht, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hγ hδ)]
  dsimp [a] at h₂
  linarith only [h₂]

/-- In the small-Ψ regime, the Gaussian design satisfies the comparison event
at γc with the same universal covariance constant as at the main scale. -/
theorem lowAffectedDimension_badEvent_le {K : Covariance p} (hK : K.PosSemidef)
    {c : ℝ≥0} (hc : 0 < c) {γ : ℝ} (hγ : 0 < γ) (hn : 0 < n)
    (hu : 1 ≤ (n : ℝ) / (32 * 7200 ^ 2))
    (hsmall : effectiveDimension K (γ * c) / n ≤ 1 / (32 * 7200 ^ 2)) :
    gaussianRows n K {X | 1/2 < ‖regularizedDeviation K (γ*c) X‖} ≤
      ENNReal.ofReal (Real.exp (-((n:ℝ)/(32*7200^2)))) :=
  covariance_badEvent_le (regularizedDeviation_tail_of_effectiveRank gaussianEffectiveRankTail
    (by norm_num) hn hK (mul_pos hγ (show 0<(c:ℝ) from hc))) (by norm_num) hn hsmall hu

/-- Uniform version of the paper's high-Ψ implication. The quantifier over spectra,
orientations and positive measurement levels is inside the eventual statement,
so the conclusion also applies when an instance switches regimes with n. -/
theorem highAffectedDimension_eventually_small {dim : ℕ → ℕ}
    (spectra : (n : ℕ) → Set (Fin (dim n) → ℝ)) {t : ℕ → ℝ}
    {R ν σsq γ δ E t₁ : ℝ} (hν : 0 < ν) (hσ : 0 < σsq) (hγ : 0 < γ) (hδ : 0 < δ)
    (hE : 0 ≤ E) (ht₁ : 0 < t₁)
    (htdef : ∀ᶠ n in atTop, t n = cleanCrossoverScale n (spectra n) R ν σsq)
    (ht : ∀ᶠ n in atTop, 0 < t n) (hlim : Tendsto t atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ d ∈ spectra n, (∀ i, 0≤d i) →
      HasEffectiveDimensionBound (spectra n) E t₁ →
      ∀ (U : Covariance (dim n)), U*Uᵀ=1 → ∀ (c : ℝ≥0), 0<c →
      (dim n : ℝ)/n/(1+γ) ≤ δ/2 →
      δ < effectiveDimension (observedCovariance (U*diagonal d*Uᵀ) c) (γ*c) / n →
      (c:ℝ) ≤ t n ∧ ((c:ℝ) / t n)^2 ≤ ε * (t n)^ν := by
  let κ := R^2 * (2:ℝ)^ν / σsq
  let C := (8*E/(γ*δ))*κ
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let η n := (classEigenvalueCount (spectra n) (2*t n):ℝ)/n
  have hη : Tendsto η atTop (𝓝 0) :=
    cleanCrossover_countRatio_tendsto_zero htdef ht hlim hν hσ
  have h₁ : Tendsto (fun n => 2*t n) atTop (𝓝 0) := by simpa using hlim.const_mul 2
  have h₂ : Tendsto (fun n => E * η n) atTop (𝓝 0) := by simpa using hη.const_mul E
  have hrpow := hlim.rpow_const_nhds_zero hν
  have h₃ : Tendsto (fun n => C*(t n)^ν) atTop (𝓝 0) := by simpa using hrpow.const_mul C
  have h₄ : Tendsto (fun n => C^2*(t n)^ν) atTop (𝓝 0) := by simpa using hrpow.const_mul (C^2)
  filter_upwards [htdef, ht, eventually_gt_atTop 0, h₁.eventually_le_const ht₁,
    h₂.eventually_le_const (show 0<δ/4 by linarith), h₃.eventually_le_const zero_lt_one,
    h₄.eventually_le_const hε] with n hdef ht' hn h₁n h₂n h₃n h₄n
  intro d hmem hd hEff U hU c hc hφ hhigh
  have hratio := highAffectedDimension_ratio_le hmem hd U hU hc hγ
    hδ ht' hn hE hEff h₁n hφ h₂n hhigh
  have hηt : η n ≤ κ * (t n)^ν := (cleanCrossover_countRatio_lt hdef ht' hσ).le
  have hct : (c:ℝ)/t n ≤ C*(t n)^ν := hratio.trans (by
    dsimp only [C]; rw [mul_assoc]; gcongr)
  have hpow : 0≤(t n)^ν := Real.rpow_nonneg ht'.le _
  refine ⟨(div_le_one ht').mp (hct.trans h₃n), ?_⟩
  calc ((c:ℝ)/t n)^2 ≤ (C*(t n)^ν)^2 := by gcongr
       _ = (C^2*(t n)^ν)*(t n)^ν := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right h₄n hpow

/-- The full scalar cutoff envelope of the thresholded estimator on the
high-Ψ branch is bounded by the structured class rate. The two scale
premises follow uniformly from the preceding theorem with ε=1. -/
theorem highAffectedDimension_cutoffBudget_le_structured {spectra : Set (Fin p → ℝ)}
    {d : Fin p → ℝ} (hmem : d ∈ spectra) (hd : ∀ i, 0 ≤ d i) {D : ℝ} (hD : ∀ i, d i ≤ D)
    (K : Covariance p) (q : ℕ) {b A t ν R : ℝ} (hb : 0 ≤ b) (hA : 0 < A)
    (c σsq : ℝ≥0) (w : Feature p) (hw : ‖w‖ ≤ R) (hν : 1 ≤ ν) (ht : 0 < t)
    (htdef : t = cleanCrossoverScale n spectra R ν σsq) (hct : (c : ℝ) ≤ t)
    (hratio : ((c : ℝ) / t) ^ 2 ≤ t ^ ν) :
    ‖K‖ * (min 1 ((q:ℝ) * ((b*c) / (A*max t (c:ℝ)))) * ‖sourceObserved d c ν w‖)^2 ≤
      (‖K‖ * ((q:ℝ)*b/A)^2 * (max 0 D)^(ν-1) * (2*(2:ℝ)^(ν+1))) *
        classStructuredRate n spectra c σsq ν R := by
  let β := sourceObserved d c ν w
  let a := (q:ℝ)*b/A
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hcoef : (q:ℝ) * ((b*c)/(A * max t (c:ℝ))) = a*((c:ℝ)/t) := by
    rw [max_eq_left hct]
    dsimp [a]; ring
  rw [hcoef]
  have hnorm := sourceObserved_norm_sq_le d hd hD c.val_nonneg hν w hw
  have hsrc := crossover_clean_le_classStructuredRate ⟨d,hmem⟩ c σsq
    (show 0≤ν by linarith) ht htdef hct
  have hmin₀ : 0 ≤ min 1 (a*((c:ℝ)/t)) := le_min zero_le_one (by positivity)
  have hmin : (min 1 (a*((c:ℝ)/t)))^2 ≤ a^2*((c:ℝ)/t)^2 := by
    rw [← mul_pow]; gcongr; exact min_le_right ..
  change ‖K‖ * (min 1 (a*((c:ℝ)/t))*‖β‖)^2 ≤ _
  rw [mul_pow]
  calc
    _ ≤ ‖K‖ * ((a^2*t^ν)*((max 0 D)^(ν-1)*R^2)) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply mul_le_mul (hmin.trans (mul_le_mul_of_nonneg_left hratio (sq_nonneg _))) hnorm
        (sq_nonneg _) (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht.le _))
    _ = (‖K‖ * a^2 * (max 0 D)^(ν-1))*(R^2*t^ν) := by ring
    _ ≤ _ := by
      dsimp only [a]
      rw [mul_assoc (‖K‖ * _^2 * _^_)]
      apply mul_le_mul_of_nonneg_left hsrc
      exact mul_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))
        (Real.rpow_nonneg (le_max_left ..) _)

end Papers.arxiv_2612_42617
