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

public import Papers.arxiv_2612_42617.SourceExpectedBias
public import Papers.arxiv_2612_42617.BiasExceptionalRate

/-! # Uniform expected bias at the class tuning -/

@[expose] public section

open Filter Matrix MeasureTheory
open scoped Topology NNReal ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

/-- One exponentially rare comparison event is negligible against the actual
structured benchmark, uniformly whenever the class at that sample size is nonempty. -/
theorem gaussianComparisonError_eventually_le_structured {dim : ℕ → ℕ}
    {spectra : (n : ℕ) → Set (Fin (dim n) → ℝ)} {c : ℕ → ℝ≥0} {t : ℕ → ℝ}
    (σsq : ℝ≥0) {R ν : ℝ} (hR : 0 < R) (hν : 0 ≤ ν)
    (htdef : ∀ᶠ n in atTop, t n = cleanCrossoverScale n (spectra n) R ν σsq)
    (ht : ∀ᶠ n in atTop, 0 < t n) (hlim : Tendsto t atTop (𝓝 0))
    (hlog : Tendsto (fun n : ℕ => Real.log ((t n)⁻¹) / n) atTop (𝓝 0))
    (hc : Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, (spectra n).Nonempty →
      gaussianComparisonError n ≤ classStructuredRate n (spectra n) (c n) σsq ν R := by
  let δ : ℝ := 1/(32*7200^2)
  let C : ℝ := R^2 / ((1 + ((1:ℝ≥0):ℝ))*(2:ℝ)^(ν+1))
  have hδ : 0<δ := by dsimp [δ]; norm_num
  have hC : 0<C := by dsimp [C]; positivity
  have hsmall := (exceptional_isLittleO_scale hδ ht hlog 0 0 (ν+1)).bound hC
  filter_upwards [ht, htdef, hsmall, hlim.eventually_le_const zero_lt_one,
    hc.eventually_le_const zero_lt_one] with n ht' hdef hsmall' ht1 hc1
  intro hne
  have hlower := classStructuredRate_ge_small_crossover hne (c n) σsq 1
    (show c n ≤ 1 from hc1) hν ht' ht1 hdef
  apply le_trans _ hlower
  simpa only [Real.rpow_zero, one_mul, div_one, Real.norm_of_nonneg (Real.exp_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg ht'.le _), gaussianComparisonError,
    show -δ*(n:ℝ) = -((n:ℝ)/(32*7200^2)) by dsimp [δ]; ring] using hsmall'

/-- Uniform expected prediction bias of the thresholded estimator over all latent
source witnesses and spectra. The constant is chosen before the dimension, design
class, measurement precision and crossover sequences. -/
theorem gaussian_thresholdBias_uniform_band (k : ℕ) {A Ahi b γ E φ D ν R : ℝ} (σsq : ℝ≥0)
    (hσ : 0 < σsq) (hR : 0 < R) (hA : 2 ≤ A) (hAhi : A ≤ Ahi) (hb : 0 ≤ b) (hγ : 0 < γ) (hE : 0 ≤ E)
    (hφ : 0 ≤ φ) (hν : 1 ≤ ν) (hq : ν ≤ 2 * ((k + 1 : ℕ) : ℝ))
    (hAφ : φ / A < biasComparisonTolerance) (hγφ : φ / (1 + γ) ≤ biasComparisonTolerance / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {dim : ℕ → ℕ} (spectra : (n : ℕ) → Set (Fin (dim n) → ℝ))
      (c : ℕ → ℝ≥0) (t α : ℕ → ℝ) {t₁ : ℝ} (_ht₁ : 0 < t₁)
      (_htdef : ∀ᶠ n in atTop, t n = cleanCrossoverScale n (spectra n) R ν σsq)
      (_ht : ∀ᶠ n in atTop, 0 < t n) (_hlim : Tendsto t atTop (𝓝 0))
      (_hlog : Tendsto (fun n : ℕ => Real.log ((t n)⁻¹)/n) atTop (𝓝 0))
      (_hc : Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0))
      (_hDim : ∀ᶠ n in atTop, (dim n : ℝ)/n ≤ φ)
      (_hEff : ∀ᶠ n in atTop, HasEffectiveDimensionBound (spectra n) E t₁) (_hband :
        ∀ᶠ n in atTop, A ≤ α n ∧ α n ≤ Ahi),
      ∀ᶠ n in atTop, ∀ d ∈ spectra n, (∀ i, 0 ≤ d i) → (∀ i, d i ≤ D) →
        ∀ (w : Feature (dim n)), ‖w‖ ≤ R →
          gaussianThresholdBias n (k+1) (observedCovariance (diagonal d) (c n))
            (α n*max (t n) (c n : ℝ)) (b*c n) (sourceObserved d (c n) ν w) ≤
          ENNReal.ofReal (C*(classStructuredRate n (spectra n) (c n) σsq ν R +
            sourcePerturbationRate d (c n) ν R)) := by
  obtain ⟨C, hC, hfinite⟩ := gaussian_thresholdBias_sourceRate_band (Λ := 1) (M := 1) (D := D)
    (R := R) k σsq hσ hA hAhi hb hγ hE hφ zero_le_one zero_le_one hν hq
  refine ⟨2*C+1, by linarith, ?_⟩
  intro dim spectra c t α t₁ ht₁ htdef ht hlim hlog hc hDim hEff hband
  let η (n : ℕ) := (classEigenvalueCount (spectra n) (2*t n) : ℝ)/n
  have hν' : 0 < ν := by linarith
  have hδ : 0 < biasComparisonTolerance := by norm_num [biasComparisonTolerance]
  have hη : Tendsto η atTop (𝓝 0) :=
    cleanCrossover_countRatio_tendsto_zero htdef ht hlim hν' hσ
  have hscaled : Tendsto (fun n => E*η n) atTop (𝓝 0) := by simpa using hη.const_mul E
  have hreg : Tendsto (fun n => Ahi*max (t n) (c n:ℝ)) atTop (𝓝 0) := by
    simpa only [max_self, mul_zero] using (hlim.max hc).const_mul Ahi
  have hhigh := highAffectedDimension_eventually_small spectra hν' (show 0<(σsq:ℝ) from hσ)
    hγ hδ hE ht₁ htdef ht hlim 1 zero_lt_one
  have hexp := gaussianComparisonError_eventually_le_structured σsq hR hν'.le htdef ht hlim hlog hc
  have hnB : ∀ᶠ n : ℕ in atTop, (32*7200^2:ℝ) ≤ n :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [htdef, ht, hDim, hEff, eventually_gt_atTop 0, hnB,
    hc.eventually_le_const zero_lt_one, hreg.eventually_le_const ht₁,
      hreg.eventually_le_const zero_lt_one,
    hη.eventually_le_const zero_lt_one, hscaled.eventually_le_const (sub_pos.mpr hAφ),
      hhigh, hexp, hband]
    with n hdef ht' hp heff hn hnB hc1 hr₁ hcap hη₁ hbudget hhigh hexp hα
  intro d hmem hd hD w hw
  have hconf : 1 ≤ (n:ℝ)/(32*7200^2) := (one_le_div (by norm_num)).mpr hnB
  have hcase : 0 < c n → biasComparisonTolerance <
      effectiveDimension (observedCovariance (diagonal d) (c n)) (γ*c n)/n →
      ((c n:ℝ) ≤ t n ∧ ((c n:ℝ)/t n)^2 ≤ (t n)^ν) := by
    intro hc' hlarge
    have hgeo := (div_le_div_of_nonneg_right hp (show 0≤1+γ by linarith)).trans hγφ
    simpa only [one_mul] using hhigh d hmem hd heff 1 (by simp)
      (c n) hc' hgeo (by simpa using hlarge)
  have hbudget' : E*η n + φ/A ≤ biasComparisonTolerance := by linarith
  have hr := mul_le_mul_of_nonneg_right hα.2 ((c n).val_nonneg.trans (le_max_right (t n) (c n:ℝ)))
  have hbu := (add_le_add_right (div_le_div_of_nonneg_left hφ (by linarith : 0 < A) hα.1)
    (E*η n)).trans hbudget'
  have h := hfinite hα.1 hα.2 hmem hd hD (c n) hc1 ht' hdef heff (hr.trans hr₁) (hr.trans hcap)
    hp hn hconf hη₁ hbu hcase w hw
  apply h.trans (ENNReal.ofReal_le_ofReal ?_)
  let S := classStructuredRate n (spectra n) (c n) σsq ν R
  let P := sourcePerturbationRate d (c n) ν R
  have hP : 0 ≤ P := by dsimp [P, sourcePerturbationRate]; positivity
  have hS : 0 ≤ S := classStructuredRate_nonneg ⟨d,hmem⟩ (c n) σsq ν R
  have he : gaussianComparisonError n ≤ S := hexp ⟨d, hmem⟩
  change C*(S+P+gaussianComparisonError n) ≤ (2*C+1)*(S+P)
  nlinarith only [mul_le_mul_of_nonneg_left he hC, mul_nonneg hC hP, hS, hP]

/-- Uniform expected source bias at a fixed multiplier. -/
theorem gaussian_thresholdBias_uniform (k : ℕ) {A b γ E φ D ν R : ℝ} (σsq : ℝ≥0)
    (hσ : 0 < σsq) (hR : 0 < R) (hA : 2 ≤ A) (hb : 0 ≤ b) (hγ : 0 < γ) (hE : 0 ≤ E)
    (hφ : 0 ≤ φ) (hν : 1 ≤ ν) (hq : ν ≤ 2 * ((k + 1 : ℕ) : ℝ))
    (hAφ : φ / A < biasComparisonTolerance) (hγφ : φ / (1 + γ) ≤ biasComparisonTolerance / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {dim : ℕ → ℕ} (spectra : (n : ℕ) → Set (Fin (dim n) → ℝ))
      (c : ℕ → ℝ≥0) (t : ℕ → ℝ) {t₁ : ℝ} (_ht₁ : 0 < t₁)
      (_htdef : ∀ᶠ n in atTop, t n = cleanCrossoverScale n (spectra n) R ν σsq)
      (_ht : ∀ᶠ n in atTop, 0 < t n) (_hlim : Tendsto t atTop (𝓝 0))
      (_hlog : Tendsto (fun n : ℕ => Real.log ((t n)⁻¹)/n) atTop (𝓝 0))
      (_hc : Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0))
      (_hDim : ∀ᶠ n in atTop, (dim n : ℝ)/n ≤ φ)
      (_hEff : ∀ᶠ n in atTop, HasEffectiveDimensionBound (spectra n) E t₁),
      ∀ᶠ n in atTop, ∀ d ∈ spectra n, (∀ i, 0 ≤ d i) → (∀ i, d i ≤ D) →
        ∀ (w : Feature (dim n)), ‖w‖ ≤ R →
          gaussianThresholdBias n (k+1) (observedCovariance (diagonal d) (c n))
            (A*max (t n) (c n : ℝ)) (b*c n) (sourceObserved d (c n) ν w) ≤
          ENNReal.ofReal (C*(classStructuredRate n (spectra n) (c n) σsq ν R +
            sourcePerturbationRate d (c n) ν R)) := by
  obtain ⟨C,hC,h⟩ := gaussian_thresholdBias_uniform_band (D:=D) k σsq hσ hR
    hA le_rfl hb hγ hE hφ hν hq hAφ hγφ
  refine ⟨C,hC,?_⟩
  intro dim spectra c t t₁ ht₁ htdef ht hlim hlog hc hDim hEff
  exact h spectra c t (fun _ => A) ht₁ htdef ht hlim hlog hc hDim hEff
    (Eventually.of_forall fun _ => ⟨le_rfl,le_rfl⟩)

end Papers.arxiv_2612_42617
