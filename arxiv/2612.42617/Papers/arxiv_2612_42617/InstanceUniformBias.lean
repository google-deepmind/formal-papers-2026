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

public import Papers.arxiv_2612_42617.InstanceMeasurementLower
public import Papers.arxiv_2612_42617.InstanceExpectedBias
public import Papers.arxiv_2612_42617.UniformExpectedBias

/-! # Expected prediction bias at the fixed-instance crossover -/

@[expose] public section

open Filter Matrix MeasureTheory Set
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2612_42617

/-- The thresholded filter's expected bias at the actual fixed signal, uniformly
over regularization multipliers in a fixed interval. The constant precedes the
multipliers and all model sequences. The onset may depend on the sequences. -/
theorem gaussian_thresholdBias_instance_band (k : ℕ) {A Ahi b γ E L φ D ν H B t₂ : ℝ}
    (σsq : ℝ≥0) (hσ : 0 < σsq) (hA : 2 ≤ A) (hAhi : A ≤ Ahi) (hb : 0 ≤ b) (hγ : 0 < γ) (hE : 0 ≤ E)
    (hL : 0 ≤ L) (hφ : 0 ≤ φ) (hν : 1 < ν) (hq : ν < (2 * (k + 1) : ℕ)) (hH : 0 ≤ H)
    (ht₂ : 0 < t₂) (hAφ : φ / A < biasComparisonTolerance)
    (hγφ : φ / (1 + γ) ≤ biasComparisonTolerance / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ)
      (θ : (n : ℕ) → Feature (p n)) (c : ℕ → ℝ≥0) (t α : ℕ → ℝ) {ℓ t₁ : ℝ},
      0 < t₁ → (∀ᶠ n in atTop, t n = cleanCrossoverScale n {d n} 1 ν σsq) →
      (∀ᶠ n in atTop, 0 < t n) → Tendsto t atTop (𝓝 0) →
      Tendsto (fun n : ℕ => Real.log ((t n)⁻¹)/n) atTop (𝓝 0) →
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) → (∀ᶠ n in atTop, (p n:ℝ)/n ≤ φ) →
      (∀ᶠ n in atTop, HasEffectiveDimensionBound {d n} E t₁) →
      (∀ᶠ n in atTop, HasScaleRegularity {d n} L t₂) →
      (∀ᶠ n in atTop, ∀ i, 0 ≤ d n i) → (∀ᶠ n in atTop, ∀ i, d n i ≤ D) →
      (∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) ν ℓ H B) →
        (∀ᶠ n in atTop, A ≤ α n ∧ α n ≤ Ahi) →
      ∀ᶠ n in atTop, gaussianThresholdBias n (k+1) (observedCovariance (diagonal (d n)) (c n))
        (α n*max (t n) (c n:ℝ)) (b*c n) (sourceObserved (d n) (c n) 1 (θ n)) ≤
        ENNReal.ofReal (K*(classStructuredRate n {d n} (c n) σsq ν 1 +
          instancePerturbationRate (d n) (θ n) (c n))) := by
  obtain ⟨C, hC, hfin⟩ := gaussian_thresholdBias_instanceRate_band (D := D) (B := B) k σsq
    hσ hA hAhi hb hγ hE hφ hν hq hL hH ht₂
  refine ⟨2*C, by positivity, ?_⟩
  intro p d θ c t α ℓ t₁ ht₁ hdef ht hlim hlog hc hdim heff hscale hd hD hsource hband
  let spectra := fun n => ({d n} : Set (Fin (p n) → ℝ))
  let η := fun n => (classEigenvalueCount (spectra n) (2*t n) : ℝ)/n
  have hν₀ := zero_lt_one.trans hν
  have htol : 0 < biasComparisonTolerance := by norm_num [biasComparisonTolerance]
  have hη : Tendsto η atTop (𝓝 0) := cleanCrossover_countRatio_tendsto_zero hdef ht hlim hν₀ hσ
  have hbudget := ((hη.const_mul E).eventually_le_const (show E*0 <
    biasComparisonTolerance-φ/A by linarith))
  have hr : Tendsto (fun n => Ahi*max (t n) (c n:ℝ)) atTop (𝓝 0) := by
    simpa only [max_self, mul_zero] using (hlim.max hc).const_mul Ahi
  have hhigh := highAffectedDimension_eventually_small spectra hν₀ (show 0 < (σsq:ℝ) from hσ)
    hγ htol hE ht₁ hdef ht hlim 1 zero_lt_one
  have hexp := gaussianComparisonError_eventually_le_structured σsq
    zero_lt_one hν₀.le hdef ht hlim hlog hc
  have hnB : ∀ᶠ n : ℕ in atTop, (32*7200^2:ℝ) ≤ n :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [ht, hdef, hlim.eventually_le_const ht₂, hη.eventually_le_const zero_lt_one,
    hc.eventually_le_const zero_lt_one, hr.eventually_le_const ht₁,
      hr.eventually_le_const zero_lt_one,
    hd, hD, hsource, heff, hscale, hdim, hbudget, hhigh, hexp, hnB, eventually_gt_atTop 0, hband]
    with n htn htnDef ht₂n hηn hcn hrt₁ hr₁ hdn hDn hsn hen hln hpn hbn hcase hex hnB hn hα
  have hlarge : 0 < c n → biasComparisonTolerance <
      effectiveDimension (observedCovariance (diagonal (d n)) (c n)) (γ*c n)/n →
        (c n:ℝ) ≤ t n ∧ ((c n:ℝ)/t n)^2 ≤ (t n)^ν := by
    intro hpos hlarge
    have hgeo := (div_le_div_of_nonneg_right hpn (show 0 ≤ 1+γ by linarith)).trans hγφ
    simpa only [one_mul] using hcase (d n) (mem_singleton _) hdn hen 1 (by simp) (c n) hpos hgeo
      (by simpa using hlarge)
  have hmax : 0 ≤ max (t n) (c n:ℝ) := (le_max_right ..).trans' (c n).val_nonneg
  have hreg := mul_le_mul_of_nonneg_right hα.2 hmax
  have hdiv : φ/α n ≤ φ/A := div_le_div_of_nonneg_left hφ (by linarith) hα.1
  have h := hfin hα.1 hα.2 (d n) (θ n) hdn hDn hsn hln (c n) hcn htn ht₂n htnDef hen
    (hreg.trans hrt₁) (hreg.trans hr₁) hpn hn
    ((one_le_div (by norm_num)).mpr hnB) hηn (by change E*η n+φ/α n ≤ _; linarith) hlarge
  apply h.trans (ENNReal.ofReal_le_ofReal ?_)
  have herror := hex (singleton_nonempty (d n))
  have hW := instancePerturbationRate_nonneg (d n) hdn (θ n) (c n)
  nlinarith only [mul_le_mul_of_nonneg_left herror hC.le, mul_nonneg hC.le hW]

/-- Fixed tuning multiplier specialization of the uniform bias bound. -/
theorem gaussian_thresholdBias_instance_uniform (k : ℕ) {A b γ E L φ D ν H B t₂ : ℝ}
    (σsq : ℝ≥0) (hσ : 0 < σsq) (hA : 2 ≤ A) (hb : 0 ≤ b) (hγ : 0 < γ) (hE : 0 ≤ E)
    (hL : 0 ≤ L) (hφ : 0 ≤ φ) (hν : 1 < ν) (hq : ν < (2 * (k + 1) : ℕ)) (hH : 0 ≤ H)
    (ht₂ : 0 < t₂) (hAφ : φ / A < biasComparisonTolerance)
    (hγφ : φ / (1 + γ) ≤ biasComparisonTolerance / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ)
      (θ : (n : ℕ) → Feature (p n)) (c : ℕ → ℝ≥0) (t : ℕ → ℝ) {ℓ t₁ : ℝ},
      0 < t₁ → (∀ᶠ n in atTop, t n = cleanCrossoverScale n {d n} 1 ν σsq) →
      (∀ᶠ n in atTop, 0 < t n) → Tendsto t atTop (𝓝 0) →
      Tendsto (fun n : ℕ => Real.log ((t n)⁻¹)/n) atTop (𝓝 0) →
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) → (∀ᶠ n in atTop, (p n:ℝ)/n ≤ φ) →
      (∀ᶠ n in atTop, HasEffectiveDimensionBound {d n} E t₁) →
      (∀ᶠ n in atTop, HasScaleRegularity {d n} L t₂) →
      (∀ᶠ n in atTop, ∀ i, 0 ≤ d n i) → (∀ᶠ n in atTop, ∀ i, d n i ≤ D) →
      (∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) ν ℓ H B) →
      ∀ᶠ n in atTop, gaussianThresholdBias n (k+1) (observedCovariance (diagonal (d n)) (c n))
        (A*max (t n) (c n:ℝ)) (b*c n) (sourceObserved (d n) (c n) 1 (θ n)) ≤
        ENNReal.ofReal (K*(classStructuredRate n {d n} (c n) σsq ν 1 +
          instancePerturbationRate (d n) (θ n) (c n))) := by
  obtain ⟨K,hK,h⟩ := gaussian_thresholdBias_instance_band (B:=B) (D:=D) k σsq hσ hA le_rfl hb
    hγ hE hL hφ hν hq hH ht₂ hAφ hγφ
  refine ⟨K,hK,?_⟩
  intro p d θ c t ℓ t₁ ht₁ hdef ht hlim hlog hc hdim heff hscale hd hD hs
  exact h d θ c t (fun _ => A) ht₁ hdef ht hlim hlog hc hdim heff hscale hd hD hs
    (Eventually.of_forall fun _ => ⟨le_rfl,le_rfl⟩)

end Papers.arxiv_2612_42617
