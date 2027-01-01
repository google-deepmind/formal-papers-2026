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

public import Papers.arxiv_2612_42617.LatentComplexity
public import Papers.arxiv_2612_42617.EffectiveDimensionOptimality
public import Papers.arxiv_2612_42617.AllSpectralOptimality

/-! # Main rates under latent complexity and effective dimension regularity -/

@[expose] public section

open Filter Matrix MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2612_42617

/-- Theorem 4.2 with the clean crossover defined by the spectrum class. -/
theorem thresholdTikhonov_minimax_matching_rate_of_vanishingTrace (k : ℕ)
    {A b E φlo φhi dMax ν R : ℝ} (σsq : ℝ≥0) (hσ : 0 < σsq) (hR : 0 < R)
    (hν : 1 ≤ ν) (hD : 0 ≤ dMax) (hφlo : 0 < φlo) (hφ : φlo ≤ φhi)
    (hE : 0 ≤ E) (hA : 2 ≤ A) (hAφ : φhi / A < biasComparisonTolerance)
    (hb : 2 * (2 + Real.sqrt φhi) ^ 2 < b) (hq : ν ≤ 2 * ((k + 1 : ℕ) : ℝ)) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ {dim : ℕ → ℕ} (spectra : (n : ℕ) → Set (Fin (dim n) → ℝ))
      (c : ℕ → ℝ≥0),
      let t := fun n => cleanCrossoverScale n (spectra n) R ν σsq
      (∀ᶠ n in atTop, ∀ d ∈ spectra n, ∀ i, 0 ≤ d i ∧ d i ≤ dMax) →
      (∀ᶠ n in atTop, φlo ≤ (dim n : ℝ) / n ∧ (dim n : ℝ) / n ≤ φhi) →
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) →
      (∃ t₁ > 0, ∀ᶠ n in atTop, HasEffectiveDimensionBound (spectra n) E t₁) →
      (∀ᶠ n in atTop, ∃ d ∈ spectra n, ∃ i, 0 < d i) →
      HasVanishingTrace spectra →
      ∀ᶠ n in atTop,
        let rate := classMatchingRate n (spectra n) (c n) σsq ν R
        let risk := minimaxLearningRisk n (spectra n) ν R (c n) σsq
        let f := thresholdTikhonov (k+1) (A * max (t n) (c n : ℝ)) (b * c n)
        let worst := worstLearningRisk (n := n) (spectra n) ν R (c n) σsq (spectralEstimator f)
        ENNReal.ofReal m * rate ≤ risk ∧ risk ≤ worst ∧ worst ≤ ENNReal.ofReal M * rate := by
  obtain ⟨m,M,hm,hM,h⟩ := thresholdTikhonov_minimax_matching_rate_of_effectiveDimension
    k σsq hσ hR hν hD hφlo hφ hE hA hAφ hb hq
  refine ⟨m,M,hm,hM,?_⟩
  intro dim spectra c t hd haspect hc heff hnz htr
  obtain ⟨s,hs,he⟩ := heff
  obtain ⟨ht,hlim,hlog⟩ := crossover_limits_of_vanishingTrace hR (zero_lt_one.trans_le hν)
    (show (0:ℝ) < σsq by exact_mod_cast hσ) hs hd hnz (haspect.mono fun _ hp => hp.2) he htr
  exact h spectra c t hd haspect hc ⟨s,hs,he⟩ (Eventually.of_forall fun _ => rfl) ht hlim hlog

/-- Theorem 4.3 for all deterministic measurable spectral filters. -/
theorem allSpectralInstanceOptimality_of_vanishingTrace (k : ℕ) (σsq : ℝ≥0)
    {φlo φhi ℓ H B D E ν t₁ b : ℝ}
    (hφ : 0 < φlo) (hφs : φlo ≤ φhi) (hℓ : 0 < ℓ) (hH : 0 ≤ H)
    (hσ : 0 < σsq) (hE : 0 ≤ E) (ht₁ : 0 < t₁)
    (hν : 1 < ν) (hq : ν < (2 * (k + 1) : ℕ)) (hb : 2 * (2 + Real.sqrt φhi) ^ 2 < b) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ K₁ : ℝ, 0 < K₁ ∧ ∃ K₂ : ℝ, 0 < K₂ ∧
      ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ)
        (θ : (n : ℕ) → Feature (p n)) (c : ℕ → ℝ≥0),
      let t := fun n => cleanCrossoverScale n {d n} 1 ν σsq
      (∀ᶠ n in atTop, ∀ i, 0 ≤ d n i) → (∀ᶠ n in atTop, ∀ i, d n i ≤ D) →
      (∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) ν ℓ H B) →
      (∀ᶠ n in atTop, HasEffectiveDimensionBound {d n} E t₁) →
      (∀ᶠ n in atTop, ∃ i, 0 < d n i) →
      Tendsto (fun n => (∑ i, d n i) / (n : ℝ)) atTop (𝓝 0) →
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) →
      (∀ᶠ n in atTop, φlo ≤ (p n : ℝ)/n ∧ (p n : ℝ)/n ≤ φhi) →
      ∀ᶠ n in atTop, ∀ U : Covariance (p n), U*Uᵀ = 1 →
        ∀ μ : Measure (LatentTraining n (p n)), AdmissibleTraining μ
          (U*diagonal (d n)*Uᵀ) (c n) σsq →
          let θ' := rotateFeature U (θ n)
          let f := thresholdTikhonov (k+1) (A*max (t n) (c n : ℝ)) (b*c n)
          let rate := classStructuredRate n {d n} (c n) σsq ν 1 +
            instancePerturbationRate (d n) (θ n) (c n)
          let oracle := allSpectralInstanceRisk μ (U*diagonal (d n)*Uᵀ) θ' (c n)
          let estimatorRisk := modelLearningRisk (observedTrainingLaw μ θ') (U*diagonal (d n)*Uᵀ)
            (c n) θ' (spectralEstimator f)
          ENNReal.ofReal (K₁*rate) ≤ oracle ∧ oracle ≤ estimatorRisk ∧
            estimatorRisk ≤ ENNReal.ofReal (K₂*rate) := by
  obtain ⟨A₀,hA₀,h⟩ := allSpectralInstanceOptimality_of_effectiveDimension (B:=B) (D:=D)
    k σsq hφ hφs hℓ hH hσ hE ht₁ hν hq hb
  refine ⟨A₀,hA₀,?_⟩
  intro A hA
  obtain ⟨m,hm,M,hM,hf⟩ := h A hA
  refine ⟨m,hm,M,hM,?_⟩
  intro p d θ c t hd hD hsource heff hnz htr hc haspect
  have hd' : ∀ᶠ n in atTop, ∀ a ∈ ({d n} : Set (Fin (p n) → ℝ)), ∀ i, 0 ≤ a i ∧ a i ≤ D := by
    filter_upwards [hd,hD] with n h₁ h₂ a ha i
    rw [Set.mem_singleton_iff.mp ha]
    exact ⟨h₁ i,h₂ i⟩
  have htr' : HasVanishingTrace (fun n => {d n}) := by
    intro ε hε
    filter_upwards [htr.eventually (gt_mem_nhds hε)] with n hl a ha
    rw [Set.mem_singleton_iff.mp ha]
    exact le_of_lt hl
  obtain ⟨ht,hlim,hlog⟩ := crossover_limits_of_vanishingTrace zero_lt_one (zero_lt_one.trans hν)
    (show (0:ℝ) < σsq by exact_mod_cast hσ) ht₁ hd'
    (hnz.mono fun n hi => ⟨d n,Set.mem_singleton _,hi⟩)
    (haspect.mono fun _ hp => hp.2) heff htr'
  exact hf d θ c hd hD hsource heff ht hlim hlog hc haspect

end Papers.arxiv_2612_42617
