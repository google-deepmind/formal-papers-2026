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

public import Papers.arxiv_2612_42617.ScaleRegularMinimax
public import Papers.arxiv_2612_42617.InstanceOptimality
public import Papers.arxiv_2612_42617.PolynomialRegularity

/-! # Optimal rates under effective dimension regularity

The eigenvalue count at smaller scales is controlled on the same interval
with twice the effective dimension constant. The main theorems therefore
require only the effective dimension and crossover hypotheses from the paper. -/

@[expose] public section

open Filter Matrix MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2612_42617

/-- Theorem 4.2, uniform over spectra and with a sequence-dependent starting sample size. -/
theorem thresholdTikhonov_minimax_matching_rate_of_effectiveDimension (k : ℕ)
    {A b E φlo φhi dMax ν R : ℝ} (σsq : ℝ≥0) (hσ : 0 < σsq) (hR : 0 < R)
    (hν : 1 ≤ ν) (hD : 0 ≤ dMax) (hφlo : 0 < φlo) (hφ : φlo ≤ φhi)
    (hE : 0 ≤ E) (hA : 2 ≤ A) (hAφ : φhi / A < biasComparisonTolerance)
    (hb : 2 * (2 + Real.sqrt φhi) ^ 2 < b) (hq : ν ≤ 2 * ((k + 1 : ℕ) : ℝ)) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ {dim : ℕ → ℕ} (spectra : (n : ℕ) → Set (Fin (dim n) → ℝ))
      (c : ℕ → ℝ≥0) (t : ℕ → ℝ),
      (∀ᶠ n in atTop, ∀ d ∈ spectra n, ∀ i, 0 ≤ d i ∧ d i ≤ dMax) →
      (∀ᶠ n in atTop, φlo ≤ (dim n : ℝ) / n ∧ (dim n : ℝ) / n ≤ φhi) →
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) →
      (∃ t₁ > 0, ∀ᶠ n in atTop, HasEffectiveDimensionBound (spectra n) E t₁) →
      (∀ᶠ n in atTop, t n = cleanCrossoverScale n (spectra n) R ν σsq) →
      (∀ᶠ n in atTop, 0 < t n) → Tendsto t atTop (𝓝 0) →
      Tendsto (fun n : ℕ => Real.log ((t n)⁻¹) / n) atTop (𝓝 0) →
      ∀ᶠ n in atTop,
        let rate := classMatchingRate n (spectra n) (c n) σsq ν R
        let risk := minimaxLearningRisk n (spectra n) ν R (c n) σsq
        let f := thresholdTikhonov (k+1) (A * max (t n) (c n : ℝ)) (b * c n)
        let worst := worstLearningRisk (n := n) (spectra n) ν R (c n) σsq (spectralEstimator f)
        ENNReal.ofReal m * rate ≤ risk ∧ risk ≤ worst ∧ worst ≤ ENNReal.ofReal M * rate := by
  obtain ⟨m, M, hm, hM, hmatch⟩ := thresholdTikhonov_minimax_matching_rate_of_scaleRegularity
    k σsq hσ hR hν hD hφlo hφ hE (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hE) hA hAφ hb hq
  refine ⟨m, M, hm, hM, ?_⟩
  intro dim spectra c t hd haspect hc heff hcross ht hlim hlog
  apply hmatch spectra c t hd haspect hc heff _ hcross ht hlim hlog
  obtain ⟨s, hs, hreg⟩ := heff
  refine ⟨s, hs, ?_⟩
  filter_upwards [hd, hreg] with n hbound he
  exact scaleRegularity_of_effectiveDimension (fun d hm i => (hbound d hm i).1) he

/-- Theorem 4.3 on a fixed effective dimension interval, for every admissible
signal, orientation and response law. -/
theorem spectralInstanceOptimality_of_effectiveDimension (k : ℕ) (M σsq :
    ℝ≥0) {φ lo hi ℓ H B D E ν t₁ b : ℝ}
    (hφ : 0 < φ) (hlohi : lo < hi) (hlo : (1 - Real.sqrt φ) ^ 2 < lo)
    (hhi : hi < (1 + Real.sqrt φ) ^ 2) (hℓ : 0 < ℓ) (hH : 0 ≤ H)
    (hσ : 0 < σsq) (hE : 0 ≤ E) (ht₁ : 0 < t₁)
    (hν : 1 < ν) (hq : ν < (2 * (k + 1) : ℕ)) (hb : 2 * (2 + Real.sqrt φ) ^ 2 < b) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ K₁ : ℝ, 0 < K₁ ∧ ∃ K₂ : ℝ, 0 < K₂ ∧
      ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ)
        (θ : (n : ℕ) → Feature (p n)) (c : ℕ → ℝ≥0),
      let t := fun n => cleanCrossoverScale n {d n} 1 ν σsq
      (∀ᶠ n in atTop, ∀ i, 0 ≤ d n i) → (∀ᶠ n in atTop, ∀ i, d n i ≤ D) →
      (∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) ν ℓ H B) →
      (∀ᶠ n in atTop, HasEffectiveDimensionBound {d n} E t₁) →
      (∀ᶠ n in atTop, 0 < t n) → Tendsto t atTop (𝓝 0) →
      Tendsto (fun n : ℕ => Real.log ((t n)⁻¹)/n) atTop (𝓝 0) →
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) →
      Tendsto (fun n : ℕ => (p n : ℝ)/n) atTop (𝓝 φ) →
      ∀ᶠ n in atTop, ∀ U : Covariance (p n), U*Uᵀ = 1 →
        ∀ μ : Measure (LatentTraining n (p n)), AdmissibleTraining μ
          (U*diagonal (d n)*Uᵀ) (c n) σsq →
          let θ' := rotateFeature U (θ n)
          let f := thresholdTikhonov (k+1) (A*max (t n) (c n : ℝ)) (b*c n)
          let rate := classStructuredRate n {d n} (c n) σsq ν 1 +
            instancePerturbationRate (d n) (θ n) (c n)
          let oracle := instanceSpectralRisk μ (U*diagonal (d n)*Uᵀ) θ' (c n) M lo hi
          let estimatorRisk := modelLearningRisk (observedTrainingLaw μ θ') (U*diagonal (d n)*Uᵀ)
            (c n) θ' (spectralEstimator f)
          f ∈ locallyRegularSpectralClass lo hi M (c n) ∧
            ENNReal.ofReal (K₁*rate) ≤ oracle ∧ oracle ≤ estimatorRisk ∧
              estimatorRisk ≤ ENNReal.ofReal (K₂*rate) := by
  obtain ⟨A₀, hA₀, hrate⟩ := spectralInstanceOptimality (B := B) (D := D)
    k M σsq hφ hlohi hlo hhi hℓ hH hσ hE (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hE)
    ht₁ hν hq hb
  refine ⟨A₀, hA₀, ?_⟩
  intro A hA
  obtain ⟨K₁, hK₁, K₂, hK₂, hboth⟩ := hrate A hA
  refine ⟨K₁, hK₁, K₂, hK₂, ?_⟩
  intro p d θ c t hd hD hs heff ht hlim hlog hc haspect
  apply hboth d θ c ht₁ hd hD hs heff _ ht hlim hlog hc haspect
  filter_upwards [hd, heff] with n hn he
  apply scaleRegularity_of_effectiveDimension _ he
  simpa only [Set.mem_singleton_iff, forall_eq] using hn

end Papers.arxiv_2612_42617
