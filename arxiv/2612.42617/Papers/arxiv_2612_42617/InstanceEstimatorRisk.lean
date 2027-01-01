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

public import Papers.arxiv_2612_42617.InstanceUniformBias
import Papers.arxiv_2612_42617.InstanceMeasurementLower
public import Papers.arxiv_2612_42617.SpectralUpperRate

/-! # Learning risk of thresholded iterated Tikhonov at a fixed signal -/

@[expose] public section

open Filter Matrix MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2612_42617

/-- The learning risk at the specified signal, in any orientation and for every
admissible law, uniformly over regularization multipliers in a fixed interval.
The comparison constant precedes the multipliers and all model sequences. -/
theorem gaussian_orientedInstanceLearningRate_band (k : ℕ) {A Ahi b γ E L φ D ν H B t₂ : ℝ}
    (σsq : ℝ≥0) (hσ : 0 < σsq) (hA : 2 ≤ A) (hAhi : A ≤ Ahi) (hb : 2 *
      (2 + Real.sqrt φ) ^ 2 < b) (hγ : 0 < γ)
    (hE : 0 ≤ E) (hL : 0 ≤ L) (hφ : 0 ≤ φ) (hν : 1 < ν) (hq : ν < (2 * (k + 1) : ℕ))
    (hH : 0 ≤ H) (ht₂ : 0 < t₂) (hAφ : φ / A < biasComparisonTolerance)
    (hγφ : φ / (1 + γ) ≤ biasComparisonTolerance / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ)
      (θ : (n : ℕ) → Feature (p n)) (c : ℕ → ℝ≥0) (t α : ℕ → ℝ) {ℓ t₁ : ℝ},
      0 < t₁ → (∀ᶠ n in atTop, t n = cleanCrossoverScale n {d n} 1 ν σsq) →
      (∀ᶠ n in atTop, 0 < t n) → Tendsto t atTop (𝓝 0) →
      Tendsto (fun n : ℕ => Real.log ((t n)⁻¹)/n) atTop (𝓝 0) →
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) → (∀ᶠ n in atTop, (p n : ℝ)/n ≤ φ) →
      (∀ᶠ n in atTop, HasEffectiveDimensionBound {d n} E t₁) →
      (∀ᶠ n in atTop, HasScaleRegularity {d n} L t₂) →
      (∀ᶠ n in atTop, ∀ i, 0 ≤ d n i) → (∀ᶠ n in atTop, ∀ i, d n i ≤ D) →
      (∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) ν ℓ H B) →
        (∀ᶠ n in atTop, A ≤ α n ∧ α n ≤ Ahi) →
      ∀ᶠ n in atTop, ∀ U : Covariance (p n), U*Uᵀ = 1 →
        ∀ μ : Measure (LatentTraining n (p n)), AdmissibleTraining μ
          (U*diagonal (d n)*Uᵀ) (c n) σsq →
          let θ' := rotateFeature U (θ n)
          let f := thresholdTikhonov (k+1) (α n*max (t n) (c n : ℝ)) (b*c n)
          modelLearningRisk (observedTrainingLaw μ θ') (U*diagonal (d n)*Uᵀ)
            (c n) θ' (spectralEstimator f) ≤
            ENNReal.ofReal (K*(classStructuredRate n {d n} (c n) σsq ν 1 +
              instancePerturbationRate (d n) (θ n) (c n))) := by
  let V := (σsq : ℝ) + max 0 D * B^2
  have hV : 0 ≤ V := by dsimp [V]; positivity
  obtain ⟨C, hC, hBias⟩ := gaussian_thresholdBias_instance_band (D := D) (B := B) k σsq
    hσ hA hAhi ((show 0 ≤ 2 * (2 + Real.sqrt φ)^2 by positivity).trans
      hb.le) hγ hE hL hφ hν hq hH ht₂ hAφ hγφ
  obtain ⟨W, hW, hVar⟩ := gaussian_thresholdVariance_band (D := D) (k+1) σsq hσ
    (by norm_num : 0 < (1:ℝ)) hA hAhi hb hE hL hV hφ (zero_lt_one.trans hν) hAφ
  refine ⟨C+W, add_pos hC hW, ?_⟩
  intro p d θ c t α ℓ t₁ ht₁ hdef ht hlim hlog hc haspect heff hscale hd hD hs hband
  have hBseq := hBias d θ c t α ht₁ hdef ht hlim hlog hc haspect heff hscale hd hD hs hband
  have hVseq := hVar (fun n => {d n}) c t α ht₁ ht₂ hdef ht hlim hlog hc haspect heff hscale hband
  filter_upwards [hBseq, hVseq, hd, hD, hs] with n hbn hvn hdn hDn hsn
  intro U hU μ hadm θ' f
  let S := classStructuredRate n {d n} (c n) σsq ν 1
  let P := instancePerturbationRate (d n) (θ n) (c n)
  have hS : 0 ≤ S := classStructuredRate_nonneg (Set.singleton_nonempty (d n)) (c n) σsq ν 1
  have hP : 0 ≤ P := instancePerturbationRate_nonneg (d n) hdn (θ n) (c n)
  let v := if c n = 0 then (σsq : ℝ) else σsq + measurementLoss (diagonal (d n)) (c n) (θ n)
  have hv : 0 ≤ v ∧ v ≤ V := by
    simpa only [diagonalSource_one, sub_self, Real.rpow_zero, one_mul] using
      source_residualVariance_bounds (d n) hdn hDn (ν := 1) le_rfl (θ n) hsn.norm_lt.le (c n) σsq
  have hcov := observedCovariance_posSemidef_of_nonneg (posSemidef_diagonal_iff.mpr hdn) (c n)
  have hf : Measurable f := measurable_thresholdTikhonov ..
  have hrisk := orientedSource_spectralLearningRisk (d n) hdn U hU 1 (θ n) (c n) σsq hadm hf
  simp only [diagonalSource_one] at hrisk
  change modelLearningRisk (observedTrainingLaw μ (rotateFeature U (θ n))) _ _ _ _ ≤ _
  rw [hrisk, lintegral_spectralRiskAtDesign hf hcov _ hv.1]
  apply (add_le_add hbn (hvn (d n) (Set.mem_singleton _) hdn hDn v hv.1 hv.2)).trans
  change ENNReal.ofReal (C*(S+P)) + ENNReal.ofReal (W*S) ≤ ENNReal.ofReal ((C+W)*(S+P))
  rw [← ENNReal.ofReal_add (mul_nonneg hC.le (add_nonneg hS hP)) (mul_nonneg hW.le hS)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [mul_nonneg hW.le hP]

/-- Fixed tuning multiplier specialization of the uniform instance risk bound. -/
theorem gaussian_orientedInstanceLearningRate_uniform (k : ℕ) {A b γ E L φ D ν H B t₂ : ℝ}
    (σsq : ℝ≥0) (hσ : 0 < σsq) (hA : 2 ≤ A) (hb : 2 * (2 + Real.sqrt φ) ^ 2 < b) (hγ : 0 < γ)
    (hE : 0 ≤ E) (hL : 0 ≤ L) (hφ : 0 ≤ φ) (hν : 1 < ν) (hq : ν < (2 * (k + 1) : ℕ))
    (hH : 0 ≤ H) (ht₂ : 0 < t₂) (hAφ : φ / A < biasComparisonTolerance)
    (hγφ : φ / (1 + γ) ≤ biasComparisonTolerance / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ)
      (θ : (n : ℕ) → Feature (p n)) (c : ℕ → ℝ≥0) (t : ℕ → ℝ) {ℓ t₁ : ℝ},
      0 < t₁ → (∀ᶠ n in atTop, t n = cleanCrossoverScale n {d n} 1 ν σsq) →
      (∀ᶠ n in atTop, 0 < t n) → Tendsto t atTop (𝓝 0) →
      Tendsto (fun n : ℕ => Real.log ((t n)⁻¹)/n) atTop (𝓝 0) →
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) → (∀ᶠ n in atTop, (p n : ℝ)/n ≤ φ) →
      (∀ᶠ n in atTop, HasEffectiveDimensionBound {d n} E t₁) →
      (∀ᶠ n in atTop, HasScaleRegularity {d n} L t₂) →
      (∀ᶠ n in atTop, ∀ i, 0 ≤ d n i) → (∀ᶠ n in atTop, ∀ i, d n i ≤ D) →
      (∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) ν ℓ H B) →
      ∀ᶠ n in atTop, ∀ U : Covariance (p n), U*Uᵀ = 1 →
        ∀ μ : Measure (LatentTraining n (p n)), AdmissibleTraining μ
          (U*diagonal (d n)*Uᵀ) (c n) σsq →
          let θ' := rotateFeature U (θ n)
          let f := thresholdTikhonov (k+1) (A*max (t n) (c n : ℝ)) (b*c n)
          modelLearningRisk (observedTrainingLaw μ θ') (U*diagonal (d n)*Uᵀ)
            (c n) θ' (spectralEstimator f) ≤
            ENNReal.ofReal (K*(classStructuredRate n {d n} (c n) σsq ν 1 +
              instancePerturbationRate (d n) (θ n) (c n))) := by
  obtain ⟨K,hK,h⟩ := gaussian_orientedInstanceLearningRate_band (D:=D) (B:=B) k σsq hσ hA le_rfl
    hb hγ hE hL hφ hν hq hH ht₂ hAφ hγφ
  refine ⟨K,hK,?_⟩
  intro p d θ c t ℓ t₁ ht₁ hdef ht hlim hlog hc hdim heff hscale hd hD hs
  exact h d θ c t (fun _ => A) ht₁ hdef ht hlim hlog hc hdim heff hscale hd hD hs
    (Eventually.of_forall fun _ => ⟨le_rfl,le_rfl⟩)

end Papers.arxiv_2612_42617
