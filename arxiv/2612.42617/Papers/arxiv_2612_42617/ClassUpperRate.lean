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

public import Papers.arxiv_2612_42617.SpectralUpperRate

/-! # The proposed estimator and the class minimax upper bound -/

@[expose] public section

open Matrix Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator ENNReal NNReal

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- Take the supremum over all latent source parameters, covariance orientations,
and admissible response laws after evaluating one fixed observed-data rule. -/
theorem worstLearningRisk_le_classMatchingRate {spectra : Set (Fin p → ℝ)} (ν R : ℝ)
    (c σsq : ℝ≥0) {C : ℝ} (hC : 0 ≤ C) (fit : ObservedTraining n p → Feature p)
    (hpoint : ∀ d ∈ spectra, (∀ i, 0 ≤ d i) → ∀ (U : Covariance p), U * Uᵀ = 1 →
      ∀ w : Feature p, ‖w‖ ≤ R → ∀ μ : Measure (LatentTraining n p),
      AdmissibleTraining μ (U * diagonal d * Uᵀ) c σsq →
      modelLearningRisk (observedTrainingLaw μ (rotateFeature U (diagonalSource d ν w)))
        (U * diagonal d * Uᵀ) c (rotateFeature U (diagonalSource d ν w)) fit ≤
        ENNReal.ofReal (C * (classStructuredRate n spectra c σsq ν R +
          sourcePerturbationRate d c ν R))) :
    worstLearningRisk spectra ν R c σsq fit ≤ ENNReal.ofReal (2*C) *
      classMatchingRate n spectra c σsq ν R := by
  apply iSup_le
  intro D
  apply iSup_le
  intro θ
  apply iSup_le
  rintro ⟨d, hd, hpos, U, w, hU, hw, rfl, rfl⟩
  apply iSup_le
  intro μ
  apply iSup_le
  intro hμ
  refine (hpoint d hd hpos U hU w hw μ hμ).trans ?_
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ ENNReal.ofReal C * (2 * classMatchingRate n spectra c σsq ν R) := by
      gcongr
      exact classStructuredRate_add_perturbation_le_matching hd c σsq ν R
    _ = _ := by rw [ENNReal.ofReal_ofNat]; ring

/-- Every measurable proposed estimator gives the corresponding upper bound for
the infimum over all measurable estimators. -/
theorem minimaxLearningRisk_le_worstLearningRisk {spectra : Set (Fin p → ℝ)} {ν R : ℝ}
    (c σsq : ℝ≥0) (fit : ObservedTraining n p → Feature p) (hf : Measurable fit) :
    minimaxLearningRisk n spectra ν R c σsq ≤ worstLearningRisk spectra ν R c σsq fit :=
  iInf_le_of_le ⟨fit,hf⟩ le_rfl


/-- The upper inequality of the matching theorem. Its constant is chosen before
the dimension, covariance-class, and measurement-noise sequences. The rate on the
right takes the supremum of the sum at a common spectrum. -/
theorem thresholdTikhonov_minimax_upper_rate_band (k : ℕ) {A Ahi b E L φ D ν R : ℝ}
    (σsq : ℝ≥0) (hσ : 0 < σsq) (hR : 0 < R) (hA : 2 ≤ A) (hAhi : A ≤ Ahi)
    (hb : 2 * (2 + Real.sqrt φ) ^ 2 < b) (hE : 0 ≤ E) (hL : 0 ≤ L) (hφ : 0 ≤ φ)
    (hν : 1 ≤ ν) (hq : ν ≤ 2 * ((k + 1 : ℕ) : ℝ)) (hAφ : φ / A < biasComparisonTolerance) :
    ∃ C : ℝ, 0 < C ∧ ∀ {dim : ℕ → ℕ} (spectra : (n : ℕ) → Set (Fin (dim n) → ℝ))
      (c : ℕ → ℝ≥0) (t α : ℕ → ℝ) {t₁ t₂ : ℝ} (_ : 0 < t₁) (_ : 0 < t₂)
      (_ : ∀ᶠ n in atTop, t n = cleanCrossoverScale n (spectra n) R ν σsq)
      (_ : ∀ᶠ n in atTop, 0 < t n) (_ : Tendsto t atTop (𝓝 0))
      (_ : Tendsto (fun n : ℕ => Real.log ((t n)⁻¹)/n) atTop (𝓝 0))
      (_ : Tendsto (fun n => (c n:ℝ)) atTop (𝓝 0))
      (_ : ∀ᶠ n in atTop, (dim n:ℝ)/n ≤ φ)
      (_ : ∀ᶠ n in atTop, HasEffectiveDimensionBound (spectra n) E t₁)
      (_ : ∀ᶠ n in atTop, HasScaleRegularity (spectra n) L t₂)
      (_ : ∀ᶠ n in atTop, ∀ d ∈ spectra n, ∀ i, d i ≤ D) (_ : ∀ᶠ n in atTop, A ≤ α n ∧ α n ≤ Ahi),
      ∀ᶠ n in atTop,
        let f := thresholdTikhonov (k+1) (α n*max (t n) (c n:ℝ)) (b*c n)
        let W := worstLearningRisk (n := n) (spectra n) ν R (c n) σsq (spectralEstimator f)
        minimaxLearningRisk n (spectra n) ν R (c n) σsq ≤ W ∧
          W ≤ ENNReal.ofReal C * classMatchingRate n (spectra n) (c n) σsq ν R := by
  let γ := 1 + 2*φ/biasComparisonTolerance
  have hδ : 0 < biasComparisonTolerance := by norm_num [biasComparisonTolerance]
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hγφ : φ/(1+γ) ≤ biasComparisonTolerance/2 := by
    apply (div_le_iff₀ (by linarith : 0 < 1+γ)).mpr
    calc φ = (biasComparisonTolerance/2)*(2*φ/biasComparisonTolerance) := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp [γ]; linarith) (by positivity)
  obtain ⟨J, hJ, hpoint⟩ := gaussian_orientedSpectralLearningRate_uniform_band (D := D) (R := R)
    k σsq hσ hR hA hAhi hb hγ hE hL hφ hν hq hAφ hγφ
  refine ⟨2*J, by positivity, ?_⟩
  intro dim spectra c t α t₁ t₂ ht₁ ht₂ htdef ht hlim hlog hc hp hEff hscale hD hband
  filter_upwards [hpoint spectra c t α ht₁ ht₂ htdef ht hlim hlog hc hp hEff hscale hband,
    hD] with n hpointn hDn
  let f := thresholdTikhonov (k+1) (α n*max (t n) (c n:ℝ)) (b*c n)
  refine ⟨minimaxLearningRisk_le_worstLearningRisk _ _ (spectralEstimator f)
    (measurable_spectralEstimator (measurable_thresholdTikhonov ..)), ?_⟩
  exact worstLearningRisk_le_classMatchingRate ν R (c n) σsq hJ.le (spectralEstimator f)
    (fun d hd hpos => hpointn d hd hpos (hDn d hd))

/-- Matching minimax upper bound at a fixed tuning multiplier. -/
theorem thresholdTikhonov_minimax_upper_rate (k : ℕ) {A b E L φ D ν R : ℝ}
    (σsq : ℝ≥0) (hσ : 0 < σsq) (hR : 0 < R) (hA : 2 ≤ A)
    (hb : 2 * (2 + Real.sqrt φ) ^ 2 < b) (hE : 0 ≤ E) (hL : 0 ≤ L) (hφ : 0 ≤ φ)
    (hν : 1 ≤ ν) (hq : ν ≤ 2 * ((k + 1 : ℕ) : ℝ)) (hAφ : φ / A < biasComparisonTolerance) :
    ∃ C : ℝ, 0 < C ∧ ∀ {dim : ℕ → ℕ} (spectra : (n : ℕ) → Set (Fin (dim n) → ℝ))
      (c : ℕ → ℝ≥0) (t : ℕ → ℝ) {t₁ t₂ : ℝ} (_ : 0 < t₁) (_ : 0 < t₂)
      (_ : ∀ᶠ n in atTop, t n = cleanCrossoverScale n (spectra n) R ν σsq)
      (_ : ∀ᶠ n in atTop, 0 < t n) (_ : Tendsto t atTop (𝓝 0))
      (_ : Tendsto (fun n : ℕ => Real.log ((t n)⁻¹)/n) atTop (𝓝 0))
      (_ : Tendsto (fun n => (c n:ℝ)) atTop (𝓝 0))
      (_ : ∀ᶠ n in atTop, (dim n:ℝ)/n ≤ φ)
      (_ : ∀ᶠ n in atTop, HasEffectiveDimensionBound (spectra n) E t₁)
      (_ : ∀ᶠ n in atTop, HasScaleRegularity (spectra n) L t₂)
      (_ : ∀ᶠ n in atTop, ∀ d ∈ spectra n, ∀ i, d i ≤ D),
      ∀ᶠ n in atTop,
        let f := thresholdTikhonov (k+1) (A*max (t n) (c n:ℝ)) (b*c n)
        let W := worstLearningRisk (n := n) (spectra n) ν R (c n) σsq (spectralEstimator f)
        minimaxLearningRisk n (spectra n) ν R (c n) σsq ≤ W ∧
          W ≤ ENNReal.ofReal C * classMatchingRate n (spectra n) (c n) σsq ν R := by
  obtain ⟨C,hC,h⟩ := thresholdTikhonov_minimax_upper_rate_band (D:=D) k σsq hσ hR
    hA le_rfl hb hE hL hφ hν hq hAφ
  refine ⟨C,hC,?_⟩
  intro dim spectra c t t₁ t₂ ht₁ ht₂ htdef ht hlim hlog hc hp hEff hscale hD
  exact h spectra c t (fun _ => A) ht₁ ht₂ htdef ht hlim hlog hc hp hEff hscale hD
    (Eventually.of_forall fun _ => ⟨le_rfl,le_rfl⟩)

end Papers.arxiv_2612_42617
