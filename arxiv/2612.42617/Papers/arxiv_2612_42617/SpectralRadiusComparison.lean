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

public import Papers.arxiv_2612_42617.SpectralEstimator

/-! # Changing the source radius for a fixed spectral estimator -/

@[expose] public section

open Matrix MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

private theorem quadraticLoss_smul_radius (D : Covariance p) (L : ℝ) (β : Feature p) :
    quadraticLoss D (L • β) = L^2 * quadraticLoss D β := by
  simp only [quadraticLoss, WithLp.ofLp_smul, mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  ring

private theorem integrated_spectralRiskAtDesign_smul_le {Q : Covariance p} (hQ : Q.PosSemidef)
    (f : ℝ → ℝ) (β : Feature p) (ρ : Measure (Design n p)) {L σ : ℝ} (z : ℝ)
    (hL : 1 ≤ L) (hσ : 0 ≤ σ) :
    (∫⁻ X, ENNReal.ofReal (spectralRiskAtDesign f Q (L • β) (σ + L^2*z) X) ∂ρ) ≤
      ENNReal.ofReal (L^2) * ∫⁻ X, ENNReal.ofReal (spectralRiskAtDesign f Q β (σ+z) X) ∂ρ := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro X
  dsimp only
  rw [← ENNReal.ofReal_mul (sq_nonneg L)]
  apply ENNReal.ofReal_le_ofReal
  have htrace : 0 ≤ (n : ℝ)⁻¹ * (Q * cfc (fun t => t * f t ^ 2) (sampleCovariance X)).trace := by
    let W := spectralWeights f X
    have h := (hQ.conjTranspose_mul_mul_same W).trace_nonneg
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_cycle] at h
    rw [Matrix.trace_mul_comm Q]
    simpa [W, spectralWeights_gram, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] using h
  have hB : spectralBias f (L • β) X = L • spectralBias f β X := by
    simp [spectralBias, mulVec_smul]
  rw [spectralRiskAtDesign, spectralRiskAtDesign, hB, quadraticLoss_smul_radius]
  have hσL : 0 ≤ (L^2-1)*σ := mul_nonneg (by nlinarith [sq_nonneg (L-1)]) hσ
  simp only [div_eq_mul_inv]
  nlinarith only [mul_nonneg hσL htrace]

/-- Scaling the signal scales squared bias and measurement-induced variance
quadratically. The original response variance is common to the two experiments. -/
theorem spectral_modelLearningRisk_smul_le {D : Covariance p} (hD : D.PosSemidef)
    {μ : Measure (LatentTraining n p)} {c σsq : ℝ≥0} (hadm : AdmissibleTraining μ D c σsq)
    (θ : Feature p) {f : ℝ → ℝ} (hf : Measurable f) {L : ℝ} (hL : 1 ≤ L) :
    modelLearningRisk (observedTrainingLaw μ (L • θ)) D c (L • θ) (spectralEstimator f) ≤
      ENNReal.ofReal (L^2) * modelLearningRisk (observedTrainingLaw μ
        θ) D c θ (spectralEstimator f) := by
  rcases eq_zero_or_pos c with rfl | hc
  · rw [noiselessSpectralLearningRisk hD hadm _ hf, noiselessSpectralLearningRisk hD hadm _ hf]
    simpa using integrated_spectralRiskAtDesign_smul_le hD f θ (gaussianRows n D) 0
      hL σsq.val_nonneg
  · rw [modelLearningRisk_of_pos _ _ hc, modelLearningRisk_of_pos _ _ hc,
      spectralLearningRisk hD hc hadm _ hf, spectralLearningRisk hD hc hadm _ hf]
    have hβ : predictiveCoefficient D c (L • θ) = L • predictiveCoefficient D c θ := by
      simp [predictiveCoefficient, mulVec_smul]
    have hΔ : measurementLoss D c (L • θ) = L^2 * measurementLoss D c θ := by
      rw [measurementLoss, measurementLoss, quadraticLoss_smul_radius]
      ring
    rw [hβ, hΔ]
    exact integrated_spectralRiskAtDesign_smul_le (observedCovariance_posDef hD hc).posSemidef
      f _ _ _ hL σsq.val_nonneg

/-- The worst learning risk for the same Borel spectral filter over a source ball
of radius R is at most max(1,R)² times its risk over the unit source ball.
The bound includes singular clean covariances and zero measurement variance. -/
theorem spectral_worstLearningRisk_le_unitRadius (spectra : Set (Fin p → ℝ)) (ν R : ℝ)
    (c σsq : ℝ≥0) {f : ℝ → ℝ} (hf : Measurable f) :
    worstLearningRisk (n := n) spectra ν R c σsq (spectralEstimator f) ≤
      ENNReal.ofReal ((max 1 R)^2) * worstLearningRisk (n :=
        n) spectra ν 1 c σsq (spectralEstimator f) := by
  let L := max 1 R
  have hL : 1 ≤ L := le_max_left _ _
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  apply iSup_le fun D => iSup_le fun θ => iSup_le fun hsource =>
    iSup_le fun μ => iSup_le fun hadm => ?_
  obtain ⟨d, hd, hpos, U, w, hU, hw, rfl, rfl⟩ := hsource
  let θ := rotateFeature U (diagonalSource d ν w)
  have hD : (U * diagonal d * Uᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_diagonal_iff.mpr hpos).mul_mul_conjTranspose_same U
  have hw' : ‖L⁻¹ • w‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hLpos.le), ← div_eq_inv_mul]
    exact (div_le_one hLpos).mpr (hw.trans (le_max_right ..))
  have hdiag : diagonalSource d ν (L⁻¹ • w) = L⁻¹ • diagonalSource d ν w := by
    ext i
    simp [diagonalSource, mul_left_comm]
  have hunit : InOrientedSourceBall spectra ν 1 (U * diagonal d * Uᵀ) (L⁻¹ • θ) := by
    refine ⟨d, hd, hpos, U, L⁻¹ • w, hU, hw', rfl, ?_⟩
    simp [θ, hdiag, rotateFeature, mulVec_smul]
  have h := spectral_modelLearningRisk_smul_le hD hadm (L⁻¹ • θ) hf hL
  rw [smul_smul, mul_inv_cancel₀ hLpos.ne', one_smul] at h
  exact h.trans (mul_le_mul_right (modelLearningRisk_le_worstLearningRisk hunit hadm _) _)

end Papers.arxiv_2612_42617
