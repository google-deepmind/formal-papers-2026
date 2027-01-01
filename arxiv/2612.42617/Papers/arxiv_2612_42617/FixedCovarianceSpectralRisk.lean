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

public import Papers.arxiv_2612_42617.InstanceStructuredLower

/-! # Worst spectral risk at a prescribed covariance

At a fixed spectrum, the worst risk of a measurable spectral estimator is
identical in every eigenbasis. This identifies the singleton-spectrum bounds
with a supremum over signals and response laws at one specified covariance. -/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- Worst risk at the fixed covariance `U * diagonal d * Uᵀ`. The source
witness and the training law vary, while the eigenbasis stays fixed. -/
noncomputable def fixedCovarianceWorstRisk (d : Fin p → ℝ) (U : Covariance p)
    (ν R : ℝ) (c σsq : ℝ≥0) (fit : ObservedTraining n p → Feature p) : ℝ≥0∞ :=
  let D := U * diagonal d * Uᵀ
  ⨆ (w : Feature p) (_ : ‖w‖ ≤ R) (μ : Measure (LatentTraining n p))
    (_ : AdmissibleTraining μ D c σsq),
    let θ := rotateFeature U (diagonalSource d ν w)
    modelLearningRisk (observedTrainingLaw μ θ) D c θ fit

/-- Including every orthogonal orientation in the singleton class gives the
same worst risk as fixing any one of them, also at zero measurement noise. -/
theorem worstLearningRisk_singleton_eq_fixedCovariance (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (U : Covariance p) (hU : U * Uᵀ = 1) (ν R : ℝ) (c σsq : ℝ≥0)
    {f : ℝ → ℝ} (hf : Measurable f) :
    worstLearningRisk (n := n) {d} ν R c σsq (spectralEstimator f) =
      fixedCovarianceWorstRisk (n := n) d U ν R c σsq (spectralEstimator f) := by
  apply le_antisymm
  · refine iSup_le fun D => iSup_le fun θ => iSup_le fun h => iSup_le fun μ => iSup_le fun hμ => ?_
    obtain ⟨e, he, _, V, w, hV, hw, rfl, rfl⟩ := h
    obtain rfl := Set.mem_singleton_iff.mp he
    let ρ := gaussianLatentLaw n (U * diagonal e * Uᵀ) c σsq
    have hρ : AdmissibleTraining ρ (U * diagonal e * Uᵀ) c σsq :=
      gaussianLatentLaw_admissible ..
    refine le_iSup_of_le w (le_iSup_of_le hw (le_iSup_of_le ρ (le_iSup_of_le hρ ?_)))
    exact le_of_eq ((orientedSource_spectralLearningRisk e hd V hV ν w c σsq hμ hf).trans
      (orientedSource_spectralLearningRisk e hd U hU ν w c σsq hρ hf).symm)
  · refine iSup_le fun w => iSup_le fun hw => iSup_le fun μ => iSup_le fun hμ => ?_
    exact modelLearningRisk_le_worstLearningRisk
      ⟨d, Set.mem_singleton d, hd, U, w, hU, hw, rfl, rfl⟩ hμ _

/-- At zero signal the expected Gaussian variance is itself a member of the
risk supremum. This lets finite-sample variance inequalities pass directly
to the worst risk at a fixed spectrum. -/
theorem gaussian_variance_le_singleton_worstLearningRisk (d : Fin p → ℝ)
    (hd : ∀ i, 0 ≤ d i) (ν R : ℝ) (hR : 0 ≤ R) (c σsq : ℝ≥0) {f : ℝ → ℝ}
    (hf : Measurable f) :
    let K := diagonal fun i => (c : ℝ) + d i
    (∫⁻ X, ENNReal.ofReal ((σsq : ℝ) / n *
      (K * cfc (fun t => t * f t ^ 2) (sampleCovariance X)).trace) ∂gaussianRows n K) ≤
      worstLearningRisk (n := n) {d} ν R c σsq (spectralEstimator f) := by
  intro K
  let U : Covariance p := 1
  have hU : U * Uᵀ = 1 := by simp [U]
  let ρ := gaussianLatentLaw n (U * diagonal d * Uᵀ) c σsq
  have hρ : AdmissibleTraining ρ (U * diagonal d * Uᵀ) c σsq := gaussianLatentLaw_admissible ..
  have hz : diagonalSource d ν 0 = 0 := by ext i; simp [diagonalSource]
  have hsource : InOrientedSourceBall {d} ν R (U * diagonal d * Uᵀ) (rotateFeature U 0) :=
    ⟨d, Set.mem_singleton d, hd, U, 0, hU, by simpa, rfl, by rw [hz]⟩
  apply le_trans _ (modelLearningRisk_le_worstLearningRisk hsource hρ (spectralEstimator f))
  rw [fixedSignal_spectralRisk d hd U hU 0 c σsq hρ hf]
  have hK : K.PosSemidef := posSemidef_diagonal_iff.mpr (fun i => add_nonneg c.val_nonneg (hd i))
  have hzero : measurementLoss (diagonal d) c 0 = 0 := by simp [measurementLoss, quadraticLoss]
  rw [hzero, add_zero]
  change _ ≤ ∫⁻ X, ENNReal.ofReal (spectralRiskAtDesign f K _ (σsq : ℝ) X) ∂gaussianRows n K
  apply lintegral_mono
  intro X
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (quadraticLoss_nonneg hK _))

end Papers.arxiv_2612_42617
