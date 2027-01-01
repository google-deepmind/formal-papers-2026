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

public import Papers.arxiv_2612_42617.MinimaxModel

/-! # Minimax excess prediction risk above the clean-feature oracle -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- Excess on an independent fresh test observation at every measurement variance,
including a singular clean covariance at zero noise and infinite learning risk. -/
theorem freshPredictionRisk_sub_cleanOracleLoss (ρ : Measure (ObservedTraining n p))
    [IsProbabilityMeasure ρ] {μ : Measure (LatentTest p)} [IsProbabilityMeasure μ]
    {D : Covariance p} {c : ℝ≥0} (hD : D.PosSemidef) (hdesign : HasTestDesign μ D c)
    (herr : HasCenteredTestError μ) (θ : Feature p) (fit : ObservedTraining n p → Feature p)
    (hfit : Measurable fit) :
    freshPredictionRisk ρ μ θ fit - cleanOracleLoss μ =
      ENNReal.ofReal (measurementLoss D c θ) + modelLearningRisk ρ D c θ fit := by
  have hfinite : cleanOracleLoss μ ≠ ∞ := by
    unfold cleanOracleLoss
    rw [← ofReal_integral_eq_lintegral_ofReal herr.1.integrable_sq
      (ae_of_all μ fun s => sq_nonneg s.2)]
    exact ENNReal.ofReal_ne_top
  have hcancel := ENNReal.addLECancellable_iff_ne_top.mpr hfinite
  rcases eq_zero_or_pos c with rfl | hc
  · rw [noiselessPredictionRiskDecomposition ρ hD hdesign herr θ fit hfit,
      hcancel.add_tsub_cancel_left, measurementLoss_zero, ENNReal.ofReal_zero, zero_add,
      modelLearningRisk_zero ρ hD]
  · rw [predictionRiskDecomposition n p ρ μ D c θ fit inferInstance inferInstance hD hc
      hdesign herr hfit, add_assoc, hcancel.add_tsub_cancel_left, modelLearningRisk_of_pos ρ D hc]

/-- The measurement loss and learning risk are evaluated at the same covariance,
signal and response law before taking the supremum. -/
noncomputable def worstCleanExcessRisk (S : Set (Fin p → ℝ)) (ν R : ℝ) (c σsq : ℝ≥0)
    (fit : ObservedTraining n p → Feature p) : ℝ≥0∞ :=
  ⨆ (D : Covariance p) (θ : Feature p) (_ : InOrientedSourceBall S ν R D θ)
    (μ : Measure (LatentTraining n p)) (_ : AdmissibleTraining μ D c σsq),
    ENNReal.ofReal (measurementLoss D c θ) + modelLearningRisk (observedTrainingLaw μ θ) D c θ fit

/-- A single measurable rule must serve all admissible experiments. -/
noncomputable def minimaxCleanExcessRisk (n : ℕ) (S : Set (Fin p → ℝ)) (ν R : ℝ)
    (c σsq : ℝ≥0) : ℝ≥0∞ :=
  ⨅ fit : {f : ObservedTraining n p → Feature p // Measurable f},
    worstCleanExcessRisk S ν R c σsq fit.val

variable {S : Set (Fin p → ℝ)} {ν R : ℝ} {c σsq : ℝ≥0}

theorem modelCleanExcess_le_worstCleanExcessRisk {D : Covariance p} {θ : Feature p}
    (hsource : InOrientedSourceBall S ν R D θ) {μ : Measure (LatentTraining n p)}
    (hμ : AdmissibleTraining μ D c σsq) (fit : ObservedTraining n p → Feature p) :
    ENNReal.ofReal (measurementLoss D c θ) + modelLearningRisk (observedTrainingLaw μ θ) D c θ fit ≤
      worstCleanExcessRisk S ν R c σsq fit :=
  le_iSup_of_le D <| le_iSup_of_le θ <| le_iSup_of_le hsource <| le_iSup_of_le μ <|
    le_iSup_of_le hμ le_rfl

theorem minimaxCleanExcessRisk_le_worstCleanExcessRisk (S : Set (Fin p → ℝ)) (ν R : ℝ) (c σsq : ℝ≥0)
    {fit : ObservedTraining n p → Feature p} (hfit : Measurable fit) :
    minimaxCleanExcessRisk n S ν R c σsq ≤ worstCleanExcessRisk S ν R c σsq fit :=
  iInf_le_of_le ⟨fit,hfit⟩ le_rfl

theorem minimaxLearningRisk_le_minimaxCleanExcessRisk (n : ℕ) (S : Set (Fin p → ℝ))
    (ν R : ℝ) (c σsq : ℝ≥0) :
    minimaxLearningRisk n S ν R c σsq ≤ minimaxCleanExcessRisk n S ν R c σsq := by
  apply iInf_mono
  intro fit
  apply iSup_le fun D => iSup_le fun θ => iSup_le fun hs => iSup_le fun μ => iSup_le fun hμ => ?_
  exact (le_add_of_nonneg_left zero_le).trans
    (modelCleanExcess_le_worstCleanExcessRisk hs hμ fit.val)

/-- Any one source member supplies an irreducible minimax lower bound.
An admissible Gaussian response law realizes that member in the moment class. -/
theorem measurementLoss_le_minimaxCleanExcessRisk {D : Covariance p} {θ : Feature p}
    (hsource : InOrientedSourceBall S ν R D θ) :
    ENNReal.ofReal (measurementLoss D c θ) ≤ minimaxCleanExcessRisk n S ν R c σsq := by
  apply le_iInf
  intro fit
  exact (le_add_of_nonneg_right zero_le).trans (modelCleanExcess_le_worstCleanExcessRisk hsource
    (gaussianLatentLaw_admissible n D c σsq) fit.val)

theorem worstCleanExcessRisk_le_add_worstLearningRisk {G : ℝ≥0∞}
    (hgap : ∀ D θ, InOrientedSourceBall S ν R D θ → ENNReal.ofReal (measurementLoss D c θ) ≤ G)
    (fit : ObservedTraining n p → Feature p) :
    worstCleanExcessRisk S ν R c σsq fit ≤ G + worstLearningRisk S ν R c σsq fit := by
  apply iSup_le fun D => iSup_le fun θ => iSup_le fun hs => iSup_le fun μ => iSup_le fun hμ => ?_
  exact add_le_add (hgap D θ hs) (modelLearningRisk_le_worstLearningRisk hs hμ fit)

theorem minimaxCleanExcessRisk_le_add_minimaxLearningRisk {G : ℝ≥0∞}
    (hgap : ∀ D θ, InOrientedSourceBall S ν R D θ → ENNReal.ofReal (measurementLoss D c θ) ≤ G) :
    minimaxCleanExcessRisk n S ν R c σsq ≤ G + minimaxLearningRisk n S ν R c σsq := by
  rw [minimaxLearningRisk, ENNReal.add_iInf]
  exact iInf_mono fun fit => worstCleanExcessRisk_le_add_worstLearningRisk hgap fit.val

/-- With noiseless covariates the two minimax benchmarks coincide exactly. -/
@[simp] theorem minimaxCleanExcessRisk_zero (n : ℕ) (S : Set (Fin p → ℝ))
    (ν R : ℝ) (σsq : ℝ≥0) :
    minimaxCleanExcessRisk n S ν R 0 σsq = minimaxLearningRisk n S ν R 0 σsq := by
  simp [minimaxCleanExcessRisk, minimaxLearningRisk, worstCleanExcessRisk, worstLearningRisk]

/-- Two lower bounds on a common risk control half their sum. -/
theorem cleanExcess_lower_of_two_bounds {x c m k : ℝ} {Q : ℝ≥0∞}
    (hx : 0 ≤ x) (hc : 0 ≤ c) (hm : 0 ≤ m) (hk : 0 ≤ k)
    (h₁ : ENNReal.ofReal (m * x) ≤ Q) (h₂ : ENNReal.ofReal (k * c) ≤ Q) :
    ENNReal.ofReal (min m k/2)*ENNReal.ofReal (x+c) ≤ Q := by
  have h : 0 ≤ min m k/2 := by positivity [le_min hm hk]
  rw [← ENNReal.ofReal_mul h]
  rcases le_total x c with hxc | hcx
  · refine (ENNReal.ofReal_le_ofReal ?_).trans h₂
    calc min m k/2*(x+c) ≤ min m k/2*(c+c) := mul_le_mul_of_nonneg_left (by linarith) h
         _ = min m k*c := by ring
         _ ≤ k*c := mul_le_mul_of_nonneg_right (min_le_right ..) hc
  · refine (ENNReal.ofReal_le_ofReal ?_).trans h₁
    calc min m k/2*(x+c) ≤ min m k/2*(x+x) := mul_le_mul_of_nonneg_left (by linarith) h
         _ = min m k*x := by ring
         _ ≤ m*x := mul_le_mul_of_nonneg_right (min_le_left ..) hx

/-- Transfer an upper bound when the additional learning term is at most the oracle gap scale. -/
theorem cleanExcess_upper_of_penalty_le {x c M K t : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (ht : 0 ≤ t) (hpow : t ≤ c) :
    ENNReal.ofReal (K*c) + ENNReal.ofReal M*ENNReal.ofReal (x+t) ≤
      ENNReal.ofReal (K+M)*ENNReal.ofReal (x+c) := by
  rw [← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_mul (add_nonneg hK hM),
    ← ENNReal.ofReal_add (mul_nonneg hK hc) (mul_nonneg hM (add_nonneg hx ht))]
  apply ENNReal.ofReal_le_ofReal
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hx) hK)
    (mul_le_mul_of_nonneg_left (add_le_add_right hpow _) hM)

end Papers.arxiv_2612_42617
