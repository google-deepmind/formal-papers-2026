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

/-! # Observed regression for every measurement variance (Proposition 3.1) -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- The population coefficient uses the range projection when the clean design is
observed exactly and the ordinary inverse of the observed covariance when `c > 0`. -/
noncomputable def canonicalPredictiveCoefficient (D : Covariance p) (c : ℝ≥0)
    (θ : Feature p) : Feature p :=
  if c = 0 then noiselessCoefficient D θ else predictiveCoefficient D c θ

/-- At zero measurement variance the observable residual equals the original response
error almost surely, also when the clean covariance is singular. -/
theorem noiselessResidual_eq_responseError {μ : Measure (LatentTraining n p)}
    {D : Covariance p} (hD : D.PosSemidef) (hdesign : HasTrainingDesign μ D 0) (θ : Feature p) :
    (fun s => trainingResponse θ s - fittedResponse (noiselessCoefficient D θ)
      (trainingCovariates s))
      =ᵐ[μ] Prod.snd := by
  filter_upwards [fittedResponse_noiselessCoefficient hD hdesign θ] with s hfit
  rw [hfit]
  funext i
  exact add_sub_cancel_left _ _

private theorem observed_condExp_of_latent_const {μ : Measure (LatentTraining n p)}
    [IsProbabilityMeasure μ] {f g : LatentTraining n p → ℝ} {a : ℝ}
    (hfg : f =ᵐ[μ] g) (hg : μ[g | latentTrainingSigma n p] =ᵐ[μ] fun _ => a) :
    μ[f | observedTrainingSigma n p] =ᵐ[μ] fun _ => a :=
  (condExp_congr_ae hfg).trans
    ((condExp_condExp_of_le observedTrainingSigma_le_latent latentTrainingSigma_le).symm.trans
      ((condExp_congr_ae hg).trans (Filter.EventuallyEq.of_eq
        (condExp_const (observedTrainingSigma_le_latent.trans latentTrainingSigma_le) a))))

/-- Proposition 3.1. The conditional moment identities hold throughout the
measurement model. Independence is a separate implication with its own hypothesis. -/
theorem observedRegression_allMeasurementVariances {μ : Measure (LatentTraining n p)}
    {D : Covariance p} {c σ₀sq : ℝ≥0} (hD : D.PosSemidef) (hσ : 0 < σ₀sq)
    (hadm : AdmissibleTraining μ D c σ₀sq) (θ : Feature p) :
    let β := canonicalPredictiveCoefficient D c θ
    let ξ := fun s : LatentTraining n p => trainingResponse θ s -
      fittedResponse β (trainingCovariates s)
    (∀ s, trainingResponse θ s = fittedResponse β (trainingCovariates s) + ξ s) ∧
      CondCentered μ (observedTrainingSigma n p) ξ ∧
      (condSecondMoment μ (observedTrainingSigma n p) ξ
        =ᵐ[μ] fun _ => ((σ₀sq : ℝ) + measurementLoss D c θ) • (1 : Covariance n)) ∧
      (IndepFun (Prod.snd : LatentTraining n p → Response n) Prod.fst μ →
        IndepFun ξ trainingCovariates μ) := by
  let _ := hadm.probability
  dsimp only
  refine ⟨fun s => (add_sub_cancel _ _).symm, ?_⟩
  by_cases hc : c = 0
  · subst c
    simp only [canonicalPredictiveCoefficient, ↓reduceIte, measurementLoss_zero, add_zero]
    let ξ (s : LatentTraining n p) :=
      trainingResponse θ s - fittedResponse (noiselessCoefficient D θ) (trainingCovariates s)
    have hres := noiselessResidual_eq_responseError hD hadm.design θ
    have hcoord (i : Fin n) : (fun s => ξ s i) =ᵐ[μ] fun s => s.2 i :=
      hres.mono fun s hs => congrFun hs i
    refine ⟨fun i => observed_condExp_of_latent_const (hcoord i) (hadm.centered.2 i), ?_, ?_⟩
    · have hentry (i j : Fin n) := observed_condExp_of_latent_const ((hcoord i).mul (hcoord j))
          (hadm.covariance.mono fun s hs => congrArg (fun A : Covariance n => A i j) hs)
      filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hentry i)] with s hs
      exact Matrix.ext hs
    · intro hindep
      have hX : IndepFun (Prod.snd : LatentTraining n p → Response n) trainingCovariates μ :=
        hindep.comp measurable_id (measurable_fst.add measurable_snd)
      exact hX.congr hres.symm (Filter.EventuallyEq.refl _ _)
  · simp only [canonicalPredictiveCoefficient, hc, ↓reduceIte]
    have hpos : 0 < c := pos_iff_ne_zero.mpr hc
    obtain ⟨hcenter, hcov⟩ := observedRegression n p μ D c θ σ₀sq inferInstance hD hpos hσ
      hadm.design hadm.centered hadm.covariance
    exact ⟨hcenter, hcov, observedResidualIndependence n p μ D c θ
      inferInstance hD hpos hadm.design⟩

end Papers.arxiv_2612_42617
