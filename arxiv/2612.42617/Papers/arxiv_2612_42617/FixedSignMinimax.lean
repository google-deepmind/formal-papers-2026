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

public import Papers.arxiv_2612_42617.SignExperiment
public import Papers.arxiv_2612_42617.SignTesting

/-! # The fixed covariance minimax lower bound at a feasible sign amplitude -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2612_42617

/-- The sign test applies to a single rule and a single population covariance. -/
theorem signAmplitude_le_of_gaussianRisk {n p : ℕ}
    {d : Fin p → ℝ} (hd : ∀ j, 0 ≤ d j) (c : ℝ≥0)
    {σ₀sq : ℝ≥0} (hσ : 0 < σ₀sq) (T : Finset (Fin p)) {t ν R h : ℝ}
    (ht : 0 < t) (hT : ∀ j ∈ T, t ≤ d j) (hν : 1 ≤ ν) (hR : 0 ≤ R) (hh : 0 ≤ h)
    (hsource : (T.card : ℝ) * h ^ 2 * (t + (c : ℝ)) / t ^ (ν + 1) ≤ R ^ 2)
    (hnoise : 2 * (n : ℝ) * h ^ 2 / (σ₀sq : ℝ) ≤ 1 / 8)
    {fit : ObservedTraining n p → Feature p} (hfit : Measurable fit)
    {L : ℝ≥0∞} (hL : ∀ w : Feature p, ‖w‖ ≤ R →
      modelLearningRisk (observedTrainingLaw (gaussianLatentLaw n (Matrix.diagonal d) c σ₀sq)
        (diagonalSource d ν w)) (Matrix.diagonal d) c (diagonalSource d ν w) fit ≤ L) :
    ENNReal.ofReal (3 / 8 * (T.card : ℝ) * h ^ 2) ≤ L := by
  let test (x : ObservedTraining n p) (j : T) : Bool := decide (0 ≤ fit x j.val)
  have htest (j : T) : Measurable (fun x => test x j) := by
    apply measurable_to_bool
    have hm : Measurable (fun x => fit x j.val) := by fun_prop
    have heq : (fun x => test x j) ⁻¹' {true} = {x | 0 ≤ fit x j.val} := by
      ext x
      simp [test]
    rw [heq]
    exact measurableSet_le measurable_const hm
  have hpos : ∀ j ∈ T, 0 < d j := fun j hj => ht.trans_le (hT j hj)
  have hbound := ofReal_le_iSup_signRisk_of_neighbor_klDiv (signExperimentLaw n d c σ₀sq T h)
    test htest (fun s j _ => signExperiment_neighbor_klDiv d hd c hσ T hpos h hnoise s j)
    (fun s x => signExperimentLoss d c T h s (fit x)) (sq_nonneg h)
    (fun s x => signExperiment_wrongSigns_le d hd c T hpos hh s (fit x))
  rw [Fintype.card_coe] at hbound
  refine hbound.trans (iSup_le fun s => ?_)
  rw [signExperimentRisk_eq_model hd c σ₀sq T hpos, signExperimentLaw]
  obtain ⟨w,hw,he⟩ := signSignal_sourceWitness c T ht hT hν hR hsource s
  rw [he]
  exact hL w hw

/-- A feasible amplitude on any set of eigenvalues above a positive threshold
gives a lower bound for the full minimax risk, including at zero measurement variance. -/
theorem signAmplitude_le_minimaxLearningRisk {n p : ℕ} {spectra : Set (Fin p → ℝ)}
    {d : Fin p → ℝ} (hdmem : d ∈ spectra) (hd : ∀ j, 0 ≤ d j) (c : ℝ≥0)
    {σ₀sq : ℝ≥0} (hσ : 0 < σ₀sq) (T : Finset (Fin p)) {t ν R h : ℝ}
    (ht : 0 < t) (hT : ∀ j ∈ T, t ≤ d j) (hν : 1 ≤ ν) (hR : 0 ≤ R) (hh : 0 ≤ h)
    (hsource : (T.card : ℝ) * h ^ 2 * (t + (c : ℝ)) / t ^ (ν + 1) ≤ R ^ 2)
    (hnoise : 2 * (n : ℝ) * h ^ 2 / (σ₀sq : ℝ) ≤ 1 / 8) :
    ENNReal.ofReal (3 / 8 * (T.card : ℝ) * h ^ 2) ≤ minimaxLearningRisk n spectra ν R c σ₀sq := by
  apply le_minimaxLearningRisk
  intro fit hfit
  apply signAmplitude_le_of_gaussianRisk hd c hσ T ht hT hν hR hh hsource hnoise hfit
  intro w hw
  exact modelLearningRisk_le_worstLearningRisk (diagonal_inOrientedSourceBall hdmem hd ν w hw)
    (gaussianLatentLaw_admissible n _ c σ₀sq) fit

end Papers.arxiv_2612_42617
