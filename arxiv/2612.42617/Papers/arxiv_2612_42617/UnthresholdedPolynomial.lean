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

public import Papers.arxiv_2612_42617.UnthresholdedBias
public import Papers.arxiv_2612_42617.UnthresholdedVariance
public import Papers.arxiv_2612_42617.UnthresholdedRate
public import Papers.arxiv_2612_42617.FixedCovarianceSpectralRisk
public import Papers.arxiv_2612_42617.TikhonovVarianceAspect

/-! # Polynomial lower bound for unthresholded iterated Tikhonov -/

@[expose] public section

open Filter Matrix
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2612_42617

/-- Proposition 5.2. Fix the latent covariance, including its orientation.
Even after optimizing the deterministic positive tuning, the worst risk over
the latent source ball and admissible response laws pays the polynomial clean
rate plus the measurement term with exponent `2*ν/(ν+2)`. Order `k+1`
includes ridge at `k=0`, and the conclusion allows zero measurement variance. -/
theorem polynomial_unthresholded_tikhonov_lower (k : ℕ) (σsq : ℝ≥0)
    {a L U R ν φlo φhi : ℝ} (ha : 1 < a) (hL : 0 < L) (hLU : L ≤ U)
    (hR : 0 < R) (hν : 1 ≤ ν) (hσ : 0 < σsq) (hlo : 0 < φlo) (hhi : 0 ≤ φhi) :
    ∃ m : ℝ, 0 < m ∧ ∀ {p : ℕ → ℕ} (c : ℕ → ℝ≥0),
      (∀ᶠ n : ℕ in atTop, φlo ≤ (p n : ℝ)/n ∧ (p n : ℝ)/n ≤ φhi) →
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) →
      ∀ᶠ n : ℕ in atTop, ∀ d : Fin (p n) → ℝ, HasPolynomialSpectrum d a L U →
        ∀ V : Covariance (p n), V * Vᵀ = 1 →
        ENNReal.ofReal (m*((n : ℝ)^(-(a*ν/(a*ν+1))) + (c n : ℝ)^(2*ν/(ν+2)))) ≤
          ⨅ (r : ℝ) (_ : 0 < r), fixedCovarianceWorstRisk (n := n) d V ν R (c n) σsq
            (spectralEstimator (thresholdTikhonov (k+1) r 0)) := by
  have hdpos {p : ℕ} {d : Fin p → ℝ} (hd : HasPolynomialSpectrum d a L U) (j : Fin p) :
      0 < d j :=
    lt_of_lt_of_le (mul_pos hL (Real.rpow_pos_of_pos (by positivity) _)) (hd j).1
  have hσ' : 0 < (σsq : ℝ) := hσ
  let A := (σsq : ℝ)*φlo/(2+φhi)^2
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨m, hm, hrate⟩ := polynomial_unthresholded_rate_of_bounds (k+1) σsq ha hL hLU
    hR hν hσ hlo hhi hA (sq_pos_of_pos hR) (by norm_num : (0 : ℝ) < 1) (by
      intro n p hn _ hp hP d hd c hc r hr
      have hvar := gaussian_unthresholded_variance_lower k hn (c := (c : ℝ)) hc hr hσ'
        (s := fun j => (c : ℝ)+d j) (fun j => le_add_of_nonneg_right (hdpos hd j).le)
      exact (ENNReal.ofReal_le_ofReal
        (tikhonov_variance_aspect_lower hn hc hr hσ'.le hlo hp hP)).trans
        (hvar.trans (gaussian_variance_le_singleton_worstLearningRisk d (fun i => (hdpos hd i).le)
          ν R hR.le c σsq (measurable_thresholdTikhonov (k+1) r 0)))) (by
      intro n p hn _ _ _ d hd c _ r hr j
      simpa only [one_mul, add_comm r, unthresholdedSpectrumRisk] using
        unthresholded_coordinate_worstRisk_lower hn d (fun i => (hdpos hd i).le)
          ν hR.le j (hdpos hd j) c σsq (k+1) hr)
  refine ⟨m, hm, ?_⟩
  intro p c haspect hc
  filter_upwards [hrate c haspect hc] with n hlower
  intro d hd V hV
  apply (hlower d hd).trans
  apply le_iInf
  intro r
  apply le_iInf
  intro hr
  rw [← worstLearningRisk_singleton_eq_fixedCovariance d (fun i => (hdpos hd i).le)
    V hV ν R (c n) σsq (measurable_thresholdTikhonov (k+1) r 0)]
  exact iInf₂_le r hr

end Papers.arxiv_2612_42617
