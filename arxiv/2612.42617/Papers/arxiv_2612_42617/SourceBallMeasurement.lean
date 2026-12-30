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

public import Papers.arxiv_2612_42617.InstanceSource
public import Papers.arxiv_2612_42617.MeasurementErrorIdentities
public import Papers.arxiv_2612_42617.WeakDirectionRate

/-! # The measurement term over a source ball

All coordinates are taken in an orthonormal eigenbasis of the latent covariance.
The identity after Theorem 4.3 concerns the noise functional alone. It does not
interchange an infimum over filters with a supremum over signals.
-/

@[expose] public section

open Matrix
open scoped NNReal

namespace Papers.arxiv_2612_42617

variable {p : ℕ}

/-- The coordinate sum and the Moore–Penrose expression, including c = 0. -/
theorem instancePerturbationRate_eq_pinv (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (θ : Feature p) (c : ℝ≥0) :
    let A := covariancePinv (observedCovariance (diagonal d) c)
    let β := WithLp.toLp 2 ((A * diagonal d) *ᵥ θ.ofLp)
    instancePerturbationRate d θ c = (c : ℝ)^2 * quadraticLoss A β := by
  rcases eq_zero_or_pos c with rfl | hc
  · simp
  · dsimp only
    rw [covariancePinv_eq_inv (observedCovariance_posDef (posSemidef_diagonal_iff.mpr hd) hc)]
    exact instancePerturbationRate_eq_quadraticLoss d hd θ hc

/-- Every individual signal in the latent source ball satisfies the upper bound. -/
theorem instancePerturbationRate_le_source (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (c : ℝ≥0) {ν R : ℝ} (hν : 1 ≤ ν) (w : Feature p) (hw : ‖w‖ ≤ R) :
    instancePerturbationRate d (diagonalSource d ν w) c ≤ sourcePerturbationRate d c ν R := by
  refine le_of_eq_of_le ?_ (sourceCutoff_measurement_bound d hd (NNReal.coe_nonneg c) hν w hw)
  rcases eq_zero_or_pos c with rfl | hc
  · simp
  · apply Finset.sum_congr rfl
    intro i _
    have hc' : (c : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hc).ne'
    have hden : 0 < d i + (c : ℝ) := add_pos_of_nonneg_of_pos (hd i) hc
    simp only [sourceObserved, ite_eq_right hc', WithLp.ofLp_toLp]
    field_simp

/-- The optimum is attained. For a positive optimum, take a source witness
of norm R along a maximizing eigenvector. The zero vector suffices otherwise. -/
theorem sourcePerturbationRate_isGreatest (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (c : ℝ≥0) {ν R : ℝ} (hν : 1 ≤ ν) (hR : 0 ≤ R) :
    IsGreatest {v : ℝ | ∃ w : Feature p, ‖w‖ ≤ R ∧
      instancePerturbationRate d (diagonalSource d ν w) c = v}
      (sourcePerturbationRate d c ν R) := by
  constructor
  · have hnn : 0 ≤ sourcePerturbationRate d c ν R :=
      mul_nonneg (sq_nonneg _) (NNReal.coe_nonneg _)
    rcases hnn.eq_or_lt with hz | hp
    · refine ⟨0, by simpa using hR, ?_⟩
      simp [← hz, instancePerturbationRate, diagonalSource]
    obtain ⟨k, hk, hmax⟩ := exists_positive_perturbation_pivot d hd c hν hp
    refine ⟨EuclideanSpace.single k R, by simp [Real.norm_eq_abs, abs_of_nonneg hR], ?_⟩
    rw [diagonalSource_single, instancePerturbationRate, Finset.sum_eq_single k, hmax]
    · have hs : (d k ^ ((ν - 1) / 2)) ^ 2 = d k ^ (ν - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk.le]
        norm_num
      have hex : d k ^ 2 * d k ^ (ν - 1) = d k ^ (ν + 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hk]
        congr 1
        push_cast
        ring
      simp only [PiLp.single_eq_same, mul_pow, hs]
      rw [← hex]
      ring
    · intro i _ hi
      simp [hi]
    · simp
  · rintro _ ⟨w, hw, rfl⟩
    exact instancePerturbationRate_le_source d hd c hν w hw

/-- Exact equality after Theorem 4.3 for every nonnegative spectrum. -/
theorem sourcePerturbationRate_eq_sup_instance (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (c : ℝ≥0) {ν R : ℝ} (hν : 1 ≤ ν) (hR : 0 ≤ R) :
    sourcePerturbationRate d c ν R =
      sSup {v : ℝ | ∃ w : Feature p, ‖w‖ ≤ R ∧
        instancePerturbationRate d (diagonalSource d ν w) c = v} :=
  (sourcePerturbationRate_isGreatest d hd c hν hR).csSup_eq.symm

end Papers.arxiv_2612_42617
