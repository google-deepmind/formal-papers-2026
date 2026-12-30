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
import Papers.arxiv_2612_42617.SpectralUpperRate

/-! # Bias of unthresholded iterated Tikhonov

A supporting line for the scalar residual gives a lower bound for its
expected diagonal entry at the population eigenvalue. A source supported on
one clean eigenvector then gives the coordinate bias bound in Proposition 5.2. -/

@[expose] public section

open Matrix MeasureTheory
open scoped ENNReal NNReal MatrixOrder

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- The tangent to the residual at a nonnegative population eigenvalue is a
minorant throughout the nonnegative real axis, for every iteration order. -/
private theorem residual_affine_minorant (q : ℕ) {r s t : ℝ}
    (hr : 0 < r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (r / (s+r))^q * (1 - q / (s+r) * (t-s)) ≤ (r / (t+r))^q := by
  have hsr : 0 < s+r := by linarith
  have htr : 0 < t+r := by linarith
  let y := (s+r)/(t+r)
  have hy : 0 ≤ y := div_nonneg hsr.le htr.le
  have hinv : (s-t)/(s+r) ≤ y-1 := by
    dsimp [y]
    field_simp
    nlinarith [sq_nonneg (s-t)]
  have hlin : 1 - q/(s+r)*(t-s) ≤ 1 + q*(y-1) := by
    nlinarith only [mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg q),
      show (q:ℝ)/(s+r)*(t-s) = -((q:ℝ)*((s-t)/(s+r))) by ring]
  have hpow := hlin.trans (one_add_mul_sub_le_pow (by linarith : -1 ≤ y) q)
  calc
    _ ≤ (r/(s+r))^q*y^q := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by rw [← mul_pow]; congr 1; dsimp [y]; field_simp

private theorem coordinate_gain_le_affine (q : ℕ) {r s : ℝ} (hr : 0 < r)
    (hs : 0 ≤ s) {S : Covariance p} (hS : S.PosSemidef) (i : Fin p) :
    cfc (fun t => t * thresholdTikhonov q r 0 t) S i i ≤
      1 - (r/(s+r))^q + (r/(s+r))^q * (q/(s+r)) * (S i i-s) := by
  let A := (r/(s+r))^q
  let B := A*(q/(s+r))
  let h := hS.isHermitian
  let w (j : Fin p) := ((h.eigenvectorUnitary : Covariance p) i j)^2
  have hmass := coordinate_cfc_eq_spectral_sum h (fun _ => 1) i
  rw [cfc_const 1 S h.isSelfAdjoint] at hmass
  simp only [map_one, Matrix.one_apply_eq, mul_one] at hmass
  have hmean := coordinate_cfc_eq_spectral_sum h (fun t => t) i
  rw [cfc_id' ℝ S h.isSelfAdjoint] at hmean
  change 1 = ∑ j, w j at hmass
  change S i i = ∑ j, w j * h.eigenvalues j at hmean
  rw [coordinate_cfc_eq_spectral_sum h]
  calc
    _ ≤ ∑ j, (w j * (1-A-B*s) + (w j*h.eigenvalues j)*B) := by
      apply Finset.sum_le_sum
      intro j _
      have ht := hS.eigenvalues_nonneg j
      rw [thresholdTikhonov_response q hr, ite_eq_left ht]
      have hlin := residual_affine_minorant q hr hs ht
      have hgain : iteratedTikhonovResponse q r (h.eigenvalues j) ≤
          1-A-B*s+(h.eigenvalues j)*B := by
        dsimp [A,B,iteratedTikhonovResponse,h] at *
        linarith only [hlin]
      calc
        _ ≤ w j * (1-A-B*s+h.eigenvalues j*B) :=
          mul_le_mul_of_nonneg_left hgain (sq_nonneg _)
        _ = _ := by ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← hmass, ← hmean]
      dsimp [A,B]
      ring

/-- Population-coordinate residual after averaging over the Gaussian design. -/
theorem unthresholded_meanResidual_lower (hn : 0 < n) (s : Fin p → ℝ)
    (hs : ∀ j, 0 ≤ s j) (q : ℕ) {r : ℝ} (hr : 0 < r) (i : Fin p) :
    (r/(s i+r))^q ≤ 1-gaussianMeanGain n s (thresholdTikhonov q r 0) i := by
  let ρ := gaussianRows n (diagonal s)
  let g (X : Design n p) := cfc (fun t => t*thresholdTikhonov q r 0 t) (sampleCovariance X) i i
  let A := (r/(s i+r))^q
  let B := A*((q:ℝ)/(s i+r))
  change A ≤ 1-∫ X, g X ∂ρ
  by_cases hg : Integrable g ρ
  · have hd : Integrable (fun X : Design n p => sampleCovariance X i i) ρ :=
      integrable_sampleCovariance_diag_gaussianRows n s i
    have hlin : Integrable (fun X : Design n p => (1-A)+B*(sampleCovariance X i i-s i)) ρ :=
      (integrable_const _).add ((hd.sub (integrable_const _)).const_mul B)
    have hle := integral_mono hg hlin
      (fun X => coordinate_gain_le_affine q hr (hs i) (sampleCovariance_posSemidef X) i)
    have hsub : Integrable (fun X : Design n p => sampleCovariance X i i - s i) ρ :=
      hd.sub (integrable_const _)
    have hmul : Integrable (fun X : Design n p => B*(sampleCovariance X i i-s i)) ρ :=
      hsub.const_mul B
    rw [integral_add (integrable_const (1-A)) hmul, integral_const_mul,
      integral_sub hd (integrable_const (s i))] at hle
    have hmean : (∫ X : Design n p, sampleCovariance X i i ∂ρ) = s i :=
      integral_sampleCovariance_diag_gaussianRows hn hs i
    simp [hmean] at hle
    linarith
  · rw [integral_undef hg, sub_zero]
    exact pow_le_one₀ (div_nonneg hr.le (by linarith [hs i]))
      ((div_le_one (by linarith [hs i])).mpr (by linarith [hs i]))

/-- For each clean eigenvalue, a single-coordinate source witnesses the
unthresholded bias lower bound. This holds at each fixed orthogonal orientation. -/
theorem unthresholded_coordinate_risk_lower (hn : 0 < n) (d : Fin p → ℝ)
    (hd : ∀ i, 0 ≤ d i) (U : Covariance p) (hU : U * Uᵀ = 1) (ν R : ℝ)
    (i : Fin p) (hi : 0 < d i) (c σsq : ℝ≥0) (q : ℕ) {r : ℝ} (hr : 0 < r)
    {μ : Measure (LatentTraining n p)} (hadm : AdmissibleTraining μ (U * diagonal d * Uᵀ) c σsq) :
    let θ := diagonalSource d ν (EuclideanSpace.single i R)
    ENNReal.ofReal (R^2 * d i^(ν+1)/((c : ℝ)+d i) * (r/((c : ℝ)+d i+r))^(2*q)) ≤
      modelLearningRisk (observedTrainingLaw μ (rotateFeature U θ)) (U*diagonal d*Uᵀ) c
        (rotateFeature U θ) (spectralEstimator (thresholdTikhonov q r 0)) := by
  intro θ
  let f := thresholdTikhonov q r 0
  let s (j : Fin p) := (c : ℝ)+d j
  let g := gaussianMeanGain n s f
  let v := ((σsq : ℝ) + measurementLoss (diagonal d) c θ)/n
  let e := instanceCoordinateEnergy d θ c
  have hs j : 0 ≤ s j := add_nonneg c.val_nonneg (hd j)
  have he j : 0 ≤ e j := by dsimp [e,instanceCoordinateEnergy]; positivity [hd j]
  have hv : 0 ≤ v := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply add_nonneg σsq.val_nonneg
    rcases eq_zero_or_pos c with rfl | hc
    · simp
    · rw [measurementLoss_diagonal_eq_sum d hd hc]
      exact Finset.sum_nonneg fun j _ => by positivity [hd j]
  have hei : e i = R^2 * d i^(ν+1)/((c : ℝ)+d i) := by
    dsimp [e,instanceCoordinateEnergy,θ,diagonalSource]
    simp only [Pi.single_eq_same, mul_pow]
    have hpow : d i^2*(d i ^ ((ν-1)/2))^2 = d i^(ν+1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast (d i ^ _), ← Real.rpow_mul hi.le,
        ← Real.rpow_add hi]
      congr 1
      push_cast
      ring
    rw [add_comm (d i), ← hpow]
    ring
  have hres := unthresholded_meanResidual_lower hn s hs q hr i
  have hpow : (r/(s i+r))^(2*q) ≤ (1-g i)^2 := by
    rw [Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (div_nonneg hr.le (add_nonneg (hs i) hr.le)) _) hres 2
  have hsum : e i * (1-g i)^2 ≤ ∑ j, (e j*(1-g j)^2 + v*(g j)^2) := by
    refine (le_add_of_nonneg_right (mul_nonneg hv (sq_nonneg (g i)))).trans ?_
    exact Finset.single_le_sum (f := fun j => e j*(1-g j)^2 + v*(g j)^2)
      (fun j _ => add_nonneg (mul_nonneg (he j) (sq_nonneg _)) (mul_nonneg hv (sq_nonneg _)))
      (Finset.mem_univ i)
  rw [← hei]
  exact (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hpow (he i)).trans hsum)).trans
    (fixedInstance_meanGain_risk_lower hn d hd U hU θ c σsq hadm
      (measurable_thresholdTikhonov q r 0))

/-- The same coordinate gives a lower bound on the worst risk at a singleton
spectrum, including ordinary ridge at iteration order one. -/
theorem unthresholded_coordinate_worstRisk_lower (hn : 0 < n) (d : Fin p → ℝ)
    (hd : ∀ i, 0 ≤ d i) (ν : ℝ) {R : ℝ} (hR : 0 ≤ R) (i : Fin p) (hi : 0 < d i)
    (c σsq : ℝ≥0) (q : ℕ) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (R^2 * d i^(ν+1)/((c : ℝ)+d i) * (r/((c : ℝ)+d i+r))^(2*q)) ≤
      worstLearningRisk (n := n) {d} ν R c σsq (spectralEstimator (thresholdTikhonov q r 0)) := by
  let D := (1 : Covariance p)*diagonal d*(1 : Covariance p)ᵀ
  have hadm := gaussianLatentLaw_admissible n D c σsq
  have hb := unthresholded_coordinate_risk_lower hn d hd 1 (by simp) ν R i hi c σsq q hr hadm
  apply hb.trans
  apply modelLearningRisk_le_worstLearningRisk _ hadm
  exact ⟨d, rfl, hd, 1, EuclideanSpace.single i R, by simp,
    by simp [Real.norm_eq_abs, abs_of_nonneg hR], rfl, rfl⟩

end Papers.arxiv_2612_42617
