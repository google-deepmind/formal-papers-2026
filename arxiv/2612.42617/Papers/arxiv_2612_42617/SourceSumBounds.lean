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

public import Papers.arxiv_2612_42617.SpectralBiasRotation
public import Papers.arxiv_2612_42617.DiagonalBias
public import Papers.arxiv_2612_42617.MeasurementErrorIdentities

/-! # Sum bounds for the minimum norm coefficient (Lemma E.7) -/

@[expose] public section

open Matrix
open scoped NNReal MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

variable {p : ℕ}

/-- Express the paper's coefficient in the latent eigenbasis, including at zero noise. -/
theorem canonicalPredictiveCoefficient_in_eigenbasis (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (U : Covariance p) (hU : U * Uᵀ = 1) (c : ℝ≥0) (θ : Feature p) :
    rotateFeature Uᵀ (canonicalPredictiveCoefficient (U * diagonal d * Uᵀ) c (rotateFeature U θ)) =
      canonicalPredictiveCoefficient (diagonal d) c θ := by
  have hD := posSemidef_diagonal_iff.mpr hd
  have hrot : (U * diagonal d * Uᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hD.mul_mul_conjTranspose_same U
  have hK := observedCovariance_posSemidef_of_nonneg hD c
  have hUT : Uᵀ * U = 1 := mul_eq_one_comm.mp hU
  have hcancel (M : Covariance p) : Uᵀ * (U * M) = M := by
    rw [← Matrix.mul_assoc, hUT, Matrix.one_mul]
  rw [(measurementParameters_eq_pinv hrot c _).1, (measurementParameters_eq_pinv hD c _).1,
    observedCovariance_orthogonal U hU]
  unfold covariancePinv
  rw [cfc_orthogonal_conjugation U hU hK.isHermitian]
  simp only [rotateFeature, WithLp.ofLp_toLp, mulVec_mulVec, Matrix.mul_assoc, hcancel, hUT,
    Matrix.mul_one]

/-- Projection at zero noise preserves the population bias. The old localized sum includes
exactly the extra squared mass in the null space times the regularization parameter. -/
theorem canonical_source_sums (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (c : ℝ≥0)
    (ν : ℝ) (w : Feature p) (q : ℕ) {r : ℝ} (hr : 0 < r) :
    let θ := diagonalSource d ν w
    let β := canonicalPredictiveCoefficient (diagonal d) c θ
    let b := sourceObserved d c ν w
    sourcePopulationBias q d c r β = sourcePopulationBias q d c r b ∧
    sourceLocalizedNorm d c r b = sourceLocalizedNorm d c r β +
      (if c = 0 then r * ∑ i, (if d i = 0 then (θ i)^2 else 0) else 0) := by
  intro θ β b
  rcases eq_zero_or_pos c with rfl | hc
  · have hβ (i : Fin p) : β i = if d i = 0 then 0 else θ i := by
      simpa only [β, canonicalPredictiveCoefficient, ite_true] using
        noiselessCoefficient_diagonal_apply d hd θ i
    have hb : b = θ := sourceObserved_zero d ν w
    rw [hb]
    constructor
    · apply Finset.sum_congr rfl
      intro i _
      rw [hβ]
      split_ifs with hz
      · simp [hz]
      · rfl
    · simp only [sourceLocalizedNorm, ite_true, NNReal.coe_zero, add_zero, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [hβ]
      split_ifs with hz
      · simp [hz]
        field_simp
      · simp
  · have he : β = b := by
      simp only [β, θ, b, canonicalPredictiveCoefficient, ite_eq_right hc.ne',
        sourceObserved_eq_predictive d hd hc]
    simp [he, hc.ne']

/-- The population sum is bounded by the localized sum for any coefficient and positive
iteration count. This gives the last inequality of E.7 directly at r = A c. -/
theorem sourcePopulationBias_le_localizedNorm {q : ℕ} (hq : 0 < q)
    (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) {c r : ℝ} (hc : 0 ≤ c) (hr : 0 < r)
    (β : Feature p) :
    sourcePopulationBias q d c r β ≤ sourceLocalizedNorm d c r β := by
  apply Finset.sum_le_sum
  intro i _
  let s := d i + c
  have hs : 0 ≤ s := add_nonneg (hd i) hc
  have hsr : 0 < s + r := by positivity
  have hratio : (r / (s + r)) ^ q ≤ r / (s + r) :=
    pow_le_of_le_one (by positivity) (div_le_one_of_le₀ (by linarith) hsr.le) hq.ne'
  change (s * β i ^ 2) * ((r / (s + r)) ^ q) ^ 2 ≤ r ^ 2 * β i ^ 2 / (s + r)
  calc
    _ ≤ ((s + r) * β i ^ 2) * (r / (s + r)) ^ 2 := by
      have hle : s ≤ s + r := by linarith
      gcongr
    _ = _ := by field_simp

/-- Lemma E.7 with explicit constants for the paper's coefficient in any eigenbasis.
Here t can be any positive scale, in particular the clean crossover. The third bound
includes the tie, the fourth holds for every c, and only the fourth needs 2q ≥ ν
beyond q ≥ 1. The final bound applies even when 0 < c < t. -/
theorem source_sum_bounds (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    {D A ν R t : ℝ} (hD : ∀ i, d i ≤ D) (U : Covariance p) (hU : U * Uᵀ = 1)
    (c : ℝ≥0) (hν : 1 ≤ ν) {q : ℕ} (hq : ν ≤ 2 * (q : ℝ))
    (hA : 0 < A) (ht : 0 < t) (w : Feature p) (hw : ‖w‖ ≤ R) :
    let θ := rotateFeature U (diagonalSource d ν w)
    let β := rotateFeature Uᵀ (canonicalPredictiveCoefficient (U * diagonal d * Uᵀ) c θ)
    let r := A * max t (c : ℝ)
    let noise := sourcePerturbationRate d c ν R
    sourceLocalizedNorm d c r β ≤ r * ((max 0 D) ^ (ν - 1) * R ^ 2) ∧
    (c : ℝ)^2 / r^2 * sourceLocalizedNorm d c r β ≤ noise ∧
    (t ≤ (c : ℝ) → sourceLocalizedNorm d c r β ≤ A^2 * noise) ∧
    sourcePopulationBias q d c (A * t) β ≤ A^ν * (R^2 * t^ν) ∧
    (0 < c → sourcePopulationBias q d c (A * c) β ≤ A^2 * noise) := by
  dsimp only
  rw [canonicalPredictiveCoefficient_in_eigenbasis d hd U hU]
  let r := A * max t (c : ℝ)
  have hr : 0 < r := mul_pos hA (ht.trans_le (le_max_left _ _))
  have hc : 0 ≤ (c : ℝ) := c.coe_nonneg
  have hloc (s : ℝ) (hs : 0 < s) :
      sourceLocalizedNorm d c s
        (canonicalPredictiveCoefficient (diagonal d) c (diagonalSource d ν w)) ≤
      sourceLocalizedNorm d c s (sourceObserved d c ν w) := by
    rw [(canonical_source_sums d hd c ν w q hs).2]
    apply le_add_of_nonneg_right
    split
    · exact mul_nonneg hs.le (Finset.sum_nonneg fun i _ => by split <;> positivity)
    · exact le_rfl
  have hmeas (hc' : 0 < (c : ℝ)) :=
    (hloc (A * c) (mul_pos hA hc')).trans (sourceLocalizedNorm_at_measurement d hd hc' hA hν w hw)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (hloc r hr).trans ((sourceLocalizedNorm_le_norm d hd hc hr _).trans
      (mul_le_mul_of_nonneg_left (sourceObserved_norm_sq_le d hd hD hc hν w hw) hr.le))
  · rw [← div_pow]
    exact (mul_le_mul_of_nonneg_left (hloc r hr) (sq_nonneg _)).trans
      (sourceLocalizedNorm_measurement_bound d hd hc hr hν w hw)
  · intro htc
    rw [max_eq_right htc]
    exact hmeas (ht.trans_le htc)
  · rw [(canonical_source_sums d hd c ν w q (mul_pos hA ht)).1]
    apply (sourcePopulationBias_clean_bound q d hd hc (mul_pos hA ht) hν hq w hw).trans_eq
    rw [Real.mul_rpow hA.le ht.le]
    ring
  · intro hc'
    have hqpos : 0 < q := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero] at hq
      linarith
    exact (sourcePopulationBias_le_localizedNorm hqpos d hd hc (mul_pos hA hc') _).trans
      (hmeas hc')

end Papers.arxiv_2612_42617
