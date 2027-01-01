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

public import Papers.arxiv_2612_42617.GaussianNet
public import Papers.arxiv_2612_42617.GoodEventVariance

/-! # Exponential cutoff bound for the sample covariance on weak coordinates -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ENNReal NNReal

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- Masking the strong coordinates leaves population eigenvalues at most twice the noise level. -/
theorem norm_weak_observedCovariance_le (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (c : ℝ≥0) :
    let M := tailMask (strongCoordinates d c)
    ‖M * observedCovariance (diagonal d) c * M‖ ≤ 2 * c := by
  dsimp only
  simp only [tailMask, observedCovariance, isotropicCovariance, smul_one_eq_diagonal,
    diagonal_add, diagonal_mul_diagonal, l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  by_cases hi : (c : ℝ) < d i
  · simp [strongCoordinates, hi, c.coe_nonneg]
  · simp only [strongCoordinates, Finset.mem_filter, Finset.mem_univ, true_and, hi, ↓reduceIte,
      one_mul, mul_one]
    rw [Real.norm_of_nonneg (add_nonneg (hd i) c.coe_nonneg)]
    linarith

/-- The exceptional weak-block event in the finite-sample variance decomposition has
probability at most e⁻ⁿ at the conservative cutoff b ≥ 52 + 144φ. -/
theorem gaussianRows_weakBlock_tail (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (c : ℝ≥0)
    (hn : 0 < n) {φ b : ℝ} (hp : (p : ℝ) / n ≤ φ) (hb : 52 + 144 * φ ≤ b) :
    let K := observedCovariance (diagonal d) c
    let M := tailMask (strongCoordinates d c)
    gaussianRows n K {X | 0 < c ∧ b * c ≤ ‖M * sampleCovariance X * M‖} ≤
      ENNReal.ofReal (Real.exp (-(n : ℝ))) := by
  let K := observedCovariance (diagonal d) c
  let M := tailMask (strongCoordinates d c)
  let B := M * K * M
  have hφ : 0 ≤ φ := (div_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg n)).trans hp
  have hM : Mᵀ = M := diagonal_transpose _
  have hK : K.PosSemidef := observedCovariance_posSemidef_of_nonneg
    (posSemidef_diagonal_iff.mpr hd) c
  have hB : B.PosSemidef := by
    simpa only [B, conjTranspose_eq_transpose_of_trivial, hM] using hK.mul_mul_conjTranspose_same M
  have hnorm : ‖B‖ ≤ 2 * (c : ℝ) := norm_weak_observedCovariance_le d hd c
  have hmap : (gaussianRows n K).map (transformRows M) = gaussianRows n B := by
    rw [gaussianRows_map_transformRows n M hK, hM]
  have ht := gaussianRows_sampleCovariance_exponential_tail hn hB hp
  have hset : MeasurableSet {Z : Design n p | (25 + 72 * φ) * ‖B‖ < ‖sampleCovariance Z‖} :=
    measurableSet_lt measurable_const continuous_sampleCovariance.norm.measurable
  rw [← hmap, Measure.map_apply (continuous_transformRows _).measurable hset] at ht
  refine (measure_mono ?_).trans ht
  intro X hX
  obtain ⟨hc, hgap⟩ := hX
  change (25 + 72 * φ) * ‖B‖ < ‖sampleCovariance (transformRows M X)‖
  rw [sampleCovariance_transformRows, hM]
  refine lt_of_lt_of_le ?_ hgap
  have hc' : 0 < (c : ℝ) := hc
  calc (25 + 72 * φ) * ‖B‖ ≤ (25 + 72 * φ) * (2 * c) := by gcongr
       _ < (52 + 144 * φ) * c := by nlinarith
       _ ≤ b * c := mul_le_mul_of_nonneg_right hb c.coe_nonneg

end Papers.arxiv_2612_42617
