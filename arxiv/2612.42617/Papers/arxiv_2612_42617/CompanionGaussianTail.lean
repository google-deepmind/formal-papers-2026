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

public import Papers.arxiv_2612_42617.CompanionColumnRank
public import Papers.arxiv_2612_42617.GaussianNet
public import Papers.arxiv_2612_42617.SpectralCutoffCount

/-! # A Gaussian norm cutoff for unweighted tail companions -/

@[expose] public section

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- The unit-weight tail companion uses the coordinate projection off the head. -/
theorem tailCompanion_one_eq_mask (X : Matrix (Fin n) (Fin p) ℝ)
    (t : ℝ) (H : Finset (Fin p)) :
    tailCompanion X t (fun _ => 1) H = t • (X * tailMask H * Xᵀ) := by
  ext a b
  simp only [tailCompanion, weightedCompanion, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, vecMulVec_apply, Matrix.col_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ H <;> simp [tailMask, ← Matrix.mul_apply, Matrix.mul_diagonal, hj]

/-- Every unit-weight tail companion is bounded by the full sample covariance in norm. -/
theorem norm_tailCompanion_one_le_sampleCovariance (X : Design n p) (H : Finset (Fin p)) :
    ‖tailCompanion (designMatrix X) (n : ℝ)⁻¹ (fun _ => 1) H‖ ≤ ‖sampleCovariance X‖ := by
  let Y := designMatrix X
  have hmask : ‖tailMask H‖ ≤ 1 := by
    rw [tailMask, l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    by_cases hj : j ∈ H <;> simp [hj]
  have hYT : ‖Yᵀ‖ = ‖Y‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose Y
  have hmul : ‖Y * tailMask H‖ ≤ ‖Y‖ := by
    simpa using (l2_opNorm_mul Y (tailMask H)).trans
      (mul_le_mul_of_nonneg_left hmask (norm_nonneg Y))
  rw [tailCompanion_one_eq_mask, norm_smul, norm_sampleCovariance_eq_designNorm, div_eq_inv_mul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹), pow_two]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (l2_opNorm_mul (Y * tailMask H) Yᵀ).trans
    (mul_le_mul hmul hYT.le (norm_nonneg _) (norm_nonneg _))

/-- One exceptional event of mass at most e⁻ⁿ controls every head set simultaneously. -/
theorem gaussianRows_all_tailCompanion_exponential_tail (hn : 0 < n) {φ K : ℝ}
    (hp : (p : ℝ) / n ≤ φ) (hK : 26 + 72 * φ ≤ K) :
    gaussianRows n (1 : Covariance p) {X : Design n p | ∃ H : Finset (Fin p),
      K ≤ ‖tailCompanion (designMatrix X) (n : ℝ)⁻¹ (fun _ => 1) H‖} ≤
      ENNReal.ofReal (Real.exp (-(n : ℝ))) := by
  have hφ := (div_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg n)).trans hp
  have htail := (gaussian_standard_design_cutoff hn hφ hp).2
  refine (measure_mono ?_).trans htail
  intro X hX
  obtain ⟨H, hH⟩ := hX
  change (52 + 144 * φ) / 2 ≤ ‖designMatrix X‖ ^ 2 / n
  rw [← norm_sampleCovariance_eq_designNorm]
  exact (show (52 + 144 * φ) / 2 ≤ K by linarith).trans
    (hH.trans (norm_tailCompanion_one_le_sampleCovariance X H))

/-- Exponential norm tail for a fixed deterministic set of omitted columns. -/
theorem gaussianRows_tailCompanion_exponential_tail (hn : 0 < n) {φ K : ℝ}
    (hp : (p : ℝ) / n ≤ φ) (hK : 26 + 72 * φ ≤ K) (H : Finset (Fin p)) :
    gaussianRows n (1 : Covariance p) {X : Design n p |
      K ≤ ‖tailCompanion (designMatrix X) (n : ℝ)⁻¹ (fun _ => 1) H‖} ≤
      ENNReal.ofReal (Real.exp (-(n : ℝ))) := by
  refine (measure_mono ?_).trans (gaussianRows_all_tailCompanion_exponential_tail hn hp hK)
  exact fun _ hX => ⟨H, hX⟩

end Papers.arxiv_2612_42617
