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

public import Papers.arxiv_2612_42617.TraceRankNorm
public import Papers.arxiv_2612_42617.ResolventOperatorNorm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Papers.arxiv_2612_42617.GoodEventBias

/-! # Finite-rank changes in normalized resolvent traces -/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2612_42617

variable {n : ℕ}

/-- The normalized trace of the resolvent with the manuscript's sign convention. -/
noncomputable def normalizedResolventTrace {𝕜 : Type*} [Field 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (z : 𝕜) : 𝕜 :=
  (A - z • 1)⁻¹.trace / n

@[simp] theorem normalizedResolventTrace_neg_one (A : Covariance n) :
    normalizedResolventTrace A (-1) = (A+1)⁻¹.trace / n := by
  simp [normalizedResolventTrace]

/-- Inversion preserves the rank of a difference of two invertible matrices.
Writing the second resolvent identity with the opposite sign on its left
factor keeps the same subtraction order on both sides. -/
theorem rank_inv_sub_inv {𝕜 : Type*} [Field 𝕜] {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : IsUnit A) (hB : IsUnit B) : (A⁻¹-B⁻¹).rank = (A-B).rank := by
  have hinvA : IsUnit A⁻¹.det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hA).inv
  have hinvB : IsUnit B⁻¹.det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hB).inv
  have hneg : IsUnit (-A⁻¹).det := (Matrix.isUnit_iff_isUnit_det _).mp
    (((Matrix.isUnit_iff_isUnit_det _).mpr hinvA).neg)
  have hmiddle : A⁻¹ * (B-A) = (-A⁻¹) * (A-B) := by rw [neg_mul, ← mul_neg, neg_sub]
  rw [Matrix.inv_sub_inv (iff_of_true hA hB), hmiddle,
    rank_mul_eq_left_of_isUnit_det _ _ hinvB, rank_mul_eq_right_of_isUnit_det _ _ hneg]

/-- A bound on the operator norm of a resolvent difference gives a normalized
trace bound with a factor equal to the rank of the perturbation divided by n. -/
private theorem normalizedResolventTrace_sub_le_of_norm {𝕜 : Type*} [RCLike 𝕜]
    {A B : Matrix (Fin n) (Fin n) 𝕜} {z : 𝕜} {L : ℝ}
    (hA : IsUnit (A - z • 1)) (hB : IsUnit (B - z • 1))
    (h : ‖(A - z • 1)⁻¹ - (B - z • 1)⁻¹‖ ≤ L) :
    ‖normalizedResolventTrace A z - normalizedResolventTrace B z‖ ≤
      (A-B).rank/n*L := by
  have hr : ((A-z • 1)⁻¹-(B-z • 1)⁻¹).rank = (A-B).rank := by
    rw [rank_inv_sub_inv hA hB, sub_sub_sub_cancel_right]
  have htrace := norm_trace_le_rank_mul_opNorm ((A-z • 1)⁻¹-(B-z • 1)⁻¹)
  rw [hr] at htrace
  unfold normalizedResolventTrace
  rw [← sub_div, ← trace_sub, norm_div, RCLike.norm_natCast, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (htrace.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))) (Nat.cast_nonneg n)

/-- The same normalized trace is controlled by the full difference norm, since
the rank cannot exceed the ambient dimension. -/
private theorem normalizedResolventTrace_sub_le_full {𝕜 : Type*} [RCLike 𝕜]
    {A B : Matrix (Fin n) (Fin n) 𝕜} {z : 𝕜} {L : ℝ}
    (hA : IsUnit (A - z • 1)) (hB : IsUnit (B - z • 1))
    (h : ‖(A - z • 1)⁻¹ - (B - z • 1)⁻¹‖ ≤ L) :
    ‖normalizedResolventTrace A z - normalizedResolventTrace B z‖ ≤ L := by
  have hfrac : ((A-B).rank : ℝ)/n ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (A-B).rank_le_width) (Nat.cast_nonneg n)
  exact (normalizedResolventTrace_sub_le_of_norm hA hB h).trans
    (mul_le_of_le_one_left ((norm_nonneg _).trans h) hfrac)

/-- The normalized resolvent trace changes by at most rank(A−B)/(n Im z).
The centered resolvent bound gives constant one even for noncommuting matrices. -/
theorem normalizedResolventTrace_rank_bound {A B : Matrix (Fin n) (Fin n) ℂ} {z : ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hz : 0 < z.im) :
    ‖normalizedResolventTrace A z - normalizedResolventTrace B z‖ ≤ (A-B).rank/(n*z.im) := by
  simpa only [one_div, ← div_eq_mul_inv, div_div] using normalizedResolventTrace_sub_le_of_norm
    (hermitian_shift_isUnit hA hz) (hermitian_shift_isUnit hB hz)
    (norm_hermitian_resolvent_sub_resolvent_le hA hB hz)

/-- The inequality with the factor π printed in the paper. -/
theorem normalizedResolventTrace_rank_bound_pi {A B : Matrix (Fin n) (Fin n) ℂ} {z : ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hz : 0 < z.im) :
    ‖normalizedResolventTrace A z - normalizedResolventTrace B z‖ ≤
      Real.pi*(A-B).rank/(n*z.im) := by
  refine (normalizedResolventTrace_rank_bound hA hB hz).trans ?_
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _)
    (by linarith only [Real.two_le_pi])) (mul_nonneg (Nat.cast_nonneg n) hz.le)

/-- At the negative real parameter −1, each resolvent is a positive contraction. -/
theorem normalizedResolventTrace_neg_one_rank_bound {A B : Covariance n}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    |normalizedResolventTrace A (-1) - normalizedResolventTrace B (-1)| ≤ (A-B).rank/n := by
  have hshift (C : Covariance n) : C-(-1 : ℝ) • 1 = C+1 := by simp
  have hu (C : Covariance n) (hC : C.PosSemidef) : IsUnit (C-(-1 : ℝ) • 1) := by
    rw [hshift]; exact psd_add_one_isUnit hC
  have h := normalizedResolventTrace_sub_le_of_norm (hu A hA) (hu B hB)
    (L := 1) (by simpa only [hshift] using norm_psd_add_one_inv_sub_inv_le_one hA hB)
  simpa only [mul_one, Real.norm_eq_abs] using h

/-- Continuity in operator norm controls the part of a perturbation of full rank.
The two inverse factors enter through the second resolvent identity. -/
private theorem normalizedResolventTrace_sub_le_of_matrix_norm {𝕜 : Type*} [RCLike 𝕜]
    {A B : Matrix (Fin n) (Fin n) 𝕜} {z : 𝕜} {K : ℝ}
    (hA : IsUnit (A - z • 1)) (hB : IsUnit (B - z • 1))
    (hRA : ‖(A - z • 1)⁻¹‖ ≤ K) (hRB : ‖(B - z • 1)⁻¹‖ ≤ K) :
    ‖normalizedResolventTrace A z - normalizedResolventTrace B z‖ ≤ ‖A-B‖ * K^2 := by
  have hK : 0 ≤ K := (norm_nonneg _).trans hRA
  apply normalizedResolventTrace_sub_le_full hA hB
  rw [Matrix.inv_sub_inv (iff_of_true hA hB), sub_sub_sub_cancel_right]
  calc
    _ ≤ (‖(A-z • 1)⁻¹‖*‖B-A‖)*‖(B-z • 1)⁻¹‖ :=
      (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _))
    _ ≤ (K*‖B-A‖)*K := by gcongr
    _ = _ := by rw [norm_sub_rev B A]; ring

theorem normalizedResolventTrace_opNorm_bound {A B : Matrix (Fin n) (Fin n) ℂ} {z : ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hz : 0 < z.im) :
    ‖normalizedResolventTrace A z - normalizedResolventTrace B z‖ ≤ ‖A-B‖/z.im^2 := by
  simpa only [one_div, inv_pow, div_eq_mul_inv,
    one_mul] using normalizedResolventTrace_sub_le_of_matrix_norm
    (hermitian_shift_isUnit hA hz) (hermitian_shift_isUnit hB hz)
    (norm_hermitian_resolvent_le hA hz) (norm_hermitian_resolvent_le hB hz)

theorem normalizedResolventTrace_neg_one_opNorm_bound {A B : Covariance n}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    |normalizedResolventTrace A (-1) - normalizedResolventTrace B (-1)| ≤ ‖A-B‖ := by
  have hu (C : Covariance n) (hC : C.PosSemidef) : IsUnit (C-(-1 : ℝ) • 1) := by
    simpa using psd_add_one_isUnit hC
  have hR (C : Covariance n) (hC : C.PosSemidef) : ‖(C-(-1 : ℝ) • 1)⁻¹‖ ≤ 1 := by
    simpa [regularizedPopulation] using populationResolvent_norm_le_one hC (r := 1) zero_lt_one
  simpa only [one_pow, mul_one, Real.norm_eq_abs] using
    normalizedResolventTrace_sub_le_of_matrix_norm (hu A hA) (hu B hB) (hR A hA) (hR B hB)

end Papers.arxiv_2612_42617
