/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! # Operator norm bounds for inverse differences and covariance congruences -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix
open scoped Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "M" => Matrix d d ℝ

private theorem triple_product_bound (A B C : M) {a b c : ℝ}
    (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) (hc : ‖C‖ ≤ c) : ‖A * B * C‖ ≤ a*b*c := by
  have h₁ := (l2_opNorm_mul A B).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg A).trans ha))
  exact (l2_opNorm_mul (A*B) C).trans
    (mul_le_mul h₁ hc (norm_nonneg _) ((norm_nonneg (A*B)).trans h₁))

/-- The inverse difference identity bounds the change by a product of the two inverse norms. -/
theorem inverse_sub_opNorm_le (T V : M) {K : ℝ} (hT : IsUnit T)
    (hV : IsUnit V) (hTi : ‖T⁻¹‖ ≤ K) (hVi : ‖V⁻¹‖ ≤ K) : ‖T⁻¹ - V⁻¹‖ ≤ K^2 * ‖T-V‖ := by
  rw [Matrix.inv_sub_inv (iff_of_true hT hV)]
  have h := triple_product_bound T⁻¹ (V-T) V⁻¹ hTi le_rfl hVi
  rw [norm_sub_rev V T] at h
  exact h.trans_eq (by ring)

/-- Changing the two outside factors and the middle matrix gives three terms. -/
theorem sandwich_sub_opNorm_le (W W' J J' : M) {w b : ℝ}
    (hW : ‖W‖ ≤ w) (hW' : ‖W'‖ ≤ w) (hJ : ‖J‖ ≤ b) (hJ' : ‖J'‖ ≤ b) :
    ‖W*J*W - W'*J'*W'‖ ≤ (2*w*b)*‖W-W'‖ + w^2*‖J-J'‖ := by
  have eqn : W*J*W - W'*J'*W' = (W-W')*J*W + W'*(J-J')*W + W'*J'*(W-W') := by
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [eqn]
  have h₁ := triple_product_bound (W-W') J W le_rfl hJ hW
  have h₂ := triple_product_bound W' (J-J') W hW' le_rfl hW
  have h₃ := triple_product_bound W' J' (W-W') hW' hJ' le_rfl
  apply (norm_add_le _ _).trans
  exact (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq (by ring)

/-- The three changes in H − sI + P contribute additively to its operator norm change. -/
theorem shifted_projector_sub_opNorm_le (H H' P P' : M) (s t : ℝ) :
    ‖(H - s • 1 + P) - (H' - t • 1 + P')‖ ≤ ‖H-H'‖ + |s-t| + ‖P-P'‖ := by
  have hone : ‖(1 : M)‖ ≤ 1 := by
    calc
      ‖(1 : M)‖ = ‖fun _ : d ↦ (1 : ℝ)‖ := by
        simpa only [diagonal_one] using l2_opNorm_diagonal (fun _ : d ↦ (1 : ℝ))
      _ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i ↦ by simp)
  have hs : ‖(s-t) • (1 : M)‖ ≤ |s-t| := by
    rw [norm_smul, Real.norm_eq_abs]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hone (abs_nonneg (s-t))
  have eqn : (H - s • 1 + P) - (H' - t • 1 + P') = (H-H') - (s-t) • 1 + (P-P') := by
    rw [sub_smul]
    abel
  rw [eqn]
  apply (norm_add_le _ _).trans
  exact add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl hs)) le_rfl

end Papers.arxiv_2612_50207
