/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.RidgeMatrixBounds
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-! # Marginal traces of the inverse ridge normalization matrix -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Matrix WithLp
open scoped MatrixOrder Matrix.Norms.L2Operator

private theorem normalized_trace_le {d : ℕ} (n : ℕ) (A : Matrix (Fin d) (Fin d) ℝ)
    {x : ℝ} (hA : ‖A‖ ≤ 1 / x) :
    A.trace / n ≤ (d : ℝ) / (n * x) := by
  have hd (i : Fin d) : A i i ≤ 1 / x := by
    let e := EuclideanSpace.single i (1 : ℝ)
    let z := toLp 2 (A *ᵥ ofLp e)
    have h₁ : |z i| ≤ ‖z‖ := PiLp.norm_apply_le z i
    have h₂ : ‖z‖ ≤ ‖A‖ * ‖e‖ := A.l2_opNorm_mulVec e
    have h₃ : |A i i| ≤ ‖A‖ := by
      simpa [e, z, EuclideanSpace.single, PiLp.ofLp_single, PiLp.norm_single] using h₁.trans h₂
    exact (le_abs_self _).trans (h₃.trans hA)
  calc
    A.trace / n ≤ (∑ _ : Fin d, 1 / x) / n :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ hd i) (Nat.cast_nonneg n)
    _ = _ := by simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- Each block of the inverse ridge metric is bounded using its own penalty.
The trace divisor may differ from both block dimensions. -/
theorem ridgeMetric_inverse_trace_bounds {p q : ℕ} (n : ℕ)
    (S : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) (hS : S.PosSemidef)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
    ((B⁻¹).submatrix Sum.inl Sum.inl).trace / n ≤ (p : ℝ) / (n * x) ∧
      ((B⁻¹).submatrix Sum.inr Sum.inr).trace / n ≤ (q : ℝ) / (n * y) := by
  let A := S.toBlocks₁₁ + x • 1
  let D := S.toBlocks₂₂ + y • 1
  have hA : x • 1 ≤ A := le_add_of_nonneg_left (hS.submatrix Sum.inl).nonneg
  have hD : y • 1 ≤ D := le_add_of_nonneg_left (hS.submatrix Sum.inr).nonneg
  obtain ⟨hAx, hnormA⟩ := posDef_and_inverse_norm_of_lower_bound A hx hA
  obtain ⟨hDy, hnormD⟩ := posDef_and_inverse_norm_of_lower_bound D hy hD
  have hi : (fromBlocks A 0 0 D)⁻¹ = fromBlocks A⁻¹ 0 0 D⁻¹ := by
    simpa only [Matrix.mul_zero, Matrix.zero_mul, neg_zero] using
      inv_fromBlocks_zero₂₁_of_isUnit_iff A 0 D ⟨fun _ ↦ hDy.isUnit, fun _ ↦ hAx.isUnit⟩
  change (((fromBlocks A 0 0 D)⁻¹).submatrix Sum.inl Sum.inl).trace / n ≤ _ ∧
    (((fromBlocks A 0 0 D)⁻¹).submatrix Sum.inr Sum.inr).trace / n ≤ _
  rw [hi]
  exact ⟨normalized_trace_le n A⁻¹ hnormA, normalized_trace_le n D⁻¹ hnormD⟩

end Papers.arxiv_2612_50207.SphericalDesign
