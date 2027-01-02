/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BulkResolventTraces
import Mathlib.Tactic

/-! # Block kernels for quadratic forms of an omitted Gaussian row -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {p q r : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "M" => Matrix I I ℝ

/-- The first view has index zero and the second view has index one. -/
def bulkViewIndex : I → Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)

/-- Orthogonal projection onto the coordinates of a single view. -/
noncomputable def bulkViewProjection (a : Fin 2) : M :=
  diagonal fun i ↦ if bulkViewIndex i = a then 1 else 0

/-- Retain block (a,b) of K, extending it by zero on the other coordinates. -/
noncomputable def bulkBlockKernel (a b : Fin 2) (K : M) : M :=
  bulkViewProjection a * K * bulkViewProjection b

theorem bulkBlockKernel_apply (a b : Fin 2) (K : M) (i j : I) :
    bulkBlockKernel a b K i j =
      (if bulkViewIndex i = a then 1 else 0) * K i j * (if bulkViewIndex j = b then 1 else 0) := by
  simp only [bulkBlockKernel, bulkViewProjection, mul_diagonal, diagonal_mul]

/-- The two diagonal kernels have the original block traces. Both cross kernels have trace zero. -/
theorem bulkBlockKernel_trace (a b : Fin 2) (K : M) :
    (bulkBlockKernel a b K).trace =
      if a=b then (if a=0 then K.toBlocks₁₁.trace else K.toBlocks₂₂.trace) else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [trace, diag, Fintype.sum_sum_type, bulkBlockKernel_apply, bulkViewIndex,
      toBlocks₁₁, toBlocks₂₂]

private theorem bulkViewProjection_norm_le (a : Fin 2) : ‖bulkViewProjection (p := p) (q := q) a‖ ≤ 1 := by
  rw [bulkViewProjection, l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).2
  intro i
  split <;> simp

/-- Restriction to a block does not increase the Euclidean operator norm. -/
theorem bulkBlockKernel_norm_le (a b : Fin 2) (K : M) : ‖bulkBlockKernel a b K‖ ≤ ‖K‖ := by
  calc
    _ ≤ ‖bulkViewProjection a * K‖ * ‖bulkViewProjection b‖ := l2_opNorm_mul _ _
    _ ≤ ‖bulkViewProjection a * K‖ * 1 := by gcongr; exact bulkViewProjection_norm_le _
    _ ≤ ‖bulkViewProjection a‖ * ‖K‖ := by simpa using l2_opNorm_mul (bulkViewProjection a) K
    _ ≤ 1 * ‖K‖ := by gcongr; exact bulkViewProjection_norm_le _
    _ = _ := one_mul _

theorem measurable_bulkBlockKernel (a b : Fin 2) : Measurable (bulkBlockKernel (p := p) (q := q) a b) := by
  apply Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  simp only [bulkBlockKernel_apply]
  fun_prop

/-- The inverse bulk pencil is Borel in the retained data, with any fixed divisor. -/
theorem measurable_bulkShiftedPencil_inv (p q r n : ℕ) (x y t : ℝ) :
    Measurable (fun Z : Matrix (Fin r) (Fin p ⊕ Fin q) ℝ ↦ (bulkShiftedPencil n Z x y t)⁻¹) := by
  have hi : Measurable (fun A : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ ↦ A⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact (continuous_id.matrix_det.measurable.inv).smul continuous_id.matrix_adjugate.measurable
  apply hi.comp
  apply Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  cases i <;> cases j <;>
    simp [bulkShiftedPencil, bulkGram, ridgeMatrix, ridgeCrossMatrix, toBlocks₁₁, toBlocks₂₂,
      toBlocks₁₂, toBlocks₂₁, Matrix.mul_apply, smul_eq_mul] <;> fun_prop

/-- At t ≥ 1 the inverse bound is uniform in the data matrix, including after deleting a row. -/
theorem bulkShiftedPencil_inv_norm_le (n : ℕ) (Z : Matrix (Fin r) I ℝ) {x y ℓ t : ℝ}
    (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) (ht : 1 ≤ t) :
    ‖(bulkShiftedPencil n Z x y t)⁻¹‖ ≤ (t*ℓ)⁻¹ := by
  simpa only [one_div] using (posDef_and_inverse_norm_of_lower_bound _
    (mul_pos (zero_lt_one.trans_le ht) hℓ) (bulkShiftedPencil_lower_bound n Z hx hy ht)).2

end Papers.arxiv_2612_50207.SphericalDesign
