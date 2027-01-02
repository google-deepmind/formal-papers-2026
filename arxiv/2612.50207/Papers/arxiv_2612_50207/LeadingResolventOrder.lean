/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PencilResolventExpansion
public import Papers.arxiv_2612_50207.SchurRootCount
public import Mathlib.Analysis.Matrix.Order

/-! # A bound on a leading eigenvector from the exterior resolvent -/

@[expose] public section
namespace Papers.arxiv_2612_50207.OrderedPencilBasis

open Matrix
open scoped MatrixOrder

variable {d : Type*} [Fintype d] {C B : Matrix d d ℝ}

omit [Fintype d] in
private theorem outer_posSemidef (w : d → ℝ) : (vecMulVec w w).PosSemidef := by
  simpa only [star_trivial] using posSemidef_vecMulVec_self_star w

/-- Above the largest generalized eigenvalue the shifted pencil is positive definite. -/
theorem exterior_shift_posDef [DecidableEq d] (F : OrderedPencilBasis C B) (dim : 0 < Fintype.card d)
    {t : ℝ} (ht : F.root ⟨0, dim⟩ < t) : (t • B - C).PosDef := by
  have hj (j : Fin (Fintype.card d)) : F.root j < t :=
    (F.decreasing (show (⟨0, dim⟩ : Fin _) ≤ j from Nat.zero_le _)).trans_lt ht
  have hdet : (t • B - C).det ≠ 0 := by
    rw [F.det_shift_eq_prod]
    exact mul_ne_zero (B.isUnit_iff_isUnit_det.mp F.metric_pos.isUnit).ne_zero
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (sub_pos.mpr (hj j)).ne')
  have hi : (t • B - C)⁻¹.PosSemidef := by
    rw [F.shifted_inverse_eq_sum (fun j ↦ (hj j).ne')]
    exact posSemidef_sum Finset.univ fun j _ ↦
      (outer_posSemidef (F.basis j)).smul (inv_nonneg.mpr (sub_nonneg.mpr (hj j).le))
  apply Matrix.posDef_inv_iff.mp
  apply hi.posDef_iff_det_ne_zero.mpr
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  exact inv_ne_zero hdet

/-- Cauchy–Schwarz for the inner product induced by a positive definite matrix. -/
private theorem quadratic_cauchy_schwarz (H : Matrix d d ℝ) (hH : H.PosDef)
    (x y : d → ℝ) :
    (x ⬝ᵥ (H *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ (H *ᵥ x)) * (y ⬝ᵥ (H *ᵥ y)) := by
  let := H.toNormedAddCommGroup hH
  let := (H.toNormedAddCommGroup hH).toSeminormedAddCommGroup
  let := H.toInnerProductSpace hH.posSemidef
  have hinner (u v : d → ℝ) : inner ℝ u v = u ⬝ᵥ (H *ᵥ v) := by
    change (H *ᵥ v) ⬝ᵥ star u = _
    rw [star_trivial, dotProduct_comm]
  rw [← hinner, ← hinner, ← hinner, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    ← mul_pow]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x y) 2

/-- Every metric-normalized leading eigenvector obeys the same resolvent bound,
including when the largest root has multiplicity greater than one. -/
theorem leading_outer_le_scaled_inverse [DecidableEq d] (F : OrderedPencilBasis C B)
    (dim : 0 < Fintype.card d) {t : ℝ} (ht : F.root ⟨0, dim⟩ < t) {w : d → ℝ}
    (hn : w ⬝ᵥ (B *ᵥ w) = 1) (he : C *ᵥ w = F.root ⟨0, dim⟩ • (B *ᵥ w)) :
    vecMulVec w w ≤ (t - F.root ⟨0, dim⟩) • (t • B - C)⁻¹ := by
  let H := t • B - C
  let s := F.root ⟨0, dim⟩
  have hH : H.PosDef := F.exterior_shift_posDef dim ht
  have henergy : w ⬝ᵥ (H *ᵥ w) = t - s := by
    change w ⬝ᵥ ((t • B - C) *ᵥ w) = _
    rw [sub_mulVec, smul_mulVec, he, ← sub_smul, dotProduct_smul, hn, smul_eq_mul, mul_one]
  have hinv (v : d → ℝ) : H *ᵥ (H⁻¹ *ᵥ v) = v := by
    rw [mulVec_mulVec, mul_nonsing_inv H (H.isUnit_iff_isUnit_det.mp hH.isUnit), one_mulVec]
  change ((t - s) • H⁻¹ - vecMulVec w w).PosSemidef
  apply posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨(hH.inv.posSemidef.smul (sub_nonneg.mpr ht.le)).isHermitian.sub
    (outer_posSemidef w).isHermitian, ?_⟩
  intro v
  have h := quadratic_cauchy_schwarz H hH w (H⁻¹ *ᵥ v)
  rw [hinv, henergy, dotProduct_comm (H⁻¹ *ᵥ v) v] at h
  rw [star_trivial, sub_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, dotProduct_comm v w]
  simpa only [smul_eq_mul, op_smul_eq_mul, ← sq, sub_nonneg] using h

end Papers.arxiv_2612_50207.OrderedPencilBasis
