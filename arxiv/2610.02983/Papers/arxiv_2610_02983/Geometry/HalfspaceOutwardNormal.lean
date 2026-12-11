module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Geometry.FiniteHalfspaceFaces
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! The unit outward normal is constructed from the real defining functional. -/
public noncomputable section

namespace Papers.arxiv_2610_02983
variable {d : ℕ}

/-- The outward normal obtained by normalizing the negative Riesz representative of the defining
linear functional. -/
@[expose] def halfspaceOutwardNormal (L : SpatialCoordinates d →L[ℝ] ℝ) : SpatialCoordinates d :=
  (-‖L‖⁻¹) • (InnerProductSpace.toDual ℝ (SpatialCoordinates d)).symm L

theorem halfspaceOutwardNormal_norm {L : SpatialCoordinates d →L[ℝ] ℝ} (hL : L ≠ 0) :
    ‖halfspaceOutwardNormal L‖=1 := by
  have hp : 0 < ‖L‖ := norm_pos_iff.mpr hL
  rw [halfspaceOutwardNormal,norm_smul,Real.norm_eq_abs,abs_neg,
    abs_of_pos (inv_pos.mpr hp),(InnerProductSpace.toDual ℝ (SpatialCoordinates d)).symm.norm_map,
    inv_mul_cancel₀ hp.ne']

theorem halfspaceOutwardNormal_eval {L : SpatialCoordinates d →L[ℝ] ℝ}
    (hL : L ≠ 0) (v : SpatialCoordinates d) :
    L v = -‖L‖*inner ℝ v (halfspaceOutwardNormal L) := by
  have hp : ‖L‖ ≠ 0 := norm_ne_zero_iff.mpr hL
  have hdual : inner ℝ v ((InnerProductSpace.toDual ℝ (SpatialCoordinates d)).symm L) = L v := by
    calc
      _ = inner ℝ ((InnerProductSpace.toDual ℝ (SpatialCoordinates d)).symm L) v :=
        real_inner_comm _ _
      _ = L v := InnerProductSpace.toDual_symm_apply
  rw [halfspaceOutwardNormal,inner_smul_right,hdual]
  field_simp

theorem halfspaceOutwardNormal_plane {L : SpatialCoordinates d →L[ℝ] ℝ}
    (hL : L ≠ 0) (v : SpatialCoordinates d) :
    inner ℝ v (halfspaceOutwardNormal L)=0 ↔ L v=0 := by
  rw [halfspaceOutwardNormal_eval hL v]
  constructor
  · intro h
    rw [h,mul_zero]
  · intro h
    exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (norm_ne_zero_iff.mpr hL))

theorem halfspaceOutwardNormal_support {L : SpatialCoordinates d →L[ℝ] ℝ}
    (hL : L ≠ 0) {b : ℝ} (x : SpatialCoordinates d) (hx : L x = b)
    (y : SpatialCoordinates d) (hy : b < L y) :
    inner ℝ (y-x) (halfspaceOutwardNormal L) ≤ 0 := by
  have hp : 0 < ‖L‖ := norm_pos_iff.mpr hL
  have h := halfspaceOutwardNormal_eval hL (y-x)
  rw [map_sub,hx] at h
  nlinarith

end Papers.arxiv_2610_02983
