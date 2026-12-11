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

public import Papers.arxiv_2610_02983.Spatial.SimplexReferenceInverse
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Actual invertible affine changes of Euclidean coordinates, including
the Jacobian in restricted volume and scalar integrals. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ} (A : SpatialCoordinates d ≃L[ℝ] SpatialCoordinates d) (b : SpatialCoordinates d)

/-- The affine change of variables that applies the linear equivalence A and then translates by
b. -/
@[expose]
def affineChange : SpatialCoordinates d ≃ₜ SpatialCoordinates d :=
  A.toHomeomorph.trans (Homeomorph.addRight b)

theorem affineChange_apply (x : SpatialCoordinates d) : affineChange A b x = A x+b := rfl

/-- The absolute determinant of A, the volume scaling factor of the affine change of variables. -/
@[expose] def affineJacobian : ℝ := |LinearMap.det A.toLinearMap|

theorem affineJacobian_pos : 0 < affineJacobian A :=
  abs_pos.mpr A.toLinearEquiv.isUnit_det'.ne_zero

theorem affineChange_map_volume :
    Measure.map (affineChange A b) volume = ENNReal.ofReal (affineJacobian A)⁻¹ • volume := by
  change Measure.map ((fun y => y+b) ∘ A) volume = _
  rw [← Measure.map_map (by fun_prop) A.continuous.measurable]
  change Measure.map (fun y => y+b) (Measure.map A.toLinearMap volume) = _
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (SpatialCoordinates d))
    (f := A.toLinearMap) A.toLinearEquiv.isUnit_det'.ne_zero]
  rw [Measure.map_smul _ (by fun_prop),map_add_right_eq_self]
  simp only [affineJacobian,abs_inv]

theorem affineChange_map_restrict (S : Set (SpatialCoordinates d)) :
    Measure.map (affineChange A b) (volume.restrict S) =
      ENNReal.ofReal (affineJacobian A)⁻¹ • volume.restrict (affineChange A b '' S) := by
  have he : MeasurableEmbedding (affineChange A b) :=
    (affineChange A b).toMeasurableEquiv.measurableEmbedding
  have hh := he.restrict_map volume (affineChange A b '' S)
  rw [Set.preimage_image_eq _ (affineChange A b).injective] at hh
  rw [← hh,affineChange_map_volume,Measure.restrict_smul]

theorem integral_comp_affineChange (S : Set (SpatialCoordinates d)) (f : SpatialCoordinates d → ℝ) :
    (∫ x in S, f (affineChange A b x)) =
      (affineJacobian A)⁻¹ * ∫ y in affineChange A b '' S, f y := by
  have he : MeasurableEmbedding (affineChange A b) :=
    (affineChange A b).toMeasurableEquiv.measurableEmbedding
  rw [← he.integral_map,
    affineChange_map_restrict,integral_smul_measure]
  simp only [ENNReal.toReal_ofReal (inv_nonneg.mpr (affineJacobian_pos A).le),smul_eq_mul]

end Papers.arxiv_2610_02983
