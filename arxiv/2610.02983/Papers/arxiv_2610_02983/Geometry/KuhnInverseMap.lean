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

public import Papers.arxiv_2610_02983.Geometry.CartesianKuhnSimplex

/-! The actual affine map defining a Kuhn cell has the uniform inverse
operator norm bound dictated by the physical coordinate steps. -/
public noncomputable section

open MeasureTheory Set
open scoped BigOperators
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

theorem coordinatePermutation_symm_norm (π : Equiv.Perm (Fin d)) (x : SpatialCoordinates d) :
    ‖(coordinatePermutation π).symm x‖=‖x‖ := by
  have he : ‖(coordinatePermutation π).symm x‖^2=‖x‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    change (∑ j, (x (π j))^2)=∑ j, (x j)^2
    exact Equiv.sum_comp π (fun j => (x j)^2)
  nlinarith [norm_nonneg ((coordinatePermutation π).symm x),norm_nonneg x]

theorem cartesianKuhn_inverse_map_bound (δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (π : Equiv.Perm (Fin d)) (κ h : ℝ) (hκ : 0 < κ) (hh : 0 < h)
    (hlower : ∀ j, h / κ ≤ δ j) :
    ‖(((coordinatePermutation π).trans (coordinateDilation δ hδ)).symm).toContinuousLinearMap‖ ≤
      κ/h := by
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hκ.le hh.le)
  intro x
  change ‖(coordinatePermutation π).symm ((coordinateDilation δ hδ).symm x)‖ ≤ κ/h*‖x‖
  rw [coordinatePermutation_symm_norm]
  simpa only [inv_div] using coordinateDilation_symm_norm_le δ hδ (h/κ) (div_pos hh hκ) hlower x

end Papers.arxiv_2610_02983
