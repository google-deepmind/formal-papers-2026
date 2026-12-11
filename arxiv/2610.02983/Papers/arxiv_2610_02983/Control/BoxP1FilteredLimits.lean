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

public import Papers.arxiv_2610_02983.Control.FullP1FilteredLimits
public import Papers.arxiv_2610_02983.Control.BoxP1FilteredControl

/-! Filtered P1 controls and their continuous regional null-control limits on coordinate boxes. -/

public noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2610_02983.Physical

variable {d : ℕ}

/-- Weak accumulation points of filtered full P1 controls on coordinate boxes are null controls. -/
theorem box_p1_filtered_controls_null_limits (hdim : d + 1 ≤ 3)
    (lo hi : Fin (d + 1) → ℝ) (hpos : ∀ i, lo i < hi i)
    {ω : Set (SpatialCoordinates (d + 1))} (hω : IsOpen ω) (hne : ω.Nonempty)
    (hωS : ω ⊆ openCoordinateBox lo hi)
    (shape cmesh Bmesh γ : ℝ) (hshape : 0 < shape) (hcmesh : 0 < cmesh) (hBmesh : 0 < Bmesh)
    (hγ : 1 ≤ γ) (hΓ : γ < p1GradingLimit (d + 1)) :
    FullP1FilteredControlLimits (openCoordinateBox_isOpen lo hi) (openCoordinateBox_isBounded lo hi)
      ω shape cmesh Bmesh γ :=
  full_p1_filtered_controls_null_limits_of_estimate _ _ shape cmesh Bmesh γ
    (openCoordinateBox_convex lo hi) (openCoordinateBox_nonempty lo hi hpos) hω hshape
    (box_p1_filtered_observation_control hdim lo hi hpos hω hne hωS shape cmesh Bmesh γ
      hshape hcmesh hBmesh hγ hΓ)

end Papers.arxiv_2610_02983.Physical
