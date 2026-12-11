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
public import Papers.arxiv_2610_02983.Control.FiniteHalfspaceP1FilteredControl

/-! Filtered P1 controls and their continuous regional null-control limits on bounded polyhedra. -/

public noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2610_02983.Physical

variable {d : ℕ}

/-- Weak accumulation points of filtered full P1 controls on bounded polyhedra are null controls. -/
theorem finite_halfspace_p1_filtered_controls_null_limits {κidx : Type*} [Finite κidx]
    (hdim : d + 1 ≤ 3)
    (L : κidx → SpatialCoordinates (d + 1) →L[ℝ] ℝ) (offset : κidx → ℝ)
    (hbounded : Bornology.IsBounded {x | ∀ i, offset i<L i x})
    {ω : Set (SpatialCoordinates (d + 1))} (hω : IsOpen ω) (hne : ω.Nonempty)
    (hωS : ω ⊆ {x | ∀ i, offset i<L i x})
    (shape cmesh Bmesh γ : ℝ) (hshape : 0 < shape) (hcmesh : 0 < cmesh) (hBmesh : 0 < Bmesh)
    (hγ : 1 ≤ γ) (hΓ : γ < p1GradingLimit (d + 1)) :
    let S := {x | ∀ i, offset i<L i x}
    letI : IsFiniteMeasure (volume.restrict S) :=
      ⟨by simpa using hbounded.measure_lt_top (μ := volume)⟩
    FullP1FilteredControlLimits (finite_halfspace_isOpen L offset) hbounded
      ω shape cmesh Bmesh γ := by
  let := Fintype.ofFinite κidx
  let : IsFiniteMeasure (volume.restrict {x | ∀ i, offset i<L i x}) :=
    ⟨by simpa using hbounded.measure_lt_top (μ := volume)⟩
  exact full_p1_filtered_controls_null_limits_of_estimate _ hbounded shape cmesh Bmesh γ
    (finite_halfspace_convex L offset) (hne.mono hωS) hω hshape
    (finite_halfspace_p1_filtered_observation_control hdim L offset hbounded hω hne hωS
      shape cmesh Bmesh γ hshape hcmesh hBmesh hγ hΓ)

end Papers.arxiv_2610_02983.Physical
