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

public import Papers.arxiv_2610_02983.Geometry.CartesianDualCells
public import Papers.arxiv_2610_02983.Control.TimeCellReconstruction

/-! The actual product time cells and interior Cartesian dual cells. -/
public noncomputable section

open MeasureTheory Set
open scoped BigOperators
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

/-- The product of a physical time cell and the spatial dual cell of an interior Cartesian node. -/
@[expose] def cartesianSpacetimeCell (o δ : Fin d → ℝ) (N : Fin d → ℕ) (g : TimeGrid)
    (a : Fin g.steps × CartesianInteriorIndex N) : Set (ℝ × SpatialCoordinates d) :=
  g.physicalTimeCell a.1 ×ˢ cartesianDualCell o δ N a.2

theorem cartesianSpacetimeCell_measurable (o δ : Fin d → ℝ) (N : Fin d → ℕ) (g : TimeGrid)
    (a : Fin g.steps × CartesianInteriorIndex N) : MeasurableSet (cartesianSpacetimeCell o δ N g a)
      :=
  measurableSet_Ioc.prod (cartesianDualCell_measurable o δ N a.2)

theorem cartesianSpacetimeCell_disjoint (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (g : TimeGrid) : Pairwise fun a b : Fin g.steps × CartesianInteriorIndex N =>
      Disjoint (cartesianSpacetimeCell o δ N g a) (cartesianSpacetimeCell o δ N g b) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  intro x hxa hxb
  by_cases ht : a.1=b.1
  · have hs : a.2 ≠ b.2 := fun he => hab (Prod.ext ht he)
    exact Set.disjoint_left.mp (cartesianDualCell_disjoint o δ hδ N hs) hxa.2 hxb.2
  · exact Set.disjoint_left.mp (g.physicalTimeCell_disjoint ht) hxa.1 hxb.1

theorem cartesianSpacetimeCell_restrict_volume (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (g : TimeGrid) (a : Fin g.steps × CartesianInteriorIndex N) :
    ((volume.restrict (Ioc 0 g.period)).prod
      (volume.restrict (openCoordinateBox o (fun j => o j+(N j:ℝ)*δ j)))).real
        (cartesianSpacetimeCell o δ N g a)=g.dt*(∏ j, δ j) := by
  rw [cartesianSpacetimeCell,measureReal_prod_prod,g.physicalTimeCell_restrict_volume,
    cartesianDualCell_restrict_volume o δ hδ N a.2]

end Papers.arxiv_2610_02983
