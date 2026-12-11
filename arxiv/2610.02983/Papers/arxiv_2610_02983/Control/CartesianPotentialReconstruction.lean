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

public import Papers.arxiv_2610_02983.Control.CartesianAveragedPotential
public import Papers.arxiv_2610_02983.Spatial.FiniteCellMultiplier

/-! The original averaged potential reconstructed on dual cells,
   with exact discrete-continuous pairing. -/
public noncomputable section

open MeasureTheory Set
open scoped BigOperators
namespace Papers.arxiv_2610_02983
variable {d : ℕ} (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j) (N : Fin d → ℕ) (g : TimeGrid)
variable (b : BoundedMultiplier ((volume.restrict (Ioc 0 g.period)).prod
  (volume.restrict (openCoordinateBox o (fun j => o j + (N j : ℝ) * δ j)))))

/-- The piecewise constant potential on the Cartesian dual cells, formed from their averaged
potential values at time step `i`. -/
@[expose]
def cartesianReconstructedPotential (i : Fin g.steps) :
    BoundedMultiplier (volume.restrict (openCoordinateBox o (fun j => o j+(N j:ℝ)*δ j))) :=
  finiteCellMultiplier (cartesianDualCell o δ N) (cartesianDualCell_measurable o δ N)
    (cartesianDualCell_disjoint o δ hδ N) (cartesianAveragedPotential o δ N g b i)
    b.bound b.bound_nonneg (cartesianAveragedPotential_bound o δ hδ N g b i)

theorem cartesianReconstructedPotential_bound (i : Fin g.steps) :
    (cartesianReconstructedPotential o δ hδ N g b i).bound=b.bound := rfl

theorem cartesianReconstructedPotential_on_cell (i : Fin g.steps) (a : CartesianInteriorIndex N)
    {x : SpatialCoordinates d} (hx : x ∈ cartesianDualCell o δ N a) :
    (cartesianReconstructedPotential o δ hδ N g b i).value x=
      (g.dt*(∏ j, δ j))⁻¹ * ∫ t in g.physicalTimeCell i,
        ∫ y in cartesianDualCell o δ N a, b.value (t,y) := by
  change finiteCellFunction (cartesianDualCell o δ N) (cartesianAveragedPotential o δ N g b i) x=_
  rw [finiteCellFunction_on_cell _ (cartesianDualCell_disjoint o δ hδ N) _ a hx]
  exact cartesianAveragedPotential_formula o δ hδ N g b i a

theorem cartesianReconstructedPotential_zero_outside (i : Fin g.steps)
    {x : SpatialCoordinates d} (hx : x ∉ ⋃ a : CartesianInteriorIndex N,
      cartesianDualCell o δ N a) :
    (cartesianReconstructedPotential o δ hδ N g b i).value x=0 :=
  finiteCellFunction_zero_outside _ _ hx

theorem cartesianReconstructedPotential_commute (i : Fin g.steps)
    (z : CartesianPhysicalState δ hδ N) :
    (cartesianReconstructedPotential o δ hδ N g b i).map (cartesianCellIsometry o δ hδ N z)=
      cartesianCellIsometry o δ hδ N (PhysicalFiniteSpace.multiplier
          (cartesianAveragedPotential o δ N g b i) z) :=
  finiteCellMultiplier_commute _ _ _ _ _ _ _ _ z

theorem cartesianReconstructedPotential_pairing (i : Fin g.steps)
    (z w : CartesianPhysicalState δ hδ N) :
    inner ℝ (PhysicalFiniteSpace.multiplier (cartesianAveragedPotential o δ N g b i) z) w=
      inner ℝ ((cartesianReconstructedPotential o δ hδ N g b i).map
          (cartesianCellIsometry o δ hδ N z))
        (cartesianCellIsometry o δ hδ N w) := by
  rw [cartesianReconstructedPotential_commute,cartesianCellIsometry_inner]

end Papers.arxiv_2610_02983
