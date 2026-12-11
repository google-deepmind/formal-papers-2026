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

public import Papers.arxiv_2610_02983.Control.TimeCellAverage
public import Papers.arxiv_2610_02983.Spatial.CartesianCellReconstruction
public import Papers.arxiv_2610_02983.Spatial.PhysicalFiniteWeights

/-! The original space-time cell averages, as genuine physical potential operators. -/
public noncomputable section

open MeasureTheory Set
open scoped BigOperators
namespace Papers.arxiv_2610_02983
variable {d : ℕ} (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j) (N : Fin d → ℕ) (g : TimeGrid)
variable (b : BoundedMultiplier ((volume.restrict (Ioc 0 g.period)).prod (volume.restrict
    (openCoordinateBox o (fun j => o j + (N j : ℝ) * δ j)))))

/-- The average of the time-cell potential over the dual cell of an interior grid node. -/
@[expose]
def cartesianAveragedPotential (i : Fin g.steps) (a : CartesianInteriorIndex N) : ℝ :=
  (∏ j, δ j)⁻¹ * ∫ x in cartesianDualCell o δ N a,
    (timeCellPotential g b i).value x ∂(volume.restrict (openCoordinateBox o (fun j
        => o j+(N j:ℝ)*δ j)))

include hδ in
theorem cartesianAveragedPotential_formula (i : Fin g.steps) (a : CartesianInteriorIndex N) :
    cartesianAveragedPotential o δ N g b i a = (g.dt*(∏ j, δ j))⁻¹ *
      ∫ t in g.physicalTimeCell i, ∫ x in cartesianDualCell o δ N a, b.value (t,x) := by
  rw [cartesianAveragedPotential,timeCellPotential_setIntegral]
  simp only [Measure.restrict_restrict (cartesianDualCell_measurable o δ N a),
    Set.inter_eq_left.mpr (cartesianDualCell_subset o δ hδ N a)]
  rw [mul_inv_rev]
  ring

include hδ in
theorem cartesianAveragedPotential_bound (i : Fin g.steps) (a : CartesianInteriorIndex N) :
    |cartesianAveragedPotential o δ N g b i a| ≤ b.bound := by
  have hh := (timeCellPotential g b i).setAverage_bound (cartesianDualCell o δ N a)
    (Finset.prod_pos (fun j _ => hδ j)) (cartesianDualCell_restrict_volume o δ hδ N a)
  rw [timeCellPotential_bound] at hh
  exact hh

/-- The bounded nodal multiplier obtained from the space-time cell averages of the potential. -/
def cartesianAveragedPotentialMultiplier (i : Fin g.steps) :
    BoundedMultiplier (Measure.count : Measure (CartesianInteriorIndex N)) :=
  .ofFinite (cartesianAveragedPotential o δ N g b i) b.bound b.bound_nonneg
    (cartesianAveragedPotential_bound o δ hδ N g b i)

theorem cartesianAveragedPotential_congr
    (c : BoundedMultiplier ((volume.restrict (Ioc 0 g.period)).prod (volume.restrict
        (openCoordinateBox o (fun j => o j + (N j : ℝ) * δ j)))))
    (h : b.value =ᵐ[(volume.restrict (Ioc 0 g.period)).prod (volume.restrict (openCoordinateBox o
        (fun j => o j + (N j : ℝ) * δ j)))] c.value)
    (i : Fin g.steps) (a : CartesianInteriorIndex N) :
    cartesianAveragedPotential o δ N g b i a = cartesianAveragedPotential o δ N g c i a := by
  apply congrArg ((∏ j, δ j)⁻¹ * ·)
  exact integral_congr_ae (ae_restrict_of_ae (timeCellPotential_congr g b c h i))

theorem cartesianAveragedPotential_operator_norm (i : Fin g.steps) :
    ‖PhysicalFiniteSpace.multiplier (mass := ∏ j, δ j) (hmass := Finset.prod_pos (fun j _ => hδ j))
      (cartesianAveragedPotential o δ N g b i)‖ ≤ b.bound :=
  PhysicalFiniteSpace.multiplier_opNorm_le _ _ b.bound_nonneg
    (cartesianAveragedPotential_bound o δ hδ N g b i)

theorem cartesianAveragedPotential_operator_symmetric (i : Fin g.steps) :
    (PhysicalFiniteSpace.multiplier (mass := ∏ j, δ j) (hmass := Finset.prod_pos (fun j _ => hδ j))
      (cartesianAveragedPotential o δ N g b i)).IsSymmetric :=
  PhysicalFiniteSpace.multiplier_symmetric _

end Papers.arxiv_2610_02983
