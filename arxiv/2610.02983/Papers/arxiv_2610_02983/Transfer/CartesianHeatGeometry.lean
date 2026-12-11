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

public import Papers.arxiv_2610_02983.Spatial.HeatGradientExpression
public import Papers.arxiv_2610_02983.Spatial.CartesianNumericalData

/-! The full Cartesian physical state, load and observation norms in the heat transfer geometry. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {S : Set (SpatialCoordinates d)}
attribute [local instance] Classical.propDecidable

/-- The Cartesian load interface transported to S through its identification with the grid box. -/
@[expose]
def cartesianLoadInterfaceOn (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j) (N : Fin d → ℕ)
    (hdom : openCoordinateBox o (fun j => o j + (N j : ℝ) * δ j) = S) :
    LoadInterface (hdom ▸ cartesianReconstruction o δ hδ N) (CartesianPhysicalState δ hδ N) := by
  subst S
  exact cartesianLoadInterface o δ hδ N

theorem cartesianLoadInterfaceOn_Γ (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j) (N : Fin d → ℕ)
    (hdom : openCoordinateBox o (fun j => o j + (N j : ℝ) * δ j) = S)
    (f : CartesianPhysicalState δ hδ N) : (cartesianLoadInterfaceOn o δ hδ N hdom).Γ f = f := by
  subst S
  rfl

theorem cartesianHeatState_definite (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (ρ : SpatialProfile (volume.restrict S)) (w : TimeWeight)
    (t : ℝ) (z : CartesianPhysicalState δ hδ N)
    (hz : cartesianStateSeminorm o δ hδ N (ρ.multiplier w 0 t).value z = 0) : z = 0 := by
  apply (cartesianStateSeminorm_definite o δ hδ N _ ?_ z).mp hz
  intro i
  simp only [SpatialProfile.multiplier,Real.rpow_zero,one_mul]
  exact (Real.exp_pos _).ne'

theorem cartesianHeatControl_definite (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (ω : Set (SpatialCoordinates d))
    (ρ : SpatialProfile (volume.restrict S)) (w : TimeWeight)
    (t : ℝ) (z : CartesianPhysicalControl o δ hδ N ω)
    (hz : cartesianControlSeminorm o δ hδ N ω (ρ.multiplier w 0 t).value z = 0) : z = 0 := by
  apply (cartesianControlSeminorm_definite o δ hδ N ω _ ?_ z).mp hz
  intro i
  simp only [SpatialProfile.multiplier,Real.rpow_zero,one_mul]
  exact (Real.exp_pos _).ne'

/-- The Dirichlet heat transfer geometry with weighted Cartesian state and control seminorms and
the continuous observation region W. -/
@[expose]
def cartesianHeatGeometry (hS : IsOpen S) (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (ρ : SpatialProfile (volume.restrict S)) (w : TimeWeight)
    (W ω : Set (SpatialCoordinates d)) (hW : MeasurableSet W) :
    TransferGeometry (dirichletSubspace S) (CartesianPhysicalState δ hδ N)
      (CartesianPhysicalState δ hδ N) (CartesianPhysicalControl o δ hδ N ω)
      CarlemanExponents.heat :=
  sobolevGeometry hS (ae_restrict_mem hS.measurableSet) (dirichletSubspace_sobolev S)
    w ρ heatDifferentialFamily W hW
    (fun t => cartesianStateSeminorm o δ hδ N (ρ.multiplier w 0 t).value)
    (fun t => cartesianStateSeminorm o δ hδ N (ρ.multiplier w 0 t).value)
    (fun t => cartesianControlSeminorm o δ hδ N ω (ρ.multiplier w 0 t).value)
    (cartesianHeatState_definite o δ hδ N ρ w)
    (cartesianHeatState_definite o δ hδ N ρ w)
    (cartesianHeatControl_definite o δ hδ N ω ρ w)

end Papers.arxiv_2610_02983
