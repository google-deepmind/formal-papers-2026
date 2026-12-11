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

public import Papers.arxiv_2610_02983.Control.GalerkinStiffness
public import Papers.arxiv_2610_02983.Control.DirichletTimeWeakCompactness

/-! The actual Galerkin state lifted into the full original Dirichlet energy space. -/

public noncomputable section

open MeasureTheory Set
open scoped BigOperators
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {S : Set (SpatialCoordinates d)}

/-- The bounded linear lift of a conforming Galerkin state into the Dirichlet energy space. -/
@[expose]
def dirichletGalerkinState (hS : IsOpen S) (hd : 0 < d) (hb : Bornology.IsBounded S)
    (X : Submodule ℝ (Lp ℝ 2 (volume.restrict S))) [FiniteDimensional ℝ X]
    (hX : X ≤ dirichletSubspace S) : X →L[ℝ] DirichletEnergyState S :=
  Physical.conformingEnergyLift (boundedDirichletOriginalForm hS hd hb) X hX

theorem dirichletGalerkinState_value (hS : IsOpen S) (hd : 0 < d) (hb : Bornology.IsBounded S)
    (X : Submodule ℝ (Lp ℝ 2 (volume.restrict S))) [FiniteDimensional ℝ X]
    (hX : X ≤ dirichletSubspace S) (x : X) :
    dirichletStateValue S (dirichletGalerkinState hS hd hb X hX x)=(x : Lp ℝ 2 (volume.restrict S))
      := by
  have h := Physical.conformingEnergyLift_value (boundedDirichletOriginalForm hS hd hb) X hX x
  exact congrArg (fun z : dirichletSubspace S => (z : Lp ℝ 2 (volume.restrict S))) h

theorem dirichletGalerkinState_stiffness (hS : IsOpen S) (hd : 0 < d) (hb : Bornology.IsBounded S)
    (X : Submodule ℝ (Lp ℝ 2 (volume.restrict S))) [FiniteDimensional ℝ X]
    (hX : X ≤ dirichletSubspace S) (x y : X) :
    inner ℝ (Physical.galerkinStiffness (boundedDirichletOriginalForm hS hd hb) X hX x) y=
      inner ℝ (dirichletStateGradient S (dirichletGalerkinState hS hd hb X hX x))
        (dirichletStateGradient S (dirichletGalerkinState hS hd hb X hX y)) := by
  exact Physical.galerkinStiffness_form (boundedDirichletOriginalForm hS hd hb) X hX x y

theorem dirichletGalerkinState_norm_sq (hS : IsOpen S) (hd : 0 < d) (hb : Bornology.IsBounded S)
    (X : Submodule ℝ (Lp ℝ 2 (volume.restrict S))) [FiniteDimensional ℝ X]
    (hX : X ≤ dirichletSubspace S) (x : X) :
    ‖dirichletGalerkinState hS hd hb X hX x‖^2=‖x‖^2+
      inner ℝ (Physical.galerkinStiffness (boundedDirichletOriginalForm hS hd hb) X hX x) x := by
  rw [dirichletEnergyState_norm_sq,dirichletGalerkinState_value,
    dirichletGalerkinState_stiffness,real_inner_self_eq_norm_sq]
  rfl

end Papers.arxiv_2610_02983
