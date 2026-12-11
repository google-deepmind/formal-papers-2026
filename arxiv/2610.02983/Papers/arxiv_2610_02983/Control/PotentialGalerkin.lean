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

public import Papers.arxiv_2610_02983.Spatial.DirichletPositivePotential
public import Papers.arxiv_2610_02983.Control.GalerkinStiffness

/-! The original form and the exact consistent-mass Galerkin stiffness with a spatial potential. -/

public noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2610_02983

variable {d : ℕ} {S : Set (SpatialCoordinates d)} (hS : IsOpen S) (hd : 0 < d)
  (hSbdd : Bornology.IsBounded S) (b : BoundedMultiplier (volume.restrict S))
  (hb : ∀ᵐ x ∂volume.restrict S, 0 ≤ b.value x)

/-- The original Dirichlet form for the numerical interfaces, with the potential integrated
as part of the stiffness form. -/
@[expose] def positivePotentialOriginalForm :
    OriginalForm (m := 1) (ν := volume.restrict S) hS (ae_restrict_mem hS.measurableSet) where
  V := dirichletSubspace S
  sobolev := dirichletSubspace_sobolev S
  closed := dirichletSubspace_closed S hS
  dense := dirichletSubspace_dense S hS
  form := (dirichletPositivePotential hS hd hSbdd b hb).form
  symmetric := (dirichletPositivePotential hS hd hSbdd b hb).symmetric
  coercive := (dirichletPositivePotential hS hd hSbdd b hb).coercive

/-- The numerical form has exactly the variational operator and domain used in the
continuous potential estimate. -/
theorem positivePotentialOriginalForm_model :
    (positivePotentialOriginalForm hS hd hSbdd b hb).model =
      dirichletPositivePotential hS hd hSbdd b hb :=
  rfl

/-- Adding the integrated potential preserves the domain as a subspace of the ambient `L²`. -/
theorem positivePotentialOriginalForm_domain :
    (positivePotentialOriginalForm hS hd hSbdd b hb).model.domain =
      (boundedDirichletOriginalForm hS hd hSbdd).model.domain :=
  (boundedDirichletOriginalForm hS hd hSbdd).model.positivePerturbation_domain
    b.continuousLinearMap (fun u v ↦ (b.inner_map_left u v).trans (real_inner_comm _ _))
    (b.map_inner_nonnegative hb)

/-- On the common domain the numerical form generates the Dirichlet operator plus actual
pointwise multiplication by the potential. -/
theorem positivePotentialOriginalForm_operator
    (z : (positivePotentialOriginalForm hS hd hSbdd b hb).model.domain) :
    (positivePotentialOriginalForm hS hd hSbdd b hb).model.operator z =
      (boundedDirichletOriginalForm hS hd hSbdd).model.operator
        ⟨z, positivePotentialOriginalForm_domain hS hd hSbdd b hb ▸ z.property⟩ +
      b.map (z : Lp ℝ 2 (volume.restrict S)) :=
  (boundedDirichletOriginalForm hS hd hSbdd).model.positivePerturbation_operator
    b.continuousLinearMap (fun u v ↦ (b.inner_map_left u v).trans (real_inner_comm _ _))
    (b.map_inner_nonnegative hb) z

private theorem embed_lift_value (u : dirichletSubspace S) :
    (boundedDirichletOriginalForm hS hd hSbdd).model.embed
      ((boundedDirichletOriginalForm hS hd hSbdd).valueEquiv.symm u) =
      (u : Lp ℝ 2 (volume.restrict S)) := by
  let a := boundedDirichletOriginalForm hS hd hSbdd
  exact (a.valueEquiv_coe (a.valueEquiv.symm u)).symm.trans
    (congrArg Subtype.val (a.valueEquiv.apply_symm_apply u))

/-- On ambient domain values the perturbed scalar form is the old scalar form plus the
actual spatial `L²` potential pairing. -/
theorem positivePotentialOriginalForm_scalar (u v : dirichletSubspace S) :
    (positivePotentialOriginalForm hS hd hSbdd b hb).scalarForm u v =
      (boundedDirichletOriginalForm hS hd hSbdd).scalarForm u v +
        inner ℝ (b.map (u : Lp ℝ 2 (volume.restrict S))) (v : Lp ℝ 2 (volume.restrict S)) := by
  let A := boundedDirichletOriginalForm hS hd hSbdd
  change A.scalarForm u v + inner ℝ (b.map (A.model.embed (A.valueEquiv.symm u)))
    (A.model.embed (A.valueEquiv.symm v)) = _
  exact congrArg (A.scalarForm u v + ·)
    (congrArg₂ (fun x y : Lp ℝ 2 (volume.restrict S) ↦ inner ℝ (b.map x) y)
      (embed_lift_value hS hd hSbdd u) (embed_lift_value hS hd hSbdd v))

/-- On every finite conforming subspace, the exact consistent-mass stiffness is the
Dirichlet stiffness plus the orthogonally projected multiplication potential. -/
theorem positivePotentialOriginalForm_galerkin (X : Submodule ℝ (Lp ℝ 2 (volume.restrict S)))
    [FiniteDimensional ℝ X] (hX : X ≤ dirichletSubspace S) :
    Physical.galerkinStiffness (positivePotentialOriginalForm hS hd hSbdd b hb) X hX =
      Physical.galerkinStiffness (boundedDirichletOriginalForm hS hd hSbdd) X hX +
        Physical.conformingPotential X b := by
  symm
  apply Physical.galerkinStiffness_unique
  intro x y
  let A := boundedDirichletOriginalForm hS hd hSbdd
  have hmass : inner ℝ (Physical.conformingPotential X b x) y =
      inner ℝ (b.map (x : Lp ℝ 2 (volume.restrict S))) (y : Lp ℝ 2 (volume.restrict S)) := by
    rw [Physical.conformingPotential_apply, X.inner_orthogonalProjectionOnto_eq_of_mem_right]
  change inner ℝ (Physical.galerkinStiffness A X hX x + Physical.conformingPotential X b x) y = _
  rw [inner_add_left]
  exact (congrArg₂ (· + ·) (Physical.galerkinStiffness_form A X hX x y) hmass).trans
    (positivePotentialOriginalForm_scalar hS hd hSbdd b hb
      (X.inclusion hX x) (X.inclusion hX y)).symm

end Papers.arxiv_2610_02983
