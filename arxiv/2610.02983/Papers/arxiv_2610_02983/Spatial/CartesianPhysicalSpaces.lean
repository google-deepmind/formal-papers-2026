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

public import Papers.arxiv_2610_02983.Spatial.PhysicalFiniteSpace
public import Papers.arxiv_2610_02983.Spatial.CartesianNodalControl
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The original full state and control Hilbert spaces carry precisely the
physical mass inner products. Their actual Hilbert adjoint is nodal restriction. -/
public noncomputable section

open MeasureTheory Set
open scoped BigOperators
namespace Papers.arxiv_2610_02983
variable {d : ℕ}
attribute [local instance] Classical.propDecidable

/-- The space of values at interior Cartesian nodes with inner product weighted by the grid-cell
volume. -/
abbrev CartesianPhysicalState (δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j) (N : Fin d → ℕ) :=
  PhysicalFiniteSpace (CartesianInteriorIndex N) (∏ j, δ j) (Finset.prod_pos (fun j _ => hδ j))

/-- The finite control space on the Cartesian observation region with the physical grid mass. -/
abbrev CartesianPhysicalControl (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (ω : Set (SpatialCoordinates d)) :=
  PhysicalFiniteSpace (CartesianObservationIndex o δ N ω) (∏ j,
    δ j) (Finset.prod_pos (fun j _ => hδ j))

theorem cartesianPhysicalState_inner (δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j) (N : Fin d → ℕ)
    (f g : CartesianPhysicalState δ hδ N) :
    inner ℝ f g=cartesianPhysicalInner δ N f g := rfl

theorem cartesianPhysicalControl_inner (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (ω : Set (SpatialCoordinates d)) (v z : CartesianPhysicalControl o δ hδ N ω) :
    inner ℝ v z=cartesianControlPhysicalInner o δ N ω v z := by
  classical
  rfl

/-- Extension of the physical control on the observation indices to the full Cartesian state
space. -/
@[expose]
def cartesianPhysicalControlExtension (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (ω : Set (SpatialCoordinates d)) :
    CartesianPhysicalControl o δ hδ N ω →L[ℝ] CartesianPhysicalState δ hδ N := by
  classical
  exact LinearMap.toContinuousLinearMap
    (PhysicalFiniteSpace.valuesEquiv.symm.toLinearMap.comp
      ((cartesianControlExtension o δ N ω).comp PhysicalFiniteSpace.valuesEquiv.toLinearMap))

/-- Restriction of the nodal state to the Cartesian control indices. -/
@[expose]
def cartesianPhysicalControlRestriction (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (ω : Set (SpatialCoordinates d)) :
    CartesianPhysicalState δ hδ N →L[ℝ] CartesianPhysicalControl o δ hδ N ω := by
  classical
  exact LinearMap.toContinuousLinearMap
    (PhysicalFiniteSpace.valuesEquiv.symm.toLinearMap.comp
      ((cartesianControlRestriction o δ N ω).comp PhysicalFiniteSpace.valuesEquiv.toLinearMap))

theorem cartesianPhysicalControlExtension_values (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (ω : Set (SpatialCoordinates d)) (v : CartesianPhysicalControl o δ hδ N ω) :
    ⇑(cartesianPhysicalControlExtension o δ hδ N ω v)=cartesianControlExtension o δ N ω v := rfl

theorem cartesianPhysicalControlRestriction_values (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (ω : Set (SpatialCoordinates d)) (f : CartesianPhysicalState δ hδ N) :
    ⇑(cartesianPhysicalControlRestriction o δ hδ N ω f)=cartesianControlRestriction o δ N ω f := rfl

theorem cartesianPhysicalControl_adjoint (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (ω : Set (SpatialCoordinates d)) :
    (cartesianPhysicalControlExtension o δ hδ N ω).adjoint=cartesianPhysicalControlRestriction o δ
        hδ N ω := by
  classical
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right,cartesianPhysicalState_inner,
      cartesianPhysicalControl_inner]
  exact cartesianControlExtension_pairing o δ N ω v f

/-- Multiplication of the state values by the spatial weight sampled at the Cartesian nodes. -/
@[expose]
def cartesianPhysicalStateWeight (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (σ : SpatialCoordinates d → ℝ) :
    CartesianPhysicalState δ hδ N →L[ℝ] CartesianPhysicalState δ hδ N :=
  PhysicalFiniteSpace.multiplier (fun a => σ (cartesianInteriorPoint o δ N a))

/-- Multiplication of the physical control values by the spatial weight sampled on the control
indices. -/
@[expose]
def cartesianPhysicalControlWeight (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (ω : Set (SpatialCoordinates d)) (σ : SpatialCoordinates d → ℝ) :
    CartesianPhysicalControl o δ hδ N ω →L[ℝ] CartesianPhysicalControl o δ hδ N ω := by
  classical
  exact PhysicalFiniteSpace.multiplier (fun a => σ (cartesianInteriorPoint o δ N a.val))

theorem cartesianPhysicalStateWeight_norm_sq (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (σ : SpatialCoordinates d → ℝ) (f : CartesianPhysicalState δ hδ N) :
    ‖cartesianPhysicalStateWeight o δ hδ N σ f‖^2=cartesianWeightedNodeEnergy o δ N σ f :=
  PhysicalFiniteSpace.multiplier_norm_sq _ _

theorem cartesianPhysicalControlWeight_norm_sq (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (ω : Set (SpatialCoordinates d)) (σ : SpatialCoordinates d → ℝ)
    (v : CartesianPhysicalControl o δ hδ N ω) :
    ‖cartesianPhysicalControlWeight o δ hδ N ω σ v‖^2=cartesianControlWeightedSq o δ N ω σ v := by
  classical
  exact PhysicalFiniteSpace.multiplier_norm_sq _ _

end Papers.arxiv_2610_02983
