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

public import Papers.arxiv_2610_02983.Control.ConformingTransferData
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Actual consistent-mass Galerkin stiffness on every finite conforming L2
subspace. Symmetry, positivity and the zero stiffness defect are conclusions. -/
public noncomputable section

open MeasureTheory Set InnerProductSpace
namespace Papers.arxiv_2610_02983.Physical
variable {d m : ℕ} {ν : Measure (SpatialCoordinates d)}
  [IsFiniteMeasureOnCompacts ν] [IsLocallyFiniteMeasure ν]
  {S : Set (SpatialCoordinates d)} {hS : IsOpen S} {hν : ∀ᵐ x ∂ν, x ∈ S}
  (a : OriginalForm (m := m) hS hν)
  (X : Submodule ℝ (Lp ℝ 2 ν)) [FiniteDimensional ℝ X] (hX : X ≤ a.V)

/-- Lifts a conforming discrete value to its representative in the form's energy space. -/
@[expose]
def conformingEnergyLift : X →L[ℝ] a.Energy :=
  (a.valueEquiv.symm.toLinearMap.comp (X.inclusion hX)).toContinuousLinearMap

@[simp] theorem conformingEnergyLift_value (x : X) :
    a.valueEquiv (conformingEnergyLift a X hX x) = X.inclusion hX x :=
  a.valueEquiv.apply_symm_apply _

/-- The Riesz representative on X of the energy form restricted to the Galerkin space. -/
@[expose]
def galerkinStiffness : X →L[ℝ] X :=
  (toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (a.form.bilinearComp (conformingEnergyLift a X hX) (conformingEnergyLift a X hX))

theorem galerkinStiffness_form (x y : X) :
    inner ℝ (galerkinStiffness a X hX x) y =
      a.scalarForm (X.inclusion hX x) (X.inclusion hX y) := by
  change inner ℝ ((toDual ℝ X).symm
    (a.form.bilinearComp (conformingEnergyLift a X hX) (conformingEnergyLift a X hX) x)) y = _
  rw [toDual_symm_apply]
  rfl

theorem galerkinStiffness_symmetric : (galerkinStiffness a X hX).IsSymmetric := by
  intro x y
  calc
    inner ℝ (galerkinStiffness a X hX x) y =
        a.scalarForm (X.inclusion hX x) (X.inclusion hX y) := galerkinStiffness_form a X hX x y
    _ = a.scalarForm (X.inclusion hX y) (X.inclusion hX x) := a.symmetric _ _
    _ = inner ℝ (galerkinStiffness a X hX y) x := (galerkinStiffness_form a X hX y x).symm
    _ = inner ℝ x (galerkinStiffness a X hX y) := real_inner_comm _ _

theorem galerkinStiffness_nonneg (x : X) : 0 ≤ inner ℝ (galerkinStiffness a X hX x) x := by
  rw [galerkinStiffness_form]
  obtain ⟨c,hc,hcoer⟩ := a.coercive
  exact (mul_nonneg (mul_nonneg hc.le (norm_nonneg _)) (norm_nonneg _)).trans
    (hcoer (a.valueEquiv.symm (X.inclusion hX x)))

theorem galerkinStiffness_unique (A : X →L[ℝ] X)
    (hA : ∀ x y, inner ℝ (A x) y = a.scalarForm (X.inclusion hX x) (X.inclusion hX y)) :
    A = galerkinStiffness a X hX := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [hA,galerkinStiffness_form]

theorem galerkinStiffness_defect_zero (x y : X) :
    inner ℝ (galerkinStiffness a X hX x) y =
      a.scalarForm ((conformingReconstruction a.V X hX).R x)
        ((conformingReconstruction a.V X hX).R y)+(0 : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) x y := by
  simpa only [conformingReconstruction,LinearMap.zero_apply,add_zero]
      using galerkinStiffness_form a X hX x y

end Papers.arxiv_2610_02983.Physical
