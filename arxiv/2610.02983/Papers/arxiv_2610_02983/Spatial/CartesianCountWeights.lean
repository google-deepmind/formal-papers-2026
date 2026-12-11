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

public import Papers.arxiv_2610_02983.Spatial.CartesianPhysicalControlIsometry
public import Papers.arxiv_2610_02983.Spatial.PhysicalFiniteWeights

/-! Exact counting-L² images of the original Cartesian state and control weights. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ}
attribute [local instance] Classical.propDecidable

/-- The linear isometry from the physical Cartesian state space to counting-measure L² on
interior grid indices. -/
@[expose]
def cartesianCountLpEquiv (δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j) (N : Fin d → ℕ) :
    CartesianPhysicalState δ hδ N ≃ₗᵢ[ℝ] Lp ℝ 2 (Measure.count : Measure (CartesianInteriorIndex N))
      :=
  PhysicalFiniteSpace.countLpEquiv

/-- The observed Cartesian state in counting-measure L², obtained by applying the adjoint of the
control extension and then the extension itself. -/
@[expose]
def cartesianCountObservation (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (ω : Set (SpatialCoordinates d)) :
    CartesianPhysicalState δ hδ N →ₗ[ℝ] Lp ℝ 2 (Measure.count : Measure (CartesianInteriorIndex N))
      :=
  (cartesianCountLpEquiv δ hδ N).toLinearMap.comp
    ((cartesianPhysicalControlExtension o δ hδ N ω).toLinearMap.comp
      (cartesianPhysicalControlExtension o δ hδ N ω).adjoint.toLinearMap)

theorem cartesianCountObservation_norm (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (ω : Set (SpatialCoordinates d)) (f : CartesianPhysicalState δ hδ N) :
    ‖cartesianCountObservation o δ hδ N ω f‖ =
      ‖(cartesianPhysicalControlExtension o δ hδ N ω).adjoint f‖ := by
  change ‖cartesianCountLpEquiv δ hδ N (cartesianPhysicalControlExtension o δ hδ N ω
    ((cartesianPhysicalControlExtension o δ hδ N ω).adjoint f))‖ = _
  rw [LinearIsometryEquiv.norm_map,cartesianPhysicalControlExtension_norm]

/-- The bounded spatial profile on counting measure obtained by sampling r at the interior
Cartesian grid points. -/
@[expose]
def cartesianCountProfile (o δ : Fin d → ℝ) (N : Fin d → ℕ)
    (r : SpatialCoordinates d → ℝ) (R : ℝ) (hR : 0 ≤ R) (hr : ∀ x, |r x| ≤ R) :
    SpatialProfile (Measure.count : Measure (CartesianInteriorIndex N)) :=
  SpatialProfile.ofFinite (fun a => r (cartesianInteriorPoint o δ N a)) R hR
    (fun a => hr (cartesianInteriorPoint o δ N a))

theorem cartesianCountProfile_seminorm (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (r : SpatialCoordinates d → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hr : ∀ x, |r x| ≤ R) (w : TimeWeight) (τ t : ℝ) (f : CartesianPhysicalState δ hδ N) :
    ((cartesianCountProfile o δ N r R hR hr).multiplier w τ t).seminorm
      (cartesianCountLpEquiv δ hδ N f) =
    cartesianStateSeminorm o δ hδ N (fun x => w.q t ^ τ * Real.exp (r x*w.q t)) f := by
  exact PhysicalFiniteSpace.countLpEquiv_weighted_norm
    ((cartesianCountProfile o δ N r R hR hr).multiplier w τ t) f

theorem cartesianCountProfile_observation (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (ω : Set (SpatialCoordinates d)) (r : SpatialCoordinates d → ℝ)
    (R : ℝ) (hR : 0 ≤ R) (hr : ∀ x, |r x| ≤ R) (w : TimeWeight) (τ t : ℝ)
    (f : CartesianPhysicalState δ hδ N) :
    ((cartesianCountProfile o δ N r R hR hr).multiplier w τ t).seminorm
      (cartesianCountObservation o δ hδ N ω f) =
    cartesianControlSeminorm o δ hδ N ω (fun x => w.q t ^ τ * Real.exp (r x*w.q t))
      ((cartesianPhysicalControlExtension o δ hδ N ω).adjoint f) := by
  change ((cartesianCountProfile o δ N r R hR hr).multiplier w τ t).seminorm
    (cartesianCountLpEquiv δ hδ N (cartesianPhysicalControlExtension o δ hδ N ω
      ((cartesianPhysicalControlExtension o δ hδ N ω).adjoint f))) = _
  rw [cartesianCountProfile_seminorm,cartesianPhysicalControlExtension_seminorm]

end Papers.arxiv_2610_02983
