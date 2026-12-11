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

public import Papers.arxiv_2610_02983.Spatial.StretchedHilbertState
public import Papers.arxiv_2610_02983.Spatial.StretchedObservation
public import Papers.arxiv_2610_02983.Spatial.FiniteDiagonalOperator
import Mathlib.Analysis.Normed.Module.Seminorm.Norm

/-! The weighted physical state and control seminorms on mass-encoded Euclidean coordinates. -/
public noncomputable section

open Finset MeasureTheory Set
namespace Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid

variable {d : ℕ} (G : TensorGrid d)

/-- Physical weights act diagonally on nodal values before mass encoding. -/
@[expose] def hilbertWeight (σ : SpatialCoordinates d → ℝ) :
    G.HilbertState →ₗ[ℝ] G.HilbertState :=
  G.massCoordinates.toLinearMap.comp
    ((finiteDiagonalOperatorFamily (fun i => σ (G.node (cartesianInteriorLatticeIndex G.count i)))
      ).toLinearMap.comp G.massCoordinates.symm.toLinearMap)

theorem hilbertWeight_encode (σ : SpatialCoordinates d → ℝ)
    (f : CartesianInteriorIndex G.count → ℝ) :
    G.hilbertWeight σ (G.massCoordinates f) =
      G.massCoordinates (fun i => σ (G.node (cartesianInteriorLatticeIndex G.count i)) * f i) := by
  unfold hilbertWeight
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

/-- The Hilbert norm of the weighted state in the physical masses. -/
@[expose] def hilbertStateSeminorm (σ : SpatialCoordinates d → ℝ) : Seminorm ℝ G.HilbertState :=
  (normSeminorm ℝ G.HilbertState).comp (G.hilbertWeight σ)

theorem hilbertStateSeminorm_encode (σ : SpatialCoordinates d → ℝ)
    (f : CartesianInteriorIndex G.count → ℝ) :
    G.hilbertStateSeminorm σ (G.massCoordinates f) = G.nodalNorm σ f := by
  change ‖G.hilbertWeight σ (G.massCoordinates f)‖ = _
  rw [G.hilbertWeight_encode]
  let a (i : CartesianInteriorIndex G.count) := σ (G.node (cartesianInteriorLatticeIndex G.count i))
    * f i
  have he := (real_inner_self_eq_norm_sq (G.massCoordinates a)).symm.trans
    (G.massCoordinates_inner a a)
  symm
  apply (Real.sqrt_eq_iff_eq_sq (sum_nonneg fun i _ =>
    mul_nonneg (G.mass_pos i).le (sq_nonneg _)) (norm_nonneg _)).mpr
  simpa only [a, sq, mul_assoc] using he.symm

/-- The regional Hilbert control has one Euclidean coordinate per observed physical node. -/
abbrev HilbertControl (ω : Set (SpatialCoordinates d)) := EuclideanSpace ℝ (G.ObservedIndex ω)

/-- Restrict the encoded Hilbert state to the observed physical nodes. -/
@[expose] def hilbertObserve (ω : Set (SpatialCoordinates d)) :
    G.HilbertState →ₗ[ℝ] G.HilbertControl ω :=
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp
    ((G.observe ω).comp (WithLp.linearEquiv 2 ℝ _).toLinearMap)

/-- Multiply regional physical nodal values by their square-root masses. -/
@[expose] def controlMassCoordinates (ω : Set (SpatialCoordinates d)) :
    (G.ObservedIndex ω → ℝ) →ₗ[ℝ] G.HilbertControl ω :=
  (G.hilbertObserve ω).comp (G.massCoordinates.toLinearMap.comp (G.extendControl ω))

/-- Zero extension of an encoded control into the full physical Hilbert space. -/
@[expose] def hilbertExtendControl (ω : Set (SpatialCoordinates d)) :
    G.HilbertControl ω →ₗ[ℝ] G.HilbertState :=
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp
    ((G.extendControl ω).comp (WithLp.linearEquiv 2 ℝ _).toLinearMap)

theorem hilbertObserve_encode (ω : Set (SpatialCoordinates d))
    (f : CartesianInteriorIndex G.count → ℝ) :
    G.hilbertObserve ω (G.massCoordinates f) = G.controlMassCoordinates ω (G.observe ω f) := by
  classical
  ext i
  change _ * f i.val = _ * G.extendControl ω (G.observe ω f) i.val
  simp only [extendControl, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left i.property]
  rfl

theorem hilbertExtendControl_encode (ω : Set (SpatialCoordinates d)) (f : G.ObservedIndex ω → ℝ) :
    G.hilbertExtendControl ω (G.controlMassCoordinates ω f) =
      G.massCoordinates (G.extendControl ω f) := by
  classical
  ext i
  change G.extendControl ω (G.observe ω (G.massCoordinates (G.extendControl ω f)).ofLp) i =
    _ * G.extendControl ω f i
  by_cases hi : G.node (cartesianInteriorLatticeIndex G.count i) ∈ ω <;>
    simp [extendControl, observe, massCoordinates, hi]

/-- The weighted norm of a regional control, using its own nodal masses. -/
@[expose] def hilbertControlSeminorm (ω : Set (SpatialCoordinates d))
    (σ : SpatialCoordinates d → ℝ) :
    Seminorm ℝ (G.HilbertControl ω) := (G.hilbertStateSeminorm σ).comp (G.hilbertExtendControl ω)

theorem hilbertControlSeminorm_encode (ω : Set (SpatialCoordinates d))
    (σ : SpatialCoordinates d → ℝ) (f : G.ObservedIndex ω → ℝ) :
    G.hilbertControlSeminorm ω σ (G.controlMassCoordinates ω f) = G.observedNorm ω σ f := by
  change G.hilbertStateSeminorm σ (G.hilbertExtendControl ω (G.controlMassCoordinates ω f)) = _
  rw [G.hilbertExtendControl_encode, G.hilbertStateSeminorm_encode, G.nodalNorm_extendControl]

end Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid
