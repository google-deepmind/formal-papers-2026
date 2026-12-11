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

public import Papers.arxiv_2610_02983.Control.ConformingPhysicalControl
public import Papers.arxiv_2610_02983.Control.PhysicalTransferGeometry
public import Papers.arxiv_2610_02983.Transfer.HeatScaleUniform

/-! Actual consistent-mass reconstruction and original numerical/continuous
assumptions for a conforming heat family. No discrete CE is stored as data. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983.Physical
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {ν : Measure Ω}
  (V X : Submodule ℝ (Lp E 2 ν)) [CompleteSpace X] (hX : X ≤ V)

/-- The inclusion of X into V paired with its ambient L² adjoint, the projection onto X. -/
@[expose] def conformingReconstruction : Reconstruction V X where
  R := X.inclusion hX
  J := X.orthogonalProjectionOnto.toLinearMap
  mass_adjoint v z := by
    change inner ℝ (X.orthogonalProjectionOnto v) z = inner ℝ v (z : Lp E 2 ν)
    rw [X.inner_orthogonalProjectionOnto_eq_of_mem_right]

theorem conformingReconstruction_RH (x : X) :
    (conformingReconstruction V X hX).RH x = (x : Lp E 2 ν) := rfl

/-- The conforming load interface with orthogonal projection to X and identity ambient lift. -/
@[expose]
def conformingLoad : LoadInterface (conformingReconstruction V X hX) (Lp E 2 ν) where
  Γ := X.orthogonalProjectionOnto
  lift := id
  compatible _ := rfl

omit [CompleteSpace X] in
/-- The weighted L² seminorm restricted to the conforming discrete state space at time t. -/
@[expose]
def conformingWeightedState (ρ : SpatialProfile ν) (w : TimeWeight) (t : ℝ) : Seminorm ℝ X :=
  (ρ.multiplier w 0 t).seminorm.comp X.subtype

omit [CompleteSpace X] in
theorem conformingWeightedState_definite (ρ : SpatialProfile ν) (w : TimeWeight)
    (t : ℝ) (x : X) (hx : conformingWeightedState X ρ w t x = 0) : x = 0 := by
  apply Subtype.ext
  exact (ρ.seminorm_definite w 0 t (x : Lp E 2 ν)).mp hx

end Papers.arxiv_2610_02983.Physical

public noncomputable section
open MeasureTheory Set
namespace Papers.arxiv_2610_02983.Physical
variable {d : ℕ} {ν : Measure (SpatialCoordinates d)}
  [IsFiniteMeasureOnCompacts ν] [IsLocallyFiniteMeasure ν]
  {S : Set (SpatialCoordinates d)} {hS : IsOpen S} {hν : ∀ᵐ x ∂ν, x ∈ S}
  (a : OriginalForm (m := CarlemanExponents.heat.m) hS hν)
  (hD : a.model.domain ≤ sobolevSubspace d (2 * CarlemanExponents.heat.m) ν S)
  (ρ : SpatialProfile ν)
  {Z : Fin CarlemanExponents.heat.m → Type*}
  [∀ j, NormedAddCommGroup (Z j)] [∀ j, InnerProductSpace ℝ (Z j)]
  (P : ∀ j : Fin CarlemanExponents.heat.m, DifferentialExpression ν
    (fun k : Fin (CarlemanExponents.heat.m + 1) => DerivativeFiber d k.val) (Z j) (j.val + 1))
  (obs : Set (SpatialCoordinates d)) (hobs : MeasurableSet obs)
  (X : Submodule ℝ (Lp ℝ 2 ν)) [CompleteSpace X] (hX : X ≤ a.V)
  (A : X →L[ℝ] X) (defect : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
  (g : TimeGrid) (w : TimeWeight)

/-- This geometry uses the actual L2 inclusion and indicator observation. -/
@[expose]
def conformingHeatGeometry : TransferGeometry a.V X (Lp ℝ 2 ν) (Lp ℝ 2 ν) CarlemanExponents.heat :=
  sobolevGeometry hS hν a.sobolev w ρ P obs hobs
    (conformingWeightedState X ρ w) (fun t => (ρ.multiplier w 0 t).seminorm)
    (fun t => (ρ.multiplier w 0 t).seminorm)
    (conformingWeightedState_definite X ρ w)
    (fun t f => (ρ.seminorm_definite w 0 t f).mp)
    (fun t f => (ρ.seminorm_definite w 0 t f).mp)

/-- Original A2/A3, N1--N5 and continuous A4, for the actual conforming
reconstruction. Concrete finite-element estimates are still to supply these
fields; neither periodic discrete CE nor physical observability is a field. -/
structure ConformingHeatData (c C Ccomm τStar Ctime Csuper Cnum Cce mesh : ℝ)
    (errors : ErrorScales) where
  allowed : Section3.AllowedFamily hS hν a.sobolev hD a.scalarForm a.model.operator ρ w c C Ccomm
      τStar
  /-- The discrete transfer estimates for the conforming reconstruction, load and observation. -/
  numerical : Section5.NumericalData a hD (conformingReconstruction a.V X hX)
    A.toLinearMap defect (conformingLoad a.V X hX)
    (conformingAmbientControl X obs hobs).adjoint.toLinearMap g w ρ obs hobs
    (conformingWeightedState X ρ w) (fun t => (ρ.multiplier w 0 t).seminorm)
    (fun t => (ρ.multiplier w 0 t).seminorm) τStar Ctime Csuper Cnum mesh errors
  continuous : ∀ (s : Orientation) (U : PeriodicWeakTrajectory g a.model.domain a.model.operator),
    (conformingHeatGeometry a ρ P obs hobs X w).continuousEnergy g
      ((conformingHeatGeometry a ρ P obs hobs X w).trajectory g a.domain_le U) ≤ Cce *
      (timeSq g w.q 0 (conformingHeatGeometry a ρ P obs hobs X w).space
        (fun t => s.sign • U.derivative t+a.model.operator (U.domainValue t))+
      timeSq g w.q CarlemanExponents.heat.o (conformingHeatGeometry a ρ P obs hobs X w).observation
        (fun t => (U.domainValue t : Lp ℝ 2 ν)))

end Papers.arxiv_2610_02983.Physical

end
