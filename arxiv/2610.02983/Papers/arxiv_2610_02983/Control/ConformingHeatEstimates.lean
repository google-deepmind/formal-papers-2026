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

/-! Full periodic Carleman estimates and the physical load estimate for conforming heat data. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983.Physical
section

variable {d : ℕ} {S : Set (SpatialCoordinates d)}
  {hS : IsOpen S}
  (a : OriginalForm (m := CarlemanExponents.heat.m) (ν := volume.restrict S)
    hS (ae_restrict_mem hS.measurableSet))
  (hD : a.model.domain ≤ sobolevSubspace d (2 * CarlemanExponents.heat.m) (volume.restrict S) S)
  (ρ : SpatialProfile (volume.restrict S)) (hρ : SmoothOnClosure ρ.value S)
  {Z : Fin CarlemanExponents.heat.m → Type*}
  [∀ j, NormedAddCommGroup (Z j)] [∀ j, InnerProductSpace ℝ (Z j)]
  (P : ∀ j : Fin CarlemanExponents.heat.m, DifferentialExpression (volume.restrict S)
    (fun k : Fin (CarlemanExponents.heat.m + 1) => DerivativeFiber d k.val) (Z j) (j.val + 1))
  (obs : Set (SpatialCoordinates d)) (hobs : MeasurableSet obs)

/-- The full nodal energy against the load and the discrete residual, and its consequence for
a physical load projected onto the finite-dimensional state space. -/
@[expose] def ConformingHeatEstimates
    (X : Submodule ℝ (Lp ℝ 2 (volume.restrict S))) [CompleteSpace X] (hX : X ≤ a.V)
    (A : X →L[ℝ] X) (g : TimeGrid) (w : TimeWeight) (C : ℝ) : Prop :=
  let r := conformingReconstruction a.V X hX
  let l := conformingLoad a.V X hX
  let B := (conformingAmbientControl X obs hobs).adjoint.toLinearMap
  let p := conformingHeatGeometry a ρ P obs hobs X w
  (∀ (s : Orientation) (f : g.Sequence (Lp ℝ 2 (volume.restrict S))) (z : g.Sequence X),
    s.difference g z + g.map A.toLinearMap z = (fun i ↦ l.Γ (f i)) →
    p.nodeEnergy g r z ≤ C * (p.loadSq g f + p.observationSq g B z)) ∧
  (∀ (s : Orientation) (z : g.Sequence X), p.nodeEnergy g r z ≤ C *
    (g.weightedSq (p.node g p.state) (s.difference g z + g.map A.toLinearMap z) +
      p.observationSq g B z)) ∧
  PhysicalLoadCarleman ρ w g A X.subtype B X.orthogonalProjectionOnto.toLinearMap C

end

variable {d : ℕ} {S : Set (SpatialCoordinates d)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (hΩ : IsBoundedLipschitzDomain S E)
  (a : OriginalForm (m := CarlemanExponents.heat.m) (ν := volume.restrict S)
    hΩ.isOpen (ae_restrict_mem hΩ.isOpen.measurableSet))
  (hD : a.model.domain ≤ sobolevSubspace d (2 * CarlemanExponents.heat.m) (volume.restrict S) S)
  (ρ : SpatialProfile (volume.restrict S)) (hρ : SmoothOnClosure ρ.value S)
  {Z : Fin CarlemanExponents.heat.m → Type*}
  [∀ j, NormedAddCommGroup (Z j)] [∀ j, InnerProductSpace ℝ (Z j)]
  (P : ∀ j : Fin CarlemanExponents.heat.m, DifferentialExpression (volume.restrict S)
    (fun k : Fin (CarlemanExponents.heat.m + 1) => DerivativeFiber d k.val) (Z j) (j.val + 1))
  (obs : Set (SpatialCoordinates d)) (hobs : MeasurableSet obs)

include hρ in
/-- Uniform full nodal-energy estimates for the load and the residual of a conforming heat
scheme, together with the physical load estimate. Both time orientations are covered. -/
theorem conforming_heat_estimates_uniform
    (Cap Creg c C Ccomm β τStar Ctime Csuper δnum Cnum Cce : ℝ)
    (hCap : 0 ≤ Cap) (hc : 0 < c) (hC : 0 ≤ C) (hCc : 0 ≤ Ccomm) (hβ : 0 < β) (hτ : 0 ≤ τStar)
    (hCt : 0 ≤ Ctime) (hCs : 0 ≤ Csuper) (hδ : 0 < δnum) (hCn : 0 ≤ Cnum) (hCce : 0 ≤ Cce)
    (hcover : max (CarlemanExponents.heat.dStar / 2) (CarlemanExponents.heat.bStar / 2) ≤ τStar)
    (hell : ∀ v : a.model.domain,
      ‖domainSobolevJet hΩ.isOpen (ae_restrict_mem hΩ.isOpen.measurableSet) hD v‖ ≤
        Creg * ‖a.model.operator v‖) :
    ∃ κ h0 Δ0 CCE : ℝ,
      0 < κ ∧ 0 < h0 ∧ h0 ≤ 1 ∧ 0 < Δ0 ∧ Δ0 ≤ 1 ∧ 0 < CCE ∧
      ∀ (X : Submodule ℝ (Lp ℝ 2 (volume.restrict S))) [CompleteSpace X]
        (hX : X ≤ a.V) (A : X →L[ℝ] X) (defect : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
        (g : TimeGrid) (w : TimeWeight), TimeWeightRegularity w g β →
        ∀ (mesh : ℝ) (errors : ErrorScales), 0 < mesh → mesh ≤ h0 → g.dt ≤ Δ0 →
        w.max ≤ κ*min (mesh^(-(4/5:ℝ))) (g.dt^(-(2/5:ℝ))) →
        errors.aE ≤ Cap*mesh → errors.a₀+errors.ηA ≤ Cap*mesh^2 →
        ConformingHeatData a hD ρ P obs hobs X hX A defect g w
          c C Ccomm τStar Ctime Csuper Cnum Cce mesh errors →
        ConformingHeatEstimates a ρ P obs hobs X hX A g w CCE := by
  have uniform :=
    a.heat_scale_uniform hΩ hD ρ hρ P obs hobs Cap Creg c C Ccomm β τStar Ctime Csuper δnum Cnum Cce
      hCap hc hC hCc hβ hτ hCt hCs hδ hCn hCce hcover hell
  have hMesh := uniform.choose_spec
  have hTime := hMesh.choose_spec
  have hConstant := hTime.choose_spec
  let CCE := hConstant.choose
  have bounds := hConstant.choose_spec
  refine ⟨uniform.choose, hMesh.choose, hTime.choose, CCE, bounds.1, bounds.2.1, bounds.2.2.1,
    bounds.2.2.2.1, bounds.2.2.2.2.1, bounds.2.2.2.2.2.1, ?_⟩
  have ht := bounds.2.2.2.2.2.2
  intro X _ hX A defect g w hw mesh errors hx hx0 hdt hscale haE ha0 N
  let r := conformingReconstruction a.V X hX
  let l := conformingLoad a.V X hX
  let p := conformingHeatGeometry a ρ P obs hobs X w
  have he := ht X (Lp ℝ 2 (volume.restrict S)) (Lp ℝ 2 (volume.restrict S))
    r A.toLinearMap defect l (conformingAmbientControl X obs hobs).adjoint.toLinearMap
    (conformingWeightedState X ρ w) (fun t => (ρ.multiplier w 0 t).seminorm)
    (fun t => (ρ.multiplier w 0 t).seminorm) (conformingWeightedState_definite X ρ w)
    (fun t f => (ρ.seminorm_definite w 0 t f).mp)
    (fun t f => (ρ.seminorm_definite w 0 t f).mp)
    g w hw N.allowed mesh errors hx hx0 hdt hscale
    (by simpa only [CarlemanExponents.heat,pow_one] using haE)
    (by simpa only [CarlemanExponents.heat,Nat.mul_one] using ha0) N.numerical N.continuous
  refine ⟨he.1, ?_, ?_⟩
  · apply he.2 (fun x ↦ (x : Lp ℝ 2 (volume.restrict S)))
    · exact fun x ↦ X.orthogonalProjectionOnto_mem_subspace_eq_self x
    · intro i x
      exact N.numerical.reconstruction_upper i x
  · exact physical_load_carleman_of_transfer ρ w g p rfl r A X.subtype
      (conformingAmbientControl X obs hobs).adjoint.toLinearMap
      (conformingAmbientControl X obs hobs).adjoint.toLinearMap
      X.orthogonalProjectionOnto.toLinearMap CCE (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) he.1

end Papers.arxiv_2610_02983.Physical
