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

public import Papers.arxiv_2610_02983.Control.PotentialGalerkin
public import Papers.arxiv_2610_02983.Spatial.PeriodicPotentialHeat
public import Papers.arxiv_2610_02983.Transfer.DirichletHeatGeometry
public import Papers.arxiv_2610_02983.Control.GalerkinHeatData

/-! Continuous heat geometry for Galerkin transfer with an integrated spatial potential. -/

public noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2610_02983.Physical

variable {d : ℕ}

private theorem representative_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D D' : Submodule ℝ H} (h : D = D') (u : ℝ → H) (t : ℝ) :
    (domainRepresentative D u t : H) = (domainRepresentative D' u t : H) := by
  subst D'
  rfl

private theorem positive_potential_conforming_one {S : Set (SpatialCoordinates d)}
    (hS : IsOpen S) (hd : 0 < d) (hb : Bornology.IsBounded S)
    (potential : BoundedMultiplier (volume.restrict S))
    (hpos : ∀ᵐ x ∂volume.restrict S, 0 ≤ potential.value x)
    (ρ : SpatialProfile (volume.restrict S)) (W : Set (SpatialCoordinates d))
    (hW : MeasurableSet W) (X : Submodule ℝ (Lp ℝ 2 (volume.restrict S))) [FiniteDimensional ℝ X]
    (g : TimeGrid) (w : TimeWeight) (s : Orientation) (C : ℝ)
    (U : PeriodicWeakTrajectory g
      (positivePotentialOriginalForm hS hd hb potential hpos).model.domain
      (positivePotentialOriginalForm hS hd hb potential hpos).model.operator)
    (hh : timeSq g w.q 3 (fun t ↦ (ρ.expMultiplier (w.q t)).seminorm) U.value +
      timeSq g w.q 1 (fun t ↦ (ρ.expMultiplier (w.q t)).seminorm)
        (fun t ↦ WeakSobolevJet.field 1 (dirichletDomainJet hS hd hb
          ((dirichletUnperturbedTrajectory hS hd hb potential hpos U).domainValue t))) ≤
      C * (timeSq g w.q 0 (fun t ↦ (ρ.expMultiplier (w.q t)).seminorm)
        (fun t ↦ s.sign • U.derivative t +
          (positivePotentialOriginalForm hS hd hb potential hpos).model.operator (U.domainValue t))
        + timeSq g w.q 3 (fun t ↦ (ρ.expMultiplier (w.q t)).seminorm)
          (fun t ↦ (BoundedMultiplier.cutoff W hW).map (U.value t)))) :
    let Q := positivePotentialOriginalForm hS hd hb potential hpos
    let p := conformingHeatGeometry Q ρ heatDifferentialFamily W hW X w
    p.continuousEnergy g (p.trajectory g Q.domain_le U) ≤ C *
      (timeSq g w.q 0 p.space
        (fun t ↦ s.sign • U.derivative t + Q.model.operator (U.domainValue t)) +
      timeSq g w.q CarlemanExponents.heat.o p.observation
        (fun t ↦ (U.domainValue t : Lp ℝ 2 (volume.restrict S)))) := by
  let A := boundedDirichletOriginalForm hS hd hb
  let Q := positivePotentialOriginalForm hS hd hb potential hpos
  let V := dirichletUnperturbedTrajectory hS hd hb potential hpos U
  let p := conformingHeatGeometry Q ρ heatDifferentialFamily W hW X w
  let q := conformingHeatGeometry A ρ heatDifferentialFamily W hW X w
  have hreps (t : ℝ) : (U.domainValue t : Lp ℝ 2 (volume.restrict S)) =
      (V.domainValue t : Lp ℝ 2 (volume.restrict S)) :=
    representative_eq (positivePotentialOriginalForm_domain hS hd hb potential hpos) U.value t
  have htraj : p.trajectory g Q.domain_le U = q.trajectory g A.domain_le V := by
    funext t
    exact Subtype.ext (hreps t)
  let state := conformingWeightedState X ρ w
  let space := fun t ↦ (ρ.multiplier w 0 t).seminorm (E := ℝ)
  have hstate (t : ℝ) (x : X) (hx : state t x = 0) : x = 0 := by
    have hz : (x : Lp ℝ 2 (volume.restrict S)) = 0 := (ρ.seminorm_definite w 0 t _).mp hx
    calc
      x = X.orthogonalProjectionOnto (x : Lp ℝ 2 (volume.restrict S)) :=
        (X.orthogonalProjectionOnto_mem_subspace_eq_self x).symm
      _ = 0 := by rw [hz, map_zero]
  have hspace := fun t f ↦ (ρ.seminorm_definite w 0 t (f : Lp ℝ 2 (volume.restrict S))).mp
  have hL := dirichletHeatGeometry_energy hS hd hb w ρ W hW
    state space space hstate hspace hspace g V
  have hO := dirichletHeatGeometry_observation hS hd hb w ρ W hW
    state space space hstate hspace hspace g V
  have hR := ρ.timeSq_eq_exp_of_eqOn g w w.q (fun _ _ ↦ rfl) 0
    (fun t ↦ s.sign • U.derivative t + Q.model.operator (U.domainValue t))
  have hf : (fun t ↦ (U.domainValue t : Lp ℝ 2 (volume.restrict S))) =
      (fun t ↦ (V.domainValue t : Lp ℝ 2 (volume.restrict S))) := funext hreps
  have lhs := (congrArg (p.continuousEnergy g) htraj).trans hL
  have obs := (congrArg (timeSq g w.q CarlemanExponents.heat.o p.observation) hf).trans hO
  exact lhs.trans_le (hh.trans_eq (congrArg (C * ·) (congrArg₂ (· + ·) hR obs).symm))

/-- The periodic estimate for the perturbed Dirichlet heat operator in the exact energy and
observation geometry used by conforming Galerkin transfer. -/
theorem positive_potential_conforming_continuous_data {ι : Type*} [Finite ι] (hd : 0 < d)
    (ℓ : ι → SpatialCoordinates d →L[ℝ] ℝ) (b : ι → ℝ)
    (hb : Bornology.IsBounded {x | ∀ i, b i<ℓ i x})
    {W : Set (SpatialCoordinates d)} (hW : IsOpen W) (hne : W.Nonempty)
    (hWS : W ⊆ {x | ∀ i, b i<ℓ i x})
    (potential : BoundedMultiplier (volume.restrict {x | ∀ i, b i < ℓ i x}))
    (hpos : ∀ᵐ x ∂volume.restrict {x | ∀ i, b i < ℓ i x}, 0 ≤ potential.value x) :
    ∃ (c : SpatialCoordinates d) (l β qc C : ℝ), c ∈ W ∧ ∃ hl : 1 ≤ l,
      0 < β ∧ β ≤ 1 ∧ 1 ≤ qc ∧ 0 < C ∧
      (∀ x, -2 < interiorCarlemanProfile c l x ∧ interiorCarlemanProfile c l x ≤ -1) ∧
      let B := positivePotentialOriginalForm (finite_halfspace_isOpen ℓ b) hd hb potential hpos
      let ρ := interiorSpatialProfile (volume.restrict ({x | ∀ i,
        b i<ℓ i x})) c (zero_le_one.trans hl)
      ∀ (X : Submodule ℝ (Lp ℝ 2 (volume.restrict ({x | ∀ i, b i<ℓ i x}))))
        [FiniteDimensional ℝ X] (g : TimeGrid) (w : TimeWeight), IntervalQClass w.q g.period β qc →
      let p := conformingHeatGeometry B ρ heatDifferentialFamily W hW.measurableSet X w
      ∀ (s : Orientation) (U : PeriodicWeakTrajectory g B.model.domain B.model.operator),
        p.continuousEnergy g (p.trajectory g B.domain_le U) ≤ C *
          (timeSq g w.q 0 p.space (fun t => s.sign • U.derivative t+B.model.operator
              (U.domainValue t))+
            timeSq g w.q CarlemanExponents.heat.o p.observation
              (fun t => (U.domainValue t : Lp ℝ 2 (volume.restrict ({x | ∀ i, b i<ℓ i x}))))) := by
  have bound := finite_halfspace_positive_potential_heat_CE hd ℓ b hb hW hne hWS potential hpos
  refine bound.imp fun c shape ↦ ?_
  refine shape.imp fun l weight ↦ ?_
  refine weight.imp fun β threshold ↦ ?_
  refine threshold.imp fun qc constant ↦ ?_
  refine constant.imp fun C profile ↦ ?_
  refine ⟨profile.1, ?_⟩
  refine profile.2.imp fun hl spec ↦ ?_
  obtain ⟨hβ, hβ1, hqc, hC, hρ, hce⟩ := spec
  refine ⟨hβ, hβ1, hqc, hC, hρ, ?_⟩
  dsimp only
  intro X _ g w hq s U
  apply positive_potential_conforming_one (finite_halfspace_isOpen ℓ b) hd hb potential hpos
    _ W hW.measurableSet X g w s C U
  exact hce g w hq s.sign (by cases s <;> simp [Orientation.sign]) U

end Papers.arxiv_2610_02983.Physical
