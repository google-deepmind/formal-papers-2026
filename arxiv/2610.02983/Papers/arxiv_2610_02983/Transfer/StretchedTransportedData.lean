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
public import Papers.arxiv_2610_02983.Spatial.StretchedTestGeometry
public import Papers.arxiv_2610_02983.Spatial.LocalWeightedNorm
public import Papers.arxiv_2610_02983.Spatial.BoxDirichletRegularity
public import Papers.arxiv_2610_02983.Transfer.OriginalData

/-! Reconstruction, loads and the full numerical data on the fixed physical chart box. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983.StretchedCartesian

variable {d : ℕ}

namespace TensorGrid

variable (G : TensorGrid d) {S : Set (SpatialCoordinates d)}

/-- The physical P1 reconstruction and its mass adjoint on the identified Dirichlet space. -/
@[expose] def hilbertReconstructionOn (e : G.domain = S) :
    Reconstruction (dirichletSubspace S) G.HilbertState :=
  e ▸ G.hilbertReconstruction

/-- The physical right inverse on the fixed box retains the same nodal load space. -/
@[expose] def hilbertLoadOn (e : G.domain = S) :
    LoadInterface (G.hilbertReconstructionOn e) G.HilbertState := by
  subst S
  exact G.hilbertLoadInterface

theorem hilbertLoadOn_Γ (e : G.domain = S) (z : G.HilbertState) :
    (G.hilbertLoadOn e).Γ z = z := by
  subst S
  rfl

/-- The same spatial phase as a bounded profile for the grid's restricted volume. -/
@[expose] def profileOnGrid (e : G.domain = S) (ρ : SpatialProfile (volume.restrict S)) :
    SpatialProfile (volume.restrict G.domain) :=
  e.symm ▸ ρ

theorem profileOnGrid_value (e : G.domain = S) (ρ : SpatialProfile (volume.restrict S)) :
    (G.profileOnGrid e ρ).value = ρ.value := by
  subst S
  rfl

theorem profileOnGrid_signed_multiplier (e : G.domain = S)
    (ρ : SpatialProfile (volume.restrict S)) (s : Bool) (w : TimeWeight) (τ t : ℝ) :
    (((G.profileOnGrid e ρ).signed s).multiplier w τ t) =
      (((ρ.signed s).multiplier w τ t).onSubdomain e.le) := by
  subst S
  rfl

/-- The L² reconstruction on the fixed box equals the transported physical nodal interpolant. -/
theorem hilbertReconstructionOn_RH (e : G.domain = S) (f : CartesianInteriorIndex G.count → ℝ) :
    (G.hilbertReconstructionOn e).RH (G.massCoordinates f) =
      (e ▸ G.reconstruction f : Lp ℝ 2 (volume.restrict S)) := by
  subst S
  exact G.hilbertReconstruction_RH f

theorem hilbertReconstructionOn_J (e : G.domain = S) (v : Lp ℝ 2 (volume.restrict S)) :
    (G.hilbertReconstructionOn e).J v =
      G.massCoordinates (G.moment (e.symm ▸ v)) := by
  subst S
  exact G.hilbertReconstruction_J v

theorem hilbertLoadOn_lift (e : G.domain = S) (z : G.HilbertState) :
    (G.hilbertLoadOn e).lift z =
      (e ▸ G.loadLift (G.massCoordinates.symm z) : Lp ℝ 2 (volume.restrict S)) := by
  subst S
  rfl

theorem hilbertReconstructionOn_injective (e : G.domain = S) :
    Function.Injective (G.hilbertReconstructionOn e).R := by
  subst S
  exact G.hilbertReconstruction_injective

/-- H² regularity for the fixed Dirichlet realization applies to the same grid domain. -/
theorem domainBoundOnGrid (e : G.domain = S) (hS : IsOpen S) (hb : Bornology.IsBounded S)
    (hd : 0 < d)
    (hD : (boundedDirichletOriginalForm hS hd hb).model.domain ≤
      sobolevSubspace d (2 * 1) (volume.restrict S) S) :
    (boundedDirichletOriginalForm (openCoordinateBox_isOpen _ _) hd
      (openCoordinateBox_isBounded _ _)).model.domain ≤
        sobolevSubspace d (2 * 1) (volume.restrict G.domain) G.domain := by
  subst S
  exact hD

/-- All original numerical conditions are invariant under identification of the physical box.
The conservative operator, bilinear defect, observation, nodal variables and constants coincide. -/
theorem numericalDataOn_iff (e : G.domain = S) (hS : IsOpen S) (hb : Bornology.IsBounded S)
    (hd : 0 < d)
    (hD : (boundedDirichletOriginalForm hS hd hb).model.domain ≤
      sobolevSubspace d (2 * 1) (volume.restrict S) S)
    (b : G.HilbertState →ₗ[ℝ] G.HilbertState →ₗ[ℝ] ℝ)
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (Bstar : G.HilbertState →ₗ[ℝ] Y)
    (g : TimeGrid) (w : TimeWeight) (ρ : SpatialProfile (volume.restrict S))
    (obs : Set (SpatialCoordinates d)) (hobs : MeasurableSet obs)
    (state load : ℝ → Seminorm ℝ G.HilbertState) (control : ℝ → Seminorm ℝ Y)
    (τStar Ctime Csuper Cnum h : ℝ) (errors : ErrorScales) :
    Nonempty (Section5.NumericalData (boundedDirichletOriginalForm hS hd hb) hD
      (G.hilbertReconstructionOn e) G.hilbertOperator b (G.hilbertLoadOn e) Bstar
      g w ρ obs hobs state load control τStar Ctime Csuper Cnum h errors) ↔
    Nonempty (Section5.NumericalData (boundedDirichletOriginalForm
      (openCoordinateBox_isOpen _ _) hd (openCoordinateBox_isBounded _ _))
      (G.domainBoundOnGrid e hS hb hd hD) G.hilbertReconstruction G.hilbertOperator b
      G.hilbertLoadInterface Bstar g w (G.profileOnGrid e ρ) obs hobs state load control
      τStar Ctime Csuper Cnum h errors) := by
  subst S
  rfl

end TensorGrid

namespace ChartFamily

variable (F : ChartFamily d)

/-- The physical box with endpoints determined by the fixed charts. -/
abbrev physicalBox := openCoordinateBox (fun j => F.coord j 0) (fun j => F.coord j 1)

/-- Positivity of each chart derivative separates its endpoints. -/
theorem physicalBox_endpoints (j : Fin d) : F.coord j 0 < F.coord j 1 := by
  have h := step_lower (F.smooth j) (F.lower_bound j) (by decide : 0 < 1)
  have hstep : 0 < step (F.coord j) 1 0 := (div_pos F.lower_pos (by norm_num)).trans_le h
  simpa [step] using hstep

/-- The Dirichlet generator on the chart box has H² regularity for every mesh at once. -/
theorem physicalBox_domain_le_h2 (hd : 0 < d) :
    (boundedDirichletOriginalForm (openCoordinateBox_isOpen _ _) hd
      (openCoordinateBox_isBounded _ _)).model.domain ≤
        sobolevSubspace d (2 * 1) (volume.restrict F.physicalBox) F.physicalBox :=
  box_dirichlet_domain_le_h2 hd _ _ F.physicalBox_endpoints

end ChartFamily
end Papers.arxiv_2610_02983.StretchedCartesian
