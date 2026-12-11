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

public import Papers.arxiv_2610_02983.Spatial.StretchedLoadLift
public import Papers.arxiv_2610_02983.Spatial.SimplicialNodalOperator
public import Papers.arxiv_2610_02983.Transfer.Load
public import Mathlib.Analysis.InnerProductSpace.Positive

/-! Physical nodal values on a stretched grid are represented in Euclidean coordinates by
multiplication by the square root of the dual-cell mass at each interior node. -/
public noncomputable section

open Finset MeasureTheory Set
namespace Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid

variable {d : ℕ} (G : TensorGrid d)

/-- Euclidean coordinates in which the physical mass inner product is the standard inner product. -/
abbrev HilbertState := EuclideanSpace ℝ (CartesianInteriorIndex G.count)

/-- Encode a nodal array by multiplying each coordinate by the square root of its dual-cell mass. -/
@[expose] def massCoordinates : (CartesianInteriorIndex G.count → ℝ) ≃ₗ[ℝ] G.HilbertState where
  toFun f := WithLp.toLp 2 fun i => √(G.mass (cartesianInteriorLatticeIndex G.count i)) * f i
  invFun z := fun i => (√(G.mass (cartesianInteriorLatticeIndex G.count i)))⁻¹ * z i
  left_inv f := by
    funext i
    change _⁻¹ * (_ * f i) = f i
    simp [(Real.sqrt_pos.2 (G.mass_pos i)).ne']
  right_inv z := by
    ext i
    change _ * (_⁻¹ * z i) = z i
    simp [(Real.sqrt_pos.2 (G.mass_pos i)).ne']
  map_add' f g := by
    ext i
    exact mul_add _ _ _
  map_smul' c f := by
    ext i
    change _ * (c * f i) = c * (_ * f i)
    ring

/-- The Euclidean pairing of encoded arrays is the sum weighted by the physical nodal masses. -/
theorem massCoordinates_inner (f g : CartesianInteriorIndex G.count → ℝ) :
    inner ℝ (G.massCoordinates f) (G.massCoordinates g) =
      ∑ i, G.mass (cartesianInteriorLatticeIndex G.count i) * f i * g i := by
  rw [PiLp.inner_apply]
  apply sum_congr rfl
  intro i _
  change (√(G.mass (cartesianInteriorLatticeIndex G.count i)) * g i) *
      (√(G.mass (cartesianInteriorLatticeIndex G.count i)) * f i) = _
  have h := Real.sq_sqrt (G.mass_pos i).le
  nlinarith only [congrArg (fun t : ℝ => t * f i * g i) h]

/-- Extend physical nodal values to their vertices, with value zero off the interior nodes. -/
@[expose] def pointValuesMap : (CartesianInteriorIndex G.count → ℝ) →ₗ[ℝ] (SpatialCoordinates d → ℝ)
    where
  toFun := G.pointValues
  map_add' f g := by
    funext x
    simp only [pointValues, Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split <;> simp_all
  map_smul' c f := by
    funext x
    simp only [pointValues, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    apply sum_congr rfl
    intro i _
    split <;> simp_all

/-- The linear continuous P1 reconstruction of physical nodal values in the domain's L² space. -/
@[expose] def nodalReconstructionMap :
    (CartesianInteriorIndex G.count → ℝ) →ₗ[ℝ] Lp ℝ 2 (volume.restrict G.domain) :=
  (G.partition.nodalLpLinearMap (openCoordinateBox_isOpen _ _).measurableSet
    G.partition_faceMatching).comp G.pointValuesMap

theorem nodalReconstructionMap_apply (f : CartesianInteriorIndex G.count → ℝ) :
    G.nodalReconstructionMap f = G.reconstruction f := rfl

private theorem oneHot_expansion (f : CartesianInteriorIndex G.count → ℝ) :
    (∑ i : CartesianInteriorIndex G.count, f i • (fun j => if i = j then (1 : ℝ) else 0)) = f := by
  classical
  funext j
  simp [Finset.sum_apply, mul_ite]

private theorem reconstruction_expansion (f : CartesianInteriorIndex G.count → ℝ) :
    ∑ i : CartesianInteriorIndex G.count, f i • G.reconstruction (fun j => if i = j then 1 else 0)
      = G.reconstruction f := by
  have h := congrArg G.nodalReconstructionMap (G.oneHot_expansion f)
  simpa only [map_sum, map_smul, nodalReconstructionMap_apply] using h

/-- The linear map of mass-normalized moments against the reconstructed nodal hats. -/
@[expose] def nodalMomentMap :
    Lp ℝ 2 (volume.restrict G.domain) →ₗ[ℝ] (CartesianInteriorIndex G.count → ℝ) where
  toFun := G.moment
  map_add' u v := by
    funext i
    simp only [moment, inner_add_left, mul_add, Pi.add_apply]
  map_smul' c u := by
    funext i
    simp only [moment, real_inner_smul_left, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private theorem moment_reconstruction_pairing (u : Lp ℝ 2 (volume.restrict G.domain))
    (f : CartesianInteriorIndex G.count → ℝ) :
    inner ℝ (G.massCoordinates (G.moment u)) (G.massCoordinates f) =
      inner ℝ u (G.reconstruction f) := by
  rw [G.massCoordinates_inner, ← G.reconstruction_expansion f, inner_sum]
  apply sum_congr rfl
  intro i _
  rw [moment, real_inner_smul_right]
  simp only [← mul_assoc, mul_inv_cancel₀ (G.mass_pos i).ne', one_mul]
  exact mul_comm _ _

/-- The physical P1 reconstruction and its mass-normalized moment map on the stretched grid. -/
@[expose] def hilbertReconstruction :
    Reconstruction (dirichletSubspace G.domain) G.HilbertState where
  R := (G.nodalReconstructionMap.comp G.massCoordinates.symm.toLinearMap).codRestrict _
    (fun z => G.reconstruction_mem_dirichlet (G.massCoordinates.symm z))
  J := G.massCoordinates.toLinearMap.comp G.nodalMomentMap
  mass_adjoint v z := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    change inner ℝ (G.massCoordinates (G.moment v)) z =
      inner ℝ v (G.reconstruction (G.massCoordinates.symm z))
    simpa only [LinearEquiv.apply_symm_apply] using
      G.moment_reconstruction_pairing v (G.massCoordinates.symm z)

theorem hilbertReconstruction_RH (f : CartesianInteriorIndex G.count → ℝ) :
    G.hilbertReconstruction.RH (G.massCoordinates f) = G.reconstruction f := by
  change G.reconstruction (G.massCoordinates.symm (G.massCoordinates f)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem hilbertReconstruction_J (v : Lp ℝ 2 (volume.restrict G.domain)) :
    G.hilbertReconstruction.J v = G.massCoordinates (G.moment v) := rfl

theorem hilbertReconstruction_injective : Function.Injective G.hilbertReconstruction.R := by
  intro x y h
  apply G.massCoordinates.symm.injective
  exact G.reconstruction_injective (congrArg Subtype.val h)

/-- The physical, localized right inverse of the load moments, with the identity nodal load. -/
@[expose] def hilbertLoadInterface : LoadInterface G.hilbertReconstruction G.HilbertState where
  Γ := id
  lift z := G.loadLift (G.massCoordinates.symm z)
  compatible z := by
    rw [G.hilbertReconstruction_J, G.moment_loadLift, LinearEquiv.apply_symm_apply]
    rfl

private theorem conservative_row (f : CartesianInteriorIndex G.count → ℝ)
    (i : CartesianInteriorIndex G.count) :
    G.mass (cartesianInteriorLatticeIndex G.count i) * G.conservativeOperator f i =
      ∑ j, G.mass (cartesianInteriorLatticeIndex G.count j) *
        G.conservativeOperator (fun k => if k = i then 1 else 0) j * f j := by
  classical
  simpa [mul_ite] using
    G.conservative_symmetric f (fun k => if k = i then 1 else 0)

/-- The physical flux-difference stencil, as a linear map on its actual nodal values. -/
@[expose] def conservativeMap : (CartesianInteriorIndex G.count → ℝ) →ₗ[ℝ]
    (CartesianInteriorIndex G.count → ℝ) where
  toFun := G.conservativeOperator
  map_add' f g := by
    funext i
    apply (mul_right_inj' (G.mass_pos i).ne').mp
    change _ * G.conservativeOperator (f + g) i =
      _ * (G.conservativeOperator f i + G.conservativeOperator g i)
    rw [mul_add, G.conservative_row, G.conservative_row, G.conservative_row, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    exact mul_add _ _ _
  map_smul' c f := by
    funext i
    apply (mul_right_inj' (G.mass_pos i).ne').mp
    change _ * G.conservativeOperator (c • f) i = _ * (c * G.conservativeOperator f i)
    rw [mul_left_comm _ c, G.conservative_row, G.conservative_row, mul_sum]
    apply sum_congr rfl
    intro j _
    change _ * (c * f j) = c * (_ * f j)
    ring

/-- The conservative negative Laplacian on Euclidean coordinates for the physical masses. -/
@[expose] def hilbertOperator : G.HilbertState →ₗ[ℝ] G.HilbertState :=
  G.massCoordinates.toLinearMap.comp (G.conservativeMap.comp G.massCoordinates.symm.toLinearMap)

theorem hilbertOperator_encode (f : CartesianInteriorIndex G.count → ℝ) :
    G.hilbertOperator (G.massCoordinates f) = G.massCoordinates (G.conservativeOperator f) := by
  change G.massCoordinates
    (G.conservativeOperator (G.massCoordinates.symm (G.massCoordinates f))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem hilbertOperator_symmetric : G.hilbertOperator.IsSymmetric := by
  intro x y
  obtain ⟨f, rfl⟩ := G.massCoordinates.surjective x
  obtain ⟨g, rfl⟩ := G.massCoordinates.surjective y
  rw [G.hilbertOperator_encode, G.hilbertOperator_encode, G.massCoordinates_inner,
    G.massCoordinates_inner, G.conservative_symmetric]
  apply sum_congr rfl
  intro i _
  ring

theorem hilbertOperator_positive : G.hilbertOperator.IsPositive := by
  refine ⟨G.hilbertOperator_symmetric, ?_⟩
  intro x
  obtain ⟨f, rfl⟩ := G.massCoordinates.surjective x
  change 0 ≤ inner ℝ (G.hilbertOperator (G.massCoordinates f)) (G.massCoordinates f)
  rw [G.hilbertOperator_encode, G.massCoordinates_inner]
  exact G.conservative_nonneg f

theorem hilbertOperator_selfAdjoint : IsSelfAdjoint G.hilbertOperator.toContinuousLinearMap :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr G.hilbertOperator_symmetric

end Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid
