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

public import Papers.arxiv_2610_02983.Spatial.AffineWeakTransport
public import Papers.arxiv_2610_02983.Spatial.SobolevJet
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Reflection across an actual coordinate hyperplane as a volume-preserving
smooth affine isometry, with exact coordinate and derivative formulas. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

/-- The linear isometry that negates coordinate r and fixes every other coordinate. -/
@[expose]
def coordinateSignFlip (r : Fin d) : SpatialCoordinates d ≃ₗᵢ[ℝ] SpatialCoordinates d :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun j => if j=r then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

theorem coordinateSignFlip_apply (r : Fin d) (x : SpatialCoordinates d) (j : Fin d) :
    coordinateSignFlip r x j=if j=r then -(x j) else x j := by
  classical
  by_cases hj : j=r <;> simp [coordinateSignFlip,hj]

/-- The affine reflection across the coordinate hyperplane where the rth coordinate equals c. -/
@[expose]
def coordinateReflection (r : Fin d) (c : ℝ) : SpatialCoordinates d ≃ₜ SpatialCoordinates d :=
  affineSpatialChart (coordinateSignFlip r).toContinuousLinearEquiv
    ((2*c) • EuclideanSpace.basisFun (Fin d) ℝ r)

theorem coordinateReflection_apply (r : Fin d) (c : ℝ) (x : SpatialCoordinates d) (j : Fin d) :
    coordinateReflection r c x j=if j=r then 2*c-x j else x j := by
  classical
  change coordinateSignFlip r x j+((2*c) • EuclideanSpace.basisFun (Fin d) ℝ r) j=_
  rw [coordinateSignFlip_apply]
  by_cases hj : j=r
  · subst j; simp [EuclideanSpace.basisFun_apply,EuclideanSpace.single,sub_eq_add_neg,add_comm]
  · simp [EuclideanSpace.basisFun_apply,EuclideanSpace.single,hj]

theorem coordinateReflection_involutive (r : Fin d) (c : ℝ) :
    Function.Involutive (coordinateReflection r c) := by
  intro x
  ext j
  simp only [coordinateReflection_apply]
  by_cases hj : j=r <;> simp [hj]

theorem coordinateReflection_symm (r : Fin d) (c : ℝ) :
    (coordinateReflection r c).symm=coordinateReflection r c := by
  apply Homeomorph.ext
  intro x
  apply (coordinateReflection r c).injective
  rw [Homeomorph.apply_symm_apply,coordinateReflection_involutive]

theorem coordinateReflection_measurePreserving (r : Fin d) (c : ℝ) :
    MeasurePreserving (coordinateReflection r c) volume volume :=
  (measurePreserving_add_right volume ((2*c) • EuclideanSpace.basisFun (Fin d) ℝ r)).comp
    (coordinateSignFlip r).measurePreserving

/-- The sign acquired by coordinate i under reflection in the rth coordinate direction. -/
@[expose]
def coordinateReflectionSign (r i : Fin d) : ℝ := if i=r then -1 else 1

theorem coordinateReflectionSign_sq (r i : Fin d) : (coordinateReflectionSign r i)^2=1 := by
  unfold coordinateReflectionSign
  split <;> norm_num

theorem coordinateSignFlip_basis (r i : Fin d) :
    coordinateSignFlip r (EuclideanSpace.basisFun (Fin d) ℝ i)=
      coordinateReflectionSign r i • EuclideanSpace.basisFun (Fin d) ℝ i := by
  classical
  ext j
  rw [coordinateSignFlip_apply]
  by_cases hji : j=i
  · subst j
    by_cases hi : i=r <;> simp [EuclideanSpace.basisFun_apply,EuclideanSpace.single,
        coordinateReflectionSign,hi]
  · simp [EuclideanSpace.basisFun_apply,EuclideanSpace.single,hji]

end Papers.arxiv_2610_02983
