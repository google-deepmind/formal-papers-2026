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

public import Papers.arxiv_2610_02983.Spatial.AffineBoundaryCorrection

/-! Genuine affine H¹ jets form a linear map, and their weak face traces
are exactly the already constructed affine face maps. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

/-- The linear map sending affine coefficients to their first-order weak Sobolev jet on a box. -/
@[expose]
def affineBoxJetLinearMap (a b : Fin d → ℝ) :
    AffineCoefficients d →ₗ[ℝ] WeakSobolevJet d 1 (volume.restrict (openCoordinateBox a b))
      (openCoordinateBox a b) where
  toFun := affineBoxJet a b
  map_add' p q := by
    apply WeakSobolevJet.value_injective (openCoordinateBox_isOpen a b)
      (ae_restrict_mem (openCoordinateBox_isOpen a b).measurableSet)
    rw [map_add,affineBoxJet_value,affineBoxJet_value,affineBoxJet_value,map_add]
  map_smul' r p := by
    simp only [RingHom.id_apply]
    apply WeakSobolevJet.value_injective (openCoordinateBox_isOpen a b)
      (ae_restrict_mem (openCoordinateBox_isOpen a b).measurableSet)
    rw [map_smul,affineBoxJet_value,affineBoxJet_value,map_smul]

theorem affineBoxJetLinearMap_apply (a b : Fin d → ℝ) (p : AffineCoefficients d) :
    affineBoxJetLinearMap a b p=affineBoxJet a b p := rfl

theorem subtract_affineJet_reconstruction (a b : Fin d → ℝ)
    (u : WeakSobolevJet d 1 (volume.restrict (openCoordinateBox a b)) (openCoordinateBox a b))
    (p q : AffineCoefficients d) :
    u - affineBoxJet a b q = (u - affineBoxJet a b p) + affineBoxJet a b (p - q) := by
  change u - affineBoxJetLinearMap a b q = (u - affineBoxJetLinearMap a b p) +
    affineBoxJetLinearMap a b (p - q)
  rw [map_sub]
  abel

theorem weakJetBoxFaceLinearMap_affine (i : Fin (d + 1)) (a b : Fin (d + 1) → ℝ)
    (hi : a i < b i) (upper : Bool) (p : AffineCoefficients (d + 1)) :
    weakJetBoxFaceLinearMap i a b hi upper (affineBoxJet a b p)=affineBoxFaceMap i a b hi upper p :=
        by
  change coordinateBoxFaceTrace i a b hi upper (WeakSobolevJet.value (affineBoxJet a b p))
    (derivativeComponent (Sym.cons i Sym.nil) (WeakSobolevJet.field 1 (affineBoxJet a b p)))= _
  rw [affineBoxJet_value,affineBoxJet_gradient]
  have hcomp : derivativeComponent (Sym.cons i Sym.nil) (affineBoxGradientMap a b p)=
      affineBoxDerivativeMap a b i p := firstGradientAssembly_component _ i
  rw [hcomp]
  rfl

theorem unitCubeFace_norm_le (i : Fin (d + 1)) (upper : Bool)
    (u : WeakSobolevJet (d + 1) 1 (volume.restrict (openCoordinateBox (fun _ => 0) (fun _ => 1)))
      (openCoordinateBox (fun _ => 0) (fun _ => 1))) :
    ‖weakJetBoxFaceLinearMap i (fun _ => 0) (fun _ => 1) zero_lt_one upper u‖ ≤
      2*(‖WeakSobolevJet.value u‖+‖WeakSobolevJet.field 1 u‖) := by
  have h := weakJetBoxFaceTrace_norm_sq i (fun _ => 0) (fun _ => 1) zero_lt_one upper u
  simp only [sub_zero,div_one,mul_one] at h
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  change ‖weakJetBoxFaceTrace i (fun _ => 0) (fun _ => 1) zero_lt_one upper u‖^2 ≤ _
  nlinarith [norm_nonneg (WeakSobolevJet.value u),norm_nonneg (WeakSobolevJet.field 1 u),
    mul_nonneg (norm_nonneg (WeakSobolevJet.value u)) (norm_nonneg (WeakSobolevJet.field 1 u))]

theorem h1_value_gradient_add_bound {S : Set (SpatialCoordinates d)}
    (u v : WeakSobolevJet d 1 (volume.restrict S) S) :
    ‖WeakSobolevJet.value (u+v)‖+‖WeakSobolevJet.field 1 (u+v)‖ ≤
      (‖WeakSobolevJet.value u‖+‖WeakSobolevJet.field 1 u‖)+
        (‖WeakSobolevJet.value v‖+‖WeakSobolevJet.field 1 v‖) := by
  rw [map_add,map_add]
  linarith [norm_add_le (WeakSobolevJet.value u) (WeakSobolevJet.value v),
    norm_add_le (WeakSobolevJet.field 1 u) (WeakSobolevJet.field 1 v)]

end Papers.arxiv_2610_02983
