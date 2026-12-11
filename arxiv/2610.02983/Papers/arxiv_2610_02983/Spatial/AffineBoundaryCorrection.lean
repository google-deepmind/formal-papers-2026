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

public import Papers.arxiv_2610_02983.Spatial.AffineBoundaryKernel
public import Papers.arxiv_2610_02983.Spatial.CoordinateFirstJet

/-! Finite-face affine correction in actual bulk L² and full-gradient norms.
For the unit cube one constant depends only on dimension, uniformly over all
subsets of its closed faces. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

theorem affineCoefficientPolynomial_surjective :
    Function.Surjective (affineCoefficientPolynomial : AffineCoefficients d →
      (SpatialCoordinates d →ᵃ[ℝ] ℝ)) := by
  intro p
  refine ⟨(p 0,affineScalarDerivative p),?_⟩
  ext x
  rw [affineCoefficientPolynomial_apply]
  have h : p x-p 0=affineScalarDerivative p (x-0) := (p.linear_apply_vsub x 0).symm
  rw [sub_zero] at h
  change p 0+affineScalarDerivative p x=p x
  linarith

/-- Maps affine coefficients to the constant gradient field on the coordinate box. -/
@[expose]
def affineBoxGradientMap (a b : Fin d → ℝ) :
    AffineCoefficients d →ₗ[ℝ] Lp (DerivativeFiber d 1) 2 (volume.restrict (openCoordinateBox a b))
      :=
  firstGradientAssembly.toLinearMap.comp (LinearMap.pi (affineBoxDerivativeMap a b))

/-- The first-order Sobolev jet of an affine function restricted to the coordinate box. -/
@[expose]
def affineBoxJet (a b : Fin d → ℝ) (p : AffineCoefficients d) :
    WeakSobolevJet d 1 (volume.restrict (openCoordinateBox a b)) (openCoordinateBox a b) :=
  coordinateFirstJet (affineBoxValueMap a b p) (fun i => affineBoxDerivativeMap a b i p)
    (fun i => affineBoxDerivativeMap_weak a b i p)

theorem affineBoxJet_value (a b : Fin d → ℝ) (p : AffineCoefficients d) :
    WeakSobolevJet.value (affineBoxJet a b p)=affineBoxValueMap a b p :=
      coordinateFirstJet_value _ _ _

theorem affineBoxJet_gradient (a b : Fin d → ℝ) (p : AffineCoefficients d) :
    WeakSobolevJet.field 1 (affineBoxJet a b p)=affineBoxGradientMap a b p := rfl

theorem affineBox_bulk_norm_bound (a b : Fin d → ℝ) :
    ∃ C > 0, ∀ p : AffineCoefficients d,
      ‖affineBoxValueMap a b p‖+‖affineBoxGradientMap a b p‖ ≤ C*‖p‖ := by
  let V := (affineBoxValueMap a b).toContinuousLinearMap
  let G := (affineBoxGradientMap a b).toContinuousLinearMap
  refine ⟨1+‖V‖+‖G‖,by positivity,?_⟩
  intro p
  have hv := V.le_opNorm p
  have hg := G.le_opNorm p
  change ‖affineBoxValueMap a b p‖ ≤ ‖V‖*‖p‖ at hv
  change ‖affineBoxGradientMap a b p‖ ≤ ‖G‖*‖p‖ at hg
  nlinarith [norm_nonneg p]

theorem affineBox_uniform_h1_correction (a b : Fin (d + 1) → ℝ) (hpos : ∀ j, a j < b j) :
    ∃ C > 0, ∀ J : Finset (Fin (d+1) × Bool), ∀ p : AffineCoefficients (d+1),
      ∃ q : AffineCoefficients (d+1),
        (∀ f ∈ J, ∀ y ∈ coordinateClosedFace f.1 a b f.2, affineCoefficientPolynomial q y=0) ∧
        ‖WeakSobolevJet.value (affineBoxJet a b (p-q))‖+
          ‖WeakSobolevJet.field 1 (affineBoxJet a b (p-q))‖ ≤
            C*‖affineBoxSelectedFaceMap a b hpos J p‖ := by
  obtain ⟨K,hK,hcorr⟩ := affineBox_uniform_kernel_correction a b hpos
  obtain ⟨B,hB,hbound⟩ := affineBox_bulk_norm_bound a b
  refine ⟨B*K,mul_pos hB hK,?_⟩
  intro J p
  obtain ⟨q,hq,he⟩ := hcorr J p
  refine ⟨q,hq,?_⟩
  rw [affineBoxJet_value,affineBoxJet_gradient]
  calc
    _ ≤ B*‖p-q‖ := hbound (p-q)
    _ ≤ B*(K*‖affineBoxSelectedFaceMap a b hpos J p‖) := mul_le_mul_of_nonneg_left he hB.le
    _ = _ := by ring

theorem affineBox_uniform_h1_correction_rss (a b : Fin (d + 1) → ℝ) (hpos : ∀ j, a j < b j) :
    ∃ C > 0, ∀ J : Finset (Fin (d+1) × Bool), ∀ p : AffineCoefficients (d+1),
      ∃ q : AffineCoefficients (d+1),
        (∀ f ∈ J, ∀ y ∈ coordinateClosedFace f.1 a b f.2, affineCoefficientPolynomial q y=0) ∧
        ‖WeakSobolevJet.value (affineBoxJet a b (p-q))‖+
          ‖WeakSobolevJet.field 1 (affineBoxJet a b (p-q))‖ ≤
            C*Real.sqrt (∑ f ∈ J, ‖affineBoxFaceMap f.1 a b (hpos f.1) f.2 p‖^2) := by
  obtain ⟨C,hC,hcorr⟩ := affineBox_uniform_h1_correction a b hpos
  refine ⟨C,hC,?_⟩
  intro J p
  obtain ⟨q,hq,he⟩ := hcorr J p
  exact ⟨q,hq,he.trans (mul_le_mul_of_nonneg_left (affineBoxSelectedFaceMap_norm_le_rss a b hpos J
      p) hC.le)⟩

theorem unitCube_uniform_affine_correction (d : ℕ) :
    ∃ C > 0, ∀ J : Finset (Fin (d+1) × Bool), ∀ p : AffineCoefficients (d+1),
      ∃ q : AffineCoefficients (d+1),
        (∀ f ∈ J, ∀ y ∈ coordinateClosedFace f.1 (fun _ => 0) (fun _ => 1) f.2,
          affineCoefficientPolynomial q y=0) ∧
        ‖WeakSobolevJet.value (affineBoxJet (fun _ => 0) (fun _ => 1) (p-q))‖+
          ‖WeakSobolevJet.field 1 (affineBoxJet (fun _ => 0) (fun _ => 1) (p-q))‖ ≤
            C*Real.sqrt (∑ f ∈ J,
              ‖affineBoxFaceMap f.1 (fun _ => 0) (fun _ => 1) zero_lt_one f.2 p‖^2) :=
  affineBox_uniform_h1_correction_rss (fun _ => 0) (fun _ => 1) (fun _ => zero_lt_one)

end Papers.arxiv_2610_02983
