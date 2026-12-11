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

public import Papers.arxiv_2610_02983.Spatial.PhysicalBoxH2Affine
public import Papers.arxiv_2610_02983.Spatial.AffineCornerKernel

/-! Boundary-preserving affine approximation on physical boxes for every
original weak H² state. The constant is uniform in location, h, all side lengths
within the comparability bound, every face subset, and every state. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983

theorem physicalBox_h2_boundary_affine (d : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) :
    ∃ C > 0, ∀ (a ℓ : Fin (d+1) → ℝ) (hℓ : ∀ i, 0 < ℓ i) (h : ℝ),
      0 < h → (∀ i, h/κ ≤ ℓ i) → (∀ i, ℓ i ≤ κ*h) →
      ∀ J : Finset (Fin (d+1) × Bool),
      ∀ u : WeakSobolevJet (d+1) 2 (volume.restrict (openCoordinateBox a (fun i => a i+ℓ i)))
        (openCoordinateBox a (fun i => a i+ℓ i)),
      (∀ f ∈ J, weakJetBoxFaceLinearMap f.1 a (fun i => a i+ℓ i)
        (lt_add_of_pos_right _ (hℓ f.1)) f.2 (WeakSobolevJet.truncate (by decide : 1 ≤ 2) u)=0) →
      ∃ q : AffineCoefficients (d+1),
        (∀ f ∈ J, ∀ y ∈ coordinateClosedFace f.1 a (fun i => a i+ℓ i) f.2,
          affineCoefficientPolynomial q y=0) ∧
        ‖WeakSobolevJet.value (WeakSobolevJet.truncate (by decide : 1 ≤ 2) u-
          affineBoxJet a (fun i => a i+ℓ i) q)‖+
          h*‖WeakSobolevJet.field 1 (WeakSobolevJet.truncate (by decide : 1 ≤ 2) u-
            affineBoxJet a (fun i => a i+ℓ i) q)‖ ≤ C*h^2*‖WeakSobolevJet.field 2 u‖ := by
  have correction := physicalBox_h1_boundary_correction d κ hκ
  have approximation := physicalBox_h2_affine_approximation d κ hκ
  refine ⟨correction.choose * approximation.choose,
    mul_pos correction.choose_spec.1 approximation.choose_spec.1,?_⟩
  intro a ℓ hℓ h hh hlower hupper J u hu
  have initial := approximation.choose_spec.2 a ℓ hℓ h hh hupper u
  have corrected := correction.choose_spec.2 a ℓ hℓ h hh hlower hupper J
    (WeakSobolevJet.truncate (by decide : 1 ≤ 2) u) hu initial.choose
  refine ⟨corrected.choose,corrected.choose_spec.1,corrected.choose_spec.2.trans ?_⟩
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left initial.choose_spec correction.choose_spec.1.le

private theorem affineBoxResidual_value_ae {d : ℕ} (a b : Fin d → ℝ)
    (u : WeakSobolevJet d 2 (volume.restrict (openCoordinateBox a b)) (openCoordinateBox a b))
    (q : AffineCoefficients d) :
    WeakSobolevJet.value (WeakSobolevJet.truncate (by decide : 1 ≤ 2) u-affineBoxJet a b q)
      =ᵐ[volume.restrict (openCoordinateBox a b)]
        (fun x => WeakSobolevJet.value u x-affineCoefficientPolynomial q x) := by
  rw [map_sub,WeakSobolevJet.truncate_value,affineBoxJet_value]
  filter_upwards [Lp.coeFn_sub (WeakSobolevJet.value u) (affineBoxValueMap a b q),
    affineBoxValueMap_ae a b q] with x hx hqae
  rw [hx,Pi.sub_apply,hqae]

theorem physicalBox_h2_boundary_affine_actual (d : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) :
    ∃ C > 0, ∀ (a ℓ : Fin (d+1) → ℝ) (hℓ : ∀ i, 0 < ℓ i) (h : ℝ),
      0 < h → (∀ i, h/κ ≤ ℓ i) → (∀ i, ℓ i ≤ κ*h) →
      ∀ J : Finset (Fin (d+1) × Bool),
      ∀ u : WeakSobolevJet (d+1) 2 (volume.restrict (openCoordinateBox a (fun i => a i+ℓ i)))
        (openCoordinateBox a (fun i => a i+ℓ i)),
      (∀ f ∈ J, weakJetBoxFaceLinearMap f.1 a (fun i => a i+ℓ i)
        (lt_add_of_pos_right _ (hℓ f.1)) f.2 (WeakSobolevJet.truncate (by decide : 1 ≤ 2) u)=0) →
      ∃ (p : SpatialCoordinates (d+1) →ᵃ[ℝ] ℝ)
        (r : WeakSobolevJet (d+1) 1 (volume.restrict (openCoordinateBox a (fun i => a i+ℓ i)))
          (openCoordinateBox a (fun i => a i+ℓ i))),
        (∀ f ∈ J, ∀ y ∈ coordinateClosedFace f.1 a (fun i => a i+ℓ i) f.2, p y=0) ∧
        (WeakSobolevJet.value r =ᵐ[volume.restrict (openCoordinateBox a (fun i => a i+ℓ i))]
          (fun x => WeakSobolevJet.value u x-p x)) ∧
        ‖WeakSobolevJet.value r‖+h*‖WeakSobolevJet.field 1 r‖ ≤
          C*h^2*‖WeakSobolevJet.field 2 u‖ := by
  have estimate := physicalBox_h2_boundary_affine d κ hκ
  refine ⟨estimate.choose,estimate.choose_spec.1,?_⟩
  intro a ℓ hℓ h hh hlower hupper J u hu
  have corrected := estimate.choose_spec.2 a ℓ hℓ h hh hlower hupper J u hu
  let q := corrected.choose
  exact ⟨affineCoefficientPolynomial q,
    WeakSobolevJet.truncate (by decide : 1 ≤ 2) u-affineBoxJet a (fun i => a i+ℓ i) q,
    corrected.choose_spec.1,affineBoxResidual_value_ae _ _ u q,corrected.choose_spec.2⟩

private theorem affineBoxJet_eq_zero {d : ℕ} (a b : Fin d → ℝ) {q : AffineCoefficients d}
    (hq : q = 0) : affineBoxJet a b q = 0 := by
  rw [hq,← affineBoxJetLinearMap_apply]
  exact map_zero _

private theorem affineBoxCorner_estimate {d : ℕ} (a ℓ : Fin (d + 1) → ℝ) (hℓ : ∀ k, 0 < ℓ k)
    (i j : Fin (d + 1)) (hij : i ≠ j) (ui uj : Bool) (q : AffineCoefficients (d + 1))
    (u : WeakSobolevJet (d + 1) 2 (volume.restrict (openCoordinateBox a (fun k => a k + ℓ k)))
      (openCoordinateBox a (fun k => a k + ℓ k))) (h R : ℝ)
    (hq : ∀ f ∈ ({(i,ui),(j,uj)} : Finset (Fin (d + 1) × Bool)),
      ∀ y ∈ coordinateClosedFace f.1 a (fun k => a k + ℓ k) f.2,
        affineCoefficientPolynomial q y = 0)
    (he : ‖WeakSobolevJet.value (WeakSobolevJet.truncate (by decide : 1 ≤ 2) u -
      affineBoxJet a (fun k => a k + ℓ k) q)‖ +
      h * ‖WeakSobolevJet.field 1 (WeakSobolevJet.truncate (by decide : 1 ≤ 2) u -
        affineBoxJet a (fun k => a k + ℓ k) q)‖ ≤ R) :
    ‖WeakSobolevJet.value u‖ + h*‖WeakSobolevJet.field 1 u‖ ≤ R := by
  have hq0 := physicalBox_two_faces_affine_zero i j hij a ℓ hℓ ui uj q
    (hq (i,ui) (Finset.mem_insert_self _ _))
    (hq (j,uj) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  rw [affineBoxJet_eq_zero a (fun k => a k+ℓ k) hq0,sub_zero] at he
  exact he

private theorem forall_mem_pair_of {α : Type*} [DecidableEq α] (P : α → Prop) {a b : α}
    (ha : P a) (hb : P b) : ∀ x ∈ ({a,b} : Finset α), P x := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact ha
  · exact (Finset.mem_singleton.mp hx).symm ▸ hb

theorem physicalBox_h2_corner_bound (d : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) :
    ∃ C > 0, ∀ (a ℓ : Fin (d+1) → ℝ) (hℓ : ∀ i, 0 < ℓ i) (h : ℝ),
      0 < h → (∀ i, h/κ ≤ ℓ i) → (∀ i, ℓ i ≤ κ*h) →
      ∀ (i j : Fin (d+1)), i ≠ j → ∀ (ui uj : Bool),
      ∀ u : WeakSobolevJet (d+1) 2 (volume.restrict (openCoordinateBox a (fun k => a k+ℓ k)))
        (openCoordinateBox a (fun k => a k+ℓ k)),
      weakJetBoxFaceLinearMap i a (fun k => a k+ℓ k) (lt_add_of_pos_right _ (hℓ i)) ui
        (WeakSobolevJet.truncate (by decide : 1 ≤ 2) u)=0 →
      weakJetBoxFaceLinearMap j a (fun k => a k+ℓ k) (lt_add_of_pos_right _ (hℓ j)) uj
        (WeakSobolevJet.truncate (by decide : 1 ≤ 2) u)=0 →
      ‖WeakSobolevJet.value u‖+h*‖WeakSobolevJet.field 1 u‖ ≤ C*h^2*‖WeakSobolevJet.field 2 u‖ := by
  classical
  have estimate := physicalBox_h2_boundary_affine d κ hκ
  refine ⟨estimate.choose,estimate.choose_spec.1,?_⟩
  intro a ℓ hℓ h hh hlower hupper i j hij ui uj u hi hj
  have hz : ∀ f ∈ ({(i,ui),(j,uj)} : Finset (Fin (d+1) × Bool)),
      weakJetBoxFaceLinearMap f.1 a (fun k => a k+ℓ k) (lt_add_of_pos_right _ (hℓ f.1)) f.2
        (WeakSobolevJet.truncate (by decide : 1 ≤ 2) u)=0 := by
    exact forall_mem_pair_of _ hi hj
  have corrected := estimate.choose_spec.2 a ℓ hℓ h hh hlower hupper {(i,ui),(j,uj)} u hz
  exact affineBoxCorner_estimate a ℓ hℓ i j hij ui uj corrected.choose u h _
    corrected.choose_spec.1 corrected.choose_spec.2

end Papers.arxiv_2610_02983
