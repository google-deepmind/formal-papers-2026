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

public import Papers.arxiv_2610_02983.Spatial.PhysicalBoxTraceBounds

/-! Uniform physical-box correction in the actual weighted H¹ error. The
reference finite-dimensional correction is scaled, while the original weak
state and its trace remain on the physical box. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

theorem h1_scaled_value_gradient_add_bound {S : Set (SpatialCoordinates d)}
    (h : ℝ) (hh : 0 ≤ h) (u v : WeakSobolevJet d 1 (volume.restrict S) S) :
    ‖WeakSobolevJet.value (u+v)‖+h*‖WeakSobolevJet.field 1 (u+v)‖ ≤
      (‖WeakSobolevJet.value u‖+h*‖WeakSobolevJet.field 1 u‖)+
        (‖WeakSobolevJet.value v‖+h*‖WeakSobolevJet.field 1 v‖) := by
  rw [map_add,map_add]
  have hg := mul_le_mul_of_nonneg_left (norm_add_le (WeakSobolevJet.field 1 u)
    (WeakSobolevJet.field 1 v)) hh
  linarith [norm_add_le (WeakSobolevJet.value u) (WeakSobolevJet.value v)]

private theorem reference_h1_maps_eq (v : AffineCoefficients (d + 1)) :
    ‖affineBoxValueMap (fun _ => 0) (fun _ => 1) v‖ +
      ‖affineBoxGradientMap (fun _ => 0) (fun _ => 1) v‖ =
      ‖WeakSobolevJet.value (affineBoxJet (fun _ => 0) (fun _ => 1) v)‖ +
        ‖WeakSobolevJet.field 1 (affineBoxJet (fun _ => 0) (fun _ => 1) v)‖ := by
  rw [affineBoxJet_value, affineBoxJet_gradient]

private theorem affine_difference_bound {n : ℕ} (a b : Fin n → ℝ)
    (h : ℝ) (hh : 0 ≤ h)
    (u : WeakSobolevJet n 1 (volume.restrict (openCoordinateBox a b)) (openCoordinateBox a b))
    (p q : AffineCoefficients n) :
    let N := fun v : WeakSobolevJet n 1 (volume.restrict (openCoordinateBox a b))
      (openCoordinateBox a b) => ‖WeakSobolevJet.value v‖ + h * ‖WeakSobolevJet.field 1 v‖
    N (u - affineBoxJet a b q) ≤ N (u - affineBoxJet a b p) + N (affineBoxJet a b (p - q)) := by
  dsimp only
  rw [subtract_affineJet_reconstruction a b u p q]
  exact h1_scaled_value_gradient_add_bound h hh (u - affineBoxJet a b p) (affineBoxJet a b (p - q))

private theorem trace_correction_scale {z κ s C b t : ℝ} (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (hz : z ≤ κ * s * (C * b)) (hb : s * b ≤ 2 * κ * t) :
    z ≤ (2 * κ ^ 2 * C) * t := by
  calc
    z ≤ κ * s * (C * b) := hz
    _ = (κ * C) * (s * b) := by ring
    _ ≤ (κ * C) * (2 * κ * t) := mul_le_mul_of_nonneg_left hb (mul_nonneg hκ hC)
    _ = _ := by ring

private theorem add_correction_bound {z a b c : ℝ}
    (h : z ≤ a + b) (hb : b ≤ c * a) : z ≤ (1 + c) * a := by linarith

theorem physicalBox_h1_boundary_correction (d : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) :
    ∃ A > 0, ∀ (a ℓ : Fin (d+1) → ℝ) (hℓ : ∀ i, 0 < ℓ i) (h : ℝ),
      0 < h → (∀ i, h/κ ≤ ℓ i) → (∀ i, ℓ i ≤ κ*h) →
      ∀ J : Finset (Fin (d+1) × Bool),
      ∀ w : WeakSobolevJet (d+1) 1 (volume.restrict (openCoordinateBox a (fun i => a i+ℓ i)))
        (openCoordinateBox a (fun i => a i+ℓ i)),
      (∀ f ∈ J, weakJetBoxFaceLinearMap f.1 a (fun i => a i+ℓ i)
        (lt_add_of_pos_right _ (hℓ f.1)) f.2 w=0) →
      ∀ p : AffineCoefficients (d+1), ∃ q : AffineCoefficients (d+1),
        (∀ f ∈ J, ∀ y ∈ coordinateClosedFace f.1 a (fun i => a i+ℓ i) f.2,
          affineCoefficientPolynomial q y=0) ∧
        ‖WeakSobolevJet.value (w-affineBoxJet a (fun i => a i+ℓ i) q)‖+
          h*‖WeakSobolevJet.field 1 (w-affineBoxJet a (fun i => a i+ℓ i) q)‖ ≤
          A*(‖WeakSobolevJet.value (w-affineBoxJet a (fun i => a i+ℓ i) p)‖+
            h*‖WeakSobolevJet.field 1 (w-affineBoxJet a (fun i => a i+ℓ i) p)‖) := by
  have hcorrection := affineBox_uniform_h1_correction
    (fun _ : Fin (d+1) => 0) (fun _ => 1) (fun _ => zero_lt_one)
  let C := hcorrection.choose
  have hC := hcorrection.choose_spec.1
  have hcorr := hcorrection.choose_spec.2
  refine ⟨1+2*κ^2*C,by positivity,?_⟩
  intro a ℓ hℓ h hh hlower hupper J w hw p
  let T := affineBoxPullback a ℓ hℓ
  have hReferenceCorrection := hcorr J (T p)
  let qr := hReferenceCorrection.choose
  have hReferenceCorrectionSpec := hReferenceCorrection.choose_spec
  have hqr := hReferenceCorrectionSpec.1
  have herror := hReferenceCorrectionSpec.2
  let q := T.symm qr
  have hTq : T q=qr := T.apply_symm_apply qr
  refine ⟨q,?_,?_⟩
  · intro f hf
    apply (affineBoxPullback_zero_face_iff f.1 a ℓ hℓ f.2 q).mp
    change ∀ x ∈ coordinateClosedFace f.1 (fun _ => 0) (fun _ => 1) f.2,
      affineCoefficientPolynomial (T q) x=0
    rw [hTq]
    exact hqr f hf
  · have hscale := affineBox_h1_scaling_bound a ℓ hℓ h κ hh hκ hlower (p-q)
    change _ ≤ κ*Real.sqrt (∏ i, ℓ i)*
      (‖affineBoxValueMap (fun _ => 0) (fun _ => 1) (T (p-q))‖+
        ‖affineBoxGradientMap (fun _ => 0) (fun _ => 1) (T (p-q))‖) at hscale
    have hdiff : T (p-q)=T p-qr := by
      rw [map_sub,hTq]
    rw [hdiff] at hscale
    have href := (reference_h1_maps_eq (T p - qr)).le.trans herror
    have hscaled := hscale.trans (mul_le_mul_of_nonneg_left href (by positivity))
    have htrace := physicalBox_selected_reference_trace_bound a ℓ hℓ h κ hh hκ hupper J w hw p
    have hcorrphys :
        ‖WeakSobolevJet.value (affineBoxJet a (fun i => a i+ℓ i) (p-q))‖+
          h*‖WeakSobolevJet.field 1 (affineBoxJet a (fun i => a i+ℓ i) (p-q))‖ ≤
          (2*κ^2*C)*(‖WeakSobolevJet.value (w-affineBoxJet a (fun i => a i+ℓ i) p)‖+
            h*‖WeakSobolevJet.field 1 (w-affineBoxJet a (fun i => a i+ℓ i) p)‖) := by
      rw [affineBoxJet_value,affineBoxJet_gradient]
      exact trace_correction_scale (zero_le_one.trans hκ) hC.le hscaled htrace
    exact add_correction_bound
      (affine_difference_bound a (fun i => a i + ℓ i) h hh.le w p q) hcorrphys

end Papers.arxiv_2610_02983
