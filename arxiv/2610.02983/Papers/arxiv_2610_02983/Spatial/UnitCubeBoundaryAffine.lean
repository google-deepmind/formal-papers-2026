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

public import Papers.arxiv_2610_02983.Spatial.UnitCubeH2Affine

/-! Boundary-preserving affine approximation for all weak H² functions on
the reference cube. All selected face traces are the actual bounded weak
traces; no smoothness or prior affine approximation is an input. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

private theorem face_norm_of_zero {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →ₗ[ℝ] Y) {w a : X} {y : Y}
    (hw : T w = 0) (ha : T a = y) : ‖y‖ = ‖T (w - a)‖ := by
  rw [map_sub, hw, ha, zero_sub, norm_neg]

theorem unitCube_selected_affine_trace_bound (J : Finset (Fin (d + 1) × Bool))
    (w : WeakSobolevJet (d + 1) 1
      (volume.restrict (openCoordinateBox (fun _ => 0) (fun _ => 1)))
      (openCoordinateBox (fun _ => 0) (fun _ => 1)))
    (hw : ∀ f ∈ J, weakJetBoxFaceLinearMap f.1 (fun _ => 0) (fun _ => 1) zero_lt_one f.2 w = 0)
    (p : AffineCoefficients (d + 1)) :
    ‖affineBoxSelectedFaceMap (fun _ => 0) (fun _ => 1) (fun _ => zero_lt_one) J p‖ ≤
      2*(‖WeakSobolevJet.value (w-affineBoxJet (fun _ => 0) (fun _ => 1) p)‖+
        ‖WeakSobolevJet.field 1 (w-affineBoxJet (fun _ => 0) (fun _ => 1) p)‖) := by
  apply affineBoxSelectedFaceMap_norm_le_of_mem _ _ _ J _ (by positivity)
  intro f hf
  have h := unitCubeFace_norm_le f.1 f.2 (w - affineBoxJet (fun _ => 0) (fun _ => 1) p)
  have he := face_norm_of_zero _ (hw f hf)
    (weakJetBoxFaceLinearMap_affine f.1 (fun _ => 0) (fun _ => 1) zero_lt_one f.2 p)
  exact he.le.trans h


private theorem h1_correction_bound {a b z c : ℝ} (h : z ≤ a + b) (hb : b ≤ c * (2 * a)) :
    z ≤ (1 + 2*c)*a := by linarith only [h, hb]

theorem unitCube_h1_boundary_correction (d : ℕ) :
    ∃ A > 0, ∀ J : Finset (Fin (d+1) × Bool),
      ∀ w : WeakSobolevJet (d+1) 1
        (volume.restrict (openCoordinateBox (fun _ => 0) (fun _ => 1)))
        (openCoordinateBox (fun _ => 0) (fun _ => 1)),
      (∀ f ∈ J, weakJetBoxFaceLinearMap f.1 (fun _ => 0) (fun _ => 1) zero_lt_one f.2 w=0) →
      ∀ p : AffineCoefficients (d+1), ∃ q : AffineCoefficients (d+1),
        (∀ f ∈ J, ∀ y ∈ coordinateClosedFace f.1 (fun _ => 0) (fun _ => 1) f.2,
          affineCoefficientPolynomial q y=0) ∧
        ‖WeakSobolevJet.value (w-affineBoxJet (fun _ => 0) (fun _ => 1) q)‖+
          ‖WeakSobolevJet.field 1 (w-affineBoxJet (fun _ => 0) (fun _ => 1) q)‖ ≤
          A*(‖WeakSobolevJet.value (w-affineBoxJet (fun _ => 0) (fun _ => 1) p)‖+
            ‖WeakSobolevJet.field 1 (w-affineBoxJet (fun _ => 0) (fun _ => 1) p)‖) := by
  have hcorrection := affineBox_uniform_h1_correction
    (fun _ : Fin (d+1) => 0) (fun _ => 1) (fun _ => zero_lt_one)
  let C := hcorrection.choose
  have hC := hcorrection.choose_spec.1
  have hcorr := hcorrection.choose_spec.2
  refine ⟨1+2*C,by positivity,?_⟩
  intro J w hw p
  have hCorrectionWitness := hcorr J p
  let q := hCorrectionWitness.choose
  have hCorrectionWitnessSpec := hCorrectionWitness.choose_spec
  have hq := hCorrectionWitnessSpec.1
  have he := hCorrectionWitnessSpec.2
  refine ⟨q,hq,?_⟩
  have ht := unitCube_selected_affine_trace_bound J w hw p
  have hc := he.trans (mul_le_mul_of_nonneg_left ht hC.le)
  have hj := subtract_affineJet_reconstruction (fun _ => 0) (fun _ => 1) w p q
  rw [hj]
  have ha := h1_value_gradient_add_bound (w-affineBoxJet (fun _ => 0) (fun _ => 1) p)
    (affineBoxJet (fun _ => 0) (fun _ => 1) (p-q))
  exact h1_correction_bound ha hc

theorem unitCube_h2_boundary_affine (d : ℕ) :
    ∃ C > 0, ∀ J : Finset (Fin (d+1) × Bool),
      ∀ u : WeakSobolevJet (d+1) 2
        (volume.restrict (openCoordinateBox (fun _ => 0) (fun _ => 1)))
        (openCoordinateBox (fun _ => 0) (fun _ => 1)),
      (∀ f ∈ J, weakJetBoxFaceLinearMap f.1 (fun _ => 0) (fun _ => 1) zero_lt_one f.2
        (WeakSobolevJet.truncate (by decide : 1 ≤ 2) u)=0) →
      ∃ q : AffineCoefficients (d+1),
        (∀ f ∈ J, ∀ y ∈ coordinateClosedFace f.1 (fun _ => 0) (fun _ => 1) f.2,
          affineCoefficientPolynomial q y=0) ∧
        ‖WeakSobolevJet.value (WeakSobolevJet.truncate (by decide : 1 ≤ 2) u-
          affineBoxJet (fun _ => 0) (fun _ => 1) q)‖+
          ‖WeakSobolevJet.field 1 (WeakSobolevJet.truncate (by decide : 1 ≤ 2) u-
            affineBoxJet (fun _ => 0) (fun _ => 1) q)‖ ≤ C*‖WeakSobolevJet.field 2 u‖ := by
  have hcorrection := unitCube_h1_boundary_correction d
  let A := hcorrection.choose
  have hA := hcorrection.choose_spec.1
  have hcorr := hcorrection.choose_spec.2
  have happroximation := unitCube_h2_affine_approximation d
  let B := happroximation.choose
  have hB := happroximation.choose_spec.1
  have happrox := happroximation.choose_spec.2
  refine ⟨A*B,mul_pos hA hB,?_⟩
  intro J u hu
  have hApproximationWitness := happrox u
  let p := hApproximationWitness.choose
  have hApproximationWitnessSpec := hApproximationWitness.choose_spec
  have hp := hApproximationWitnessSpec
  have hCorrectionWitness := hcorr J (WeakSobolevJet.truncate (by decide : 1 ≤ 2) u) hu p
  let q := hCorrectionWitness.choose
  have hCorrectionWitnessSpec := hCorrectionWitness.choose_spec
  have hq := hCorrectionWitnessSpec.1
  have he := hCorrectionWitnessSpec.2
  refine ⟨q,hq,he.trans ?_⟩
  calc
    _ ≤ A*(B*‖WeakSobolevJet.field 2 u‖) := mul_le_mul_of_nonneg_left hp hA.le
    _ = _ := by ring

theorem unitCube_h2_boundary_affine_actual (d : ℕ) :
    ∃ C > 0, ∀ J : Finset (Fin (d+1) × Bool),
      ∀ u : WeakSobolevJet (d+1) 2
        (volume.restrict (openCoordinateBox (fun _ => 0) (fun _ => 1)))
        (openCoordinateBox (fun _ => 0) (fun _ => 1)),
      (∀ f ∈ J, weakJetBoxFaceLinearMap f.1 (fun _ => 0) (fun _ => 1) zero_lt_one f.2
        (WeakSobolevJet.truncate (by decide : 1 ≤ 2) u)=0) →
      ∃ (p : SpatialCoordinates (d+1) →ᵃ[ℝ] ℝ)
        (r : WeakSobolevJet (d+1) 1
          (volume.restrict (openCoordinateBox (fun _ => 0) (fun _ => 1)))
          (openCoordinateBox (fun _ => 0) (fun _ => 1))),
        (∀ f ∈ J, ∀ y ∈ coordinateClosedFace f.1 (fun _ => 0) (fun _ => 1) f.2, p y=0) ∧
        (WeakSobolevJet.value r =ᵐ[volume.restrict (openCoordinateBox (fun _ => 0) (fun _ => 1))]
          (fun x => WeakSobolevJet.value u x-p x)) ∧
        ‖WeakSobolevJet.value r‖+‖WeakSobolevJet.field 1 r‖ ≤ C*‖WeakSobolevJet.field 2 u‖ := by
  have hestimate := unitCube_h2_boundary_affine d
  let C := hestimate.choose
  have hC := hestimate.choose_spec.1
  have h := hestimate.choose_spec.2
  refine ⟨C,hC,?_⟩
  intro J u hu
  have hCorrectionWitness := h J u hu
  let q := hCorrectionWitness.choose
  have hCorrectionWitnessSpec := hCorrectionWitness.choose_spec
  have hq := hCorrectionWitnessSpec.1
  have he := hCorrectionWitnessSpec.2
  refine ⟨affineCoefficientPolynomial q,
    WeakSobolevJet.truncate (by decide : 1 ≤ 2) u-affineBoxJet (fun _ => 0) (fun _ => 1) q,hq,?_,he⟩
  rw [map_sub,WeakSobolevJet.truncate_value,affineBoxJet_value]
  filter_upwards [Lp.coeFn_sub (WeakSobolevJet.value u) (affineBoxValueMap (fun _ => 0) (fun _
      => 1) q),
    affineBoxValueMap_ae (fun _ => 0) (fun _ => 1) q] with x hx hqae
  rw [hx,Pi.sub_apply,hqae]

end Papers.arxiv_2610_02983
