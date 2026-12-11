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

public import Papers.arxiv_2610_02983.Spatial.AffineBoxNormScaling
public import Papers.arxiv_2610_02983.Spatial.AffineJetTraceIdentities

/-! Scale-consistent bounds for the actual weak face traces of every H¹ state.
Only the real physical side length enters the trace bound. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

private theorem trace_bound_of_square_bound {l t v g : ℝ} (hl : 0 < l)
    (ht : 0 ≤ t) (hv : 0 ≤ v) (hg : 0 ≤ g)
    (hsq : t ^ 2 ≤ 2 / l * v ^ 2 + 2 * l * g ^ 2) :
    Real.sqrt l * t ≤ 2 * (v + l * g) := by
  have h := mul_le_mul_of_nonneg_left hsq hl.le
  have hc : l * (2 / l) = 2 := by field_simp
  rw [mul_add, ← mul_assoc, hc] at h
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) ht) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt hl.le]
  nlinarith only [h, sq_nonneg v, sq_nonneg (l * g), mul_nonneg hv (mul_nonneg hl.le hg)]

theorem physicalBox_weak_face_scaled_bound (i : Fin (d + 1)) (a ℓ : Fin (d + 1) → ℝ)
    (hℓ : ∀ j, 0 < ℓ j) (upper : Bool)
    (w : WeakSobolevJet (d + 1) 1 (volume.restrict (openCoordinateBox a (fun j => a j + ℓ j)))
      (openCoordinateBox a (fun j => a j + ℓ j))) :
    Real.sqrt (ℓ i)*‖weakJetBoxFaceLinearMap i a (fun j => a j+ℓ j)
      (lt_add_of_pos_right _ (hℓ i)) upper w‖ ≤
      2*(‖WeakSobolevJet.value w‖+ℓ i*‖WeakSobolevJet.field 1 w‖) := by
  apply trace_bound_of_square_bound (hℓ i) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
  rw [weakJetBoxFaceLinearMap_apply]
  simpa only [add_sub_cancel_left] using
    weakJetBoxFaceTrace_norm_sq i a (fun j => a j + ℓ j) (lt_add_of_pos_right _ (hℓ i)) upper w

theorem physicalBox_weak_face_uniform_bound (i : Fin (d + 1)) (a ℓ : Fin (d + 1) → ℝ)
    (hℓ : ∀ j, 0 < ℓ j) (upper : Bool) (h κ : ℝ) (_hh : 0 < h) (hκ : 1 ≤ κ)
    (hupper : ℓ i ≤ κ * h)
    (w : WeakSobolevJet (d + 1) 1 (volume.restrict (openCoordinateBox a (fun j => a j + ℓ j)))
      (openCoordinateBox a (fun j => a j + ℓ j))) :
    Real.sqrt (ℓ i)*‖weakJetBoxFaceLinearMap i a (fun j => a j+ℓ j)
      (lt_add_of_pos_right _ (hℓ i)) upper w‖ ≤
      2*κ*(‖WeakSobolevJet.value w‖+h*‖WeakSobolevJet.field 1 w‖) := by
  have htrace := physicalBox_weak_face_scaled_bound i a ℓ hℓ upper w
  have hg := mul_le_mul_of_nonneg_right hupper (norm_nonneg (WeakSobolevJet.field 1 w))
  have hv := mul_le_mul_of_nonneg_right hκ (norm_nonneg (WeakSobolevJet.value w))
  nlinarith

theorem physicalBox_affine_face_norm_scaling (i : Fin (d + 1)) (a ℓ : Fin (d + 1) → ℝ)
    (hℓ : ∀ j, 0 < ℓ j) (upper : Bool) (p : AffineCoefficients (d + 1)) :
    Real.sqrt (∏ j, ℓ j)*
      ‖affineBoxFaceMap i (fun _ => 0)
        (fun _ => 1) zero_lt_one upper (affineBoxPullback a ℓ hℓ p)‖ =
      Real.sqrt (ℓ i)*
        ‖affineBoxFaceMap i a (fun j => a j+ℓ j) (lt_add_of_pos_right _ (hℓ i)) upper p‖ := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (Finset.prod_pos fun j _ => hℓ j).le,
    Real.sq_sqrt (hℓ i).le,affineBoxFaceMap_scaling_sq i a ℓ hℓ upper p]
  field_simp [(hℓ i).ne']

private theorem trace_norm_difference {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →ₗ[ℝ] F) {u v : E} {z : F}
    (hu : L u = 0) (hv : L v = z) : ‖L (u - v)‖ = ‖z‖ := by
  rw [map_sub, hu, hv, zero_sub, norm_neg]

private theorem affine_face_residual_bound (a ℓ : Fin (d + 1) → ℝ)
    (hℓ : ∀ j, 0 < ℓ j) (h κ : ℝ) (hh : 0 < h) (hκ : 1 ≤ κ)
    (i : Fin (d + 1)) (upper : Bool) (hupper : ℓ i ≤ κ * h)
    (w : WeakSobolevJet (d + 1) 1 (volume.restrict (openCoordinateBox a (fun j => a j + ℓ j)))
      (openCoordinateBox a (fun j => a j + ℓ j))) (p : AffineCoefficients (d + 1))
    (hw : weakJetBoxFaceLinearMap i a (fun j => a j + ℓ j)
      (lt_add_of_pos_right _ (hℓ i)) upper w = 0) :
    Real.sqrt (ℓ i) * ‖affineBoxFaceMap i a (fun j => a j + ℓ j)
      (lt_add_of_pos_right _ (hℓ i)) upper p‖ ≤
      2 * κ * (‖WeakSobolevJet.value (w - affineBoxJet a (fun j => a j + ℓ j) p)‖ +
        h * ‖WeakSobolevJet.field 1 (w - affineBoxJet a (fun j => a j + ℓ j) p)‖) := by
  have ht := physicalBox_weak_face_uniform_bound i a ℓ hℓ upper h κ hh hκ hupper
    (w - affineBoxJet a (fun j => a j + ℓ j) p)
  have he := trace_norm_difference _ hw
    (weakJetBoxFaceLinearMap_affine i a (fun j => a j + ℓ j) (lt_add_of_pos_right _ (hℓ i)) upper p)
  exact (congrArg (fun x : ℝ => Real.sqrt (ℓ i) * x) he.symm).le.trans ht

theorem physicalBox_selected_reference_trace_bound (a ℓ : Fin (d + 1) → ℝ)
    (hℓ : ∀ j, 0 < ℓ j) (h κ : ℝ) (hh : 0 < h) (hκ : 1 ≤ κ)
    (hupper : ∀ i, ℓ i ≤ κ * h) (J : Finset (Fin (d + 1) × Bool))
    (w : WeakSobolevJet (d + 1) 1 (volume.restrict (openCoordinateBox a (fun j => a j + ℓ j)))
      (openCoordinateBox a (fun j => a j + ℓ j)))
    (hw : ∀ f ∈ J, weakJetBoxFaceLinearMap f.1 a (fun j => a j + ℓ j)
      (lt_add_of_pos_right _ (hℓ f.1)) f.2 w = 0) (p : AffineCoefficients (d + 1)) :
    Real.sqrt (∏ j, ℓ j)*‖affineBoxSelectedFaceMap (fun _ => 0) (fun _ => 1)
      (fun _ => zero_lt_one) J (affineBoxPullback a ℓ hℓ p)‖ ≤
      2*κ*(‖WeakSobolevJet.value (w-affineBoxJet a (fun j => a j+ℓ j) p)‖+
        h*‖WeakSobolevJet.field 1 (w-affineBoxJet a (fun j => a j+ℓ j) p)‖) := by
  classical
  have hroot : 0 < Real.sqrt (∏ j, ℓ j) := Real.sqrt_pos.mpr (Finset.prod_pos fun j _ => hℓ j)
  apply (le_div_iff₀' hroot).mp
  apply affineBoxSelectedFaceMap_norm_le_of_mem _ _ _ J _ (by positivity)
  intro f hf
  apply (le_div_iff₀' hroot).mpr
  rw [physicalBox_affine_face_norm_scaling]
  exact affine_face_residual_bound a ℓ hℓ h κ hh hκ f.1 f.2 (hupper f.1) w p (hw f hf)

end Papers.arxiv_2610_02983
