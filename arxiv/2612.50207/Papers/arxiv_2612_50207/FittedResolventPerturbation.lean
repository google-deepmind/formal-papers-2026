/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FittedResolventTrace
public import Papers.arxiv_2612_50207.ComplexRestorationTrace
import Mathlib.Tactic

/-! # Perturbation of a normalized weighted resolvent trace -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder

variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "Mat" => Matrix d d ℝ
local notation "CMat" => Matrix d d ℂ

/-- Complexification preserves the Euclidean operator norm even for a nonsymmetric weight. -/
theorem realMatrix_complex_opNorm_eq_general (A : Mat) : ‖A.map Complex.ofReal‖ = ‖A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sq, sq, ← l2_opNorm_conjTranspose_mul_self, ← l2_opNorm_conjTranspose_mul_self]
  have hstar : Aᴴ.map Complex.ofReal = (A.map Complex.ofReal)ᴴ :=
    conjTranspose_map _ (fun _ ↦ by simp)
  rw [← hstar]
  let φ := Complex.ofRealHom.mapMatrix (m := d)
  change ‖φ Aᴴ * φ A‖ = _
  rw [← map_mul]
  exact realMatrix_complex_opNorm_eq (isHermitian_conjTranspose_mul_self A)

private abbrev fittedShift (H : Mat) (s η : ℝ) : CMat :=
  H.map Complex.ofReal - ((s : ℂ) + (η : ℂ)*Complex.I) • 1

/-- The complex resolvent is defined and has norm at most the reciprocal bandwidth. -/
theorem fittedResolvent_isUnit_and_norm_le (H : Mat) (hH : H.IsHermitian) (s : ℝ)
    {η : ℝ} (hη : 0 < η) :
    let A := H.map Complex.ofReal - ((s : ℂ) + (η : ℂ)*Complex.I) • 1
    IsUnit A ∧ ‖A⁻¹‖ ≤ 1/η := by
  let z : ℂ := s + η*Complex.I
  let T : CMat := z • 1 - H.map Complex.ofReal
  have hz : z.im = η := by simp [z]
  have h := complexPencil_isUnit_and_norm_inv_le (1 : CMat) (H.map Complex.ofReal)
    (ℓ := 1) zero_lt_one (by simp) (realMatrix_complex_isHermitian hH) z (hz ▸ hη)
  have ht : IsUnit T := h.1
  have bound : ‖T⁻¹‖ ≤ 1/η := by simpa only [one_mul, hz] using h.2
  change IsUnit (fittedShift H s η) ∧ ‖(fittedShift H s η)⁻¹‖ ≤ 1/η
  have he : fittedShift H s η = -T := neg_sub _ _ |>.symm
  have hi : (-T)⁻¹ = -T⁻¹ := Matrix.inv_eq_right_inv (by
    rw [neg_mul_neg, mul_nonsing_inv T (T.isUnit_iff_isUnit_det.mp ht)])
  rw [he, hi, norm_neg]
  exact ⟨ht.neg, bound⟩

private theorem fittedShift_sub_le (H H' : Mat) (s s' η : ℝ) :
    ‖fittedShift H s η - fittedShift H' s' η‖ ≤ ‖H-H'‖ + |s-s'| := by
  let φ := Complex.ofRealHom.mapMatrix (m := d)
  have he : fittedShift H s η - fittedShift H' s' η =
      φ (H-H') - ((s-s' : ℝ) : ℂ) • (1 : CMat) := by
    unfold fittedShift
    rw [map_sub, Complex.ofReal_sub, sub_smul, add_smul, add_smul]
    change _ = (H.map Complex.ofReal - H'.map Complex.ofReal) - _
    abel
  have hone : ‖(1 : CMat)‖ ≤ 1 := by
    calc ‖(1 : CMat)‖ = ‖fun _ : d ↦ (1 : ℂ)‖ := by
           simpa only [diagonal_one] using l2_opNorm_diagonal (fun _ : d ↦ (1 : ℂ))
         _ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i ↦ by simp)
  rw [he]
  apply (norm_sub_le _ _).trans
  apply add_le_add ((realMatrix_complex_opNorm_eq_general (H-H')).le)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hone (abs_nonneg _)).trans_eq (mul_one _)

/-- Resolvent identity for a simultaneous change in the Hermitian matrix and the real
part of the spectral parameter, at a common positive imaginary part. -/
theorem fittedResolvent_sub_le (H H' : Mat) (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    (s s' : ℝ) {η : ℝ} (hη : 0 < η) :
    ‖(H.map Complex.ofReal - ((s : ℂ) + (η : ℂ)*Complex.I) • 1)⁻¹ -
      (H'.map Complex.ofReal - ((s' : ℂ) + (η : ℂ)*Complex.I) • 1)⁻¹‖ ≤
      (‖H-H'‖ + |s-s'|)/η^2 := by
  let A := fittedShift H s η
  let B := fittedShift H' s' η
  obtain ⟨ha,hai⟩ := fittedResolvent_isUnit_and_norm_le H hH s hη
  obtain ⟨hb,hbi⟩ := fittedResolvent_isUnit_and_norm_le H' hH' s' hη
  change ‖A⁻¹-B⁻¹‖ ≤ _
  rw [Matrix.inv_sub_inv (iff_of_true ha hb)]
  have diff : ‖B-A‖ ≤ ‖H-H'‖ + |s-s'| := by
    rw [norm_sub_rev]
    exact fittedShift_sub_le H H' s s' η
  have hleft := (l2_opNorm_mul A⁻¹ (B-A)).trans (mul_le_mul hai diff (norm_nonneg _) (by positivity))
  exact (l2_opNorm_mul (A⁻¹*(B-A)) B⁻¹).trans
    ((mul_le_mul hleft hbi (norm_nonneg _) (by positivity)).trans_eq (by ring))

/-- Changing the real matrix weight costs one resolvent factor. Changing the
Hermitian matrix or its center costs two. The trace contributes the dimension
divided by the sample size. -/
theorem fittedWeightedResolventTrace_sub_le (n : ℕ) (H H' W W' : Mat)
    (hH : H.IsHermitian) (hH' : H'.IsHermitian) (s s' : ℝ) {η : ℝ} (hη : 0 < η) :
    ‖fittedWeightedResolventTrace n H W s η - fittedWeightedResolventTrace n H' W' s' η‖ ≤
      ((Fintype.card d : ℝ)/n) * (‖W-W'‖/η + ‖W'‖*(‖H-H'‖ + |s-s'|)/η^2) := by
  let φ := Complex.ofRealHom.mapMatrix (m := d)
  let R := (fittedShift H s η)⁻¹
  let R' := (fittedShift H' s' η)⁻¹
  let D := R*φ W-R'*φ W'
  have decomp : D = R*φ (W-W') + (R-R')*φ W' := by
    simp only [D, map_sub, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hr := (fittedResolvent_isUnit_and_norm_le H hH s hη).2
  have hd := fittedResolvent_sub_le H H' hH hH' s s' hη
  have h₁ : ‖R*φ (W-W')‖ ≤ (1/η)*‖W-W'‖ := by
    apply (l2_opNorm_mul ..).trans
    exact mul_le_mul hr (realMatrix_complex_opNorm_eq_general _).le (norm_nonneg _) (by positivity)
  have h₂ : ‖(R-R')*φ W'‖ ≤ ((‖H-H'‖+|s-s'|)/η^2)*‖W'‖ := by
    apply (l2_opNorm_mul ..).trans
    exact mul_le_mul hd (realMatrix_complex_opNorm_eq_general _).le (norm_nonneg _) (by positivity)
  have hop : ‖D‖ ≤ ‖W-W'‖/η + ‖W'‖*(‖H-H'‖ + |s-s'|)/η^2 := by
    rw [decomp]
    exact (norm_add_le ..).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have htr := (complex_trace_norm_le_rank_mul_opNorm D).trans (mul_le_mul
    (show (D.rank : ℝ) ≤ Fintype.card d by exact_mod_cast D.rank_le_card_width)
    hop (norm_nonneg _) (Nat.cast_nonneg _))
  change ‖(n:ℂ)⁻¹*(R*φ W).trace-(n:ℂ)⁻¹*(R'*φ W').trace‖ ≤ _
  rw [← mul_sub, ← trace_sub, norm_mul, norm_inv, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left htr (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans_eq (by ring)

end Papers.arxiv_2612_50207
