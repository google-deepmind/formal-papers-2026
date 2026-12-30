/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.GaussianCompanionComparison
public import Papers.arxiv_2612_42617.HeldOutResolventMoments

/-! # The finite-sample companion trace identity for unit population weights -/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- Every coordinate spectral measure has mass one and its Poisson transform is
strictly positive at any point in the upper half-plane. -/
theorem coordinate_resolvent_im_pos {S : Covariance p} (hS : S.IsHermitian) (i : Fin p)
    {z : ℂ} (hz : 0 < z.im) : 0 < ((S.map Complex.ofReal - z • 1)⁻¹ i i).im := by
  rw [← coordinate_bulkPoisson_eq_resolvent_im hS i (E := z.re) hz,
    coordinate_cfc_eq_spectral_sum hS]
  let w (j : Fin p) := ((hS.eigenvectorUnitary : Covariance p) i j)^2
  have hone := coordinate_cfc_eq_spectral_sum hS (fun _ => 1) i
  rw [cfc_const 1 S hS.isSelfAdjoint] at hone
  simp only [map_one, Matrix.one_apply_eq, mul_one] at hone
  have hp : ∃ j, 0 < w j := by
    by_contra! hall
    have hw : ∀ j, w j = 0 := fun j => le_antisymm (hall j) (sq_nonneg _)
    change 1 = ∑ j, w j at hone
    simp [hw] at hone
  obtain ⟨j, hj⟩ := hp
  apply Finset.sum_pos'
  · intro k _
    unfold bulkPoissonKernel
    positivity
  · exact ⟨j, Finset.mem_univ _, mul_pos hj (by unfold bulkPoissonKernel; positivity)⟩

private theorem norm_diagonal_entry_le (A : Matrix (Fin p) (Fin p) ℂ) (i : Fin p) :
    ‖A i i‖ ≤ ‖A‖ := by
  let e : EuclideanSpace ℂ (Fin p) := EuclideanSpace.single i 1
  have h := A.l2_opNorm_mulVec e
  have hc := PiLp.norm_apply_le (WithLp.toLp 2 (A *ᵥ e.ofLp)) i
  simpa [e, EuclideanSpace.single, Matrix.mulVec_single_one] using hc.trans h

private theorem ordinary_coordinate_schur (X : Design n p) (i : Fin p) {z : ℂ} (hz : 0 < z.im) :
    ((sampleCovariance X).map Complex.ofReal - z • 1)⁻¹ i i =
      -1 / (z * (1 + heldOutQuadratic X (fun _ => 1) i z)) := by
  have h := sample_coordinateResolvent_eq_leaveOne X i z (Or.inl hz.ne')
  have he : sqrtWeightedColumns (designMatrix X) (fun _ => 1) = designMatrix X := by
    ext j k
    simp [sqrtWeightedColumns]
  simpa only [heldOutQuadratic, deletedWeightedCompanion, he, standardDesignColumn,
    complexQuadraticForm, leaveOneQuadratic] using h

/-- Inversion of the scalar Schur denominator costs at most |z|/Im(z).
Both conclusions hold deterministically for every real array. -/
theorem ordinaryCompanion_denom_bound (X : Design n p) (i : Fin p) {z : ℂ} (hz : 0 < z.im) :
    1 + heldOutQuadratic X (fun _ => 1) i z ≠ 0 ∧
      ‖(1 + heldOutQuadratic X (fun _ => 1) i z)⁻¹‖ ≤ ‖z‖ / z.im := by
  let q := heldOutQuadratic X (fun _ => 1) i z
  let S := sampleCovariance X
  let R := (S.map Complex.ofReal - z • 1)⁻¹
  have hdiag : R i i = -1/(z*(1+q)) := ordinary_coordinate_schur X i hz
  have hpos : 0 < (R i i).im := coordinate_resolvent_im_pos
    (sampleCovariance_posSemidef X).isHermitian i hz
  have hden : 1+q ≠ 0 := by
    intro h
    rw [hdiag, h] at hpos
    simp at hpos
  have hZ : z ≠ 0 := fun h => by simp [h] at hz
  have hscale : (1+q)⁻¹ = -(z * R i i) := by
    rw [hdiag]
    field_simp [hZ, hden]
  refine ⟨hden, ?_⟩
  change ‖(1+q)⁻¹‖ ≤ _
  rw [hscale, norm_neg, norm_mul]
  have hH := (sampleCovariance_posSemidef X).isHermitian.map Complex.ofReal (by intro x; simp)
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left
    ((norm_diagonal_entry_le R i).trans (norm_hermitian_resolvent_le hH hz)) (norm_nonneg z)

/-- Rectangular push-through of the shifted inverse yields the same trace of
the two Gram matrices times their respective resolvents, even if they are singular. -/
private theorem gram_trace_shift_identity (A : Matrix (Fin n) (Fin p) ℂ)
    (B : Matrix (Fin p) (Fin n) ℂ) (z : ℂ)
    (hW : IsUnit (A * B - z • 1)) (hS : IsUnit (B * A - z • 1)) :
    (n : ℂ) + z * (A * B - z • 1)⁻¹.trace = (p : ℂ) + z * (B * A - z • 1)⁻¹.trace := by
  let W := A*B - z • 1
  let S := B*A - z • 1
  have hw := Matrix.nonsing_inv_mul W ((Matrix.isUnit_iff_isUnit_det W).mp hW)
  have hs := Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS)
  have hs' := Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS)
  have hc : W*A = A*S := by simp [W, S, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc]
  have hpush : W⁻¹*A = A*S⁻¹ := by
    calc
      _ = W⁻¹*(A*S)*S⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_assoc A, hs', Matrix.mul_one]
      _ = _ := by rw [← hc, ← Matrix.mul_assoc W⁻¹, hw, Matrix.one_mul]
  have htr : (W⁻¹*(A*B)).trace = (S⁻¹*(B*A)).trace := by
    rw [← Matrix.mul_assoc, hpush, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  have hTW : (W⁻¹*(A*B)).trace = (n : ℂ)+z*W⁻¹.trace := by
    rw [show A*B = W + z • 1 by simp [W], Matrix.mul_add, hw, Matrix.mul_smul,
      Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul]
    simp
  have hTS : (S⁻¹*(B*A)).trace = (p : ℂ)+z*S⁻¹.trace := by
    rw [show B*A = S + z • 1 by simp [S], Matrix.mul_add, hs, Matrix.mul_smul,
      Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul]
    simp
  exact hTW.symm.trans (htr.trans hTS)

/-- Exact finite relation between the ordinary companion trace and its held-out
standardized columns. The normalization is by sample size on both sides. -/
theorem ordinaryCompanion_trace_identity (X : Design n p) (hn : 0 < n) {z : ℂ} (hz : 0 < z.im) :
    1 + z * normalizedResolventTrace ((isotropicCompanion (designMatrix X)).map Complex.ofReal) z =
      (n : ℂ)⁻¹ * ∑ i, heldOutQuadratic X (fun _ => 1) i z /
        (1+heldOutQuadratic X (fun _ => 1) i z) := by
  let q := fun i => heldOutQuadratic X (fun _ => 1) i z
  let W := (isotropicCompanion (designMatrix X)).map Complex.ofReal
  let S := (sampleCovariance X).map Complex.ofReal
  let Y := (designMatrix X).map Complex.ofReal
  let A := (n : ℂ)⁻¹ • Y
  have hW : A*Yᵀ = W := by
    ext a b
    simp [A, Y, W, isotropicCompanion, Matrix.smul_apply, Matrix.mul_apply,
      Finset.mul_sum, mul_assoc]
  have hS : Yᵀ*A = S := by
    ext a b
    simp [A, Y, S, sampleCovariance, Matrix.smul_apply, Matrix.mul_apply,
      Finset.mul_sum, mul_left_comm]
  have hWh : W.IsHermitian := by
    have h := (posSemidef_self_mul_conjTranspose (designMatrix X)).smul
      (by positivity : 0 ≤ (n : ℝ)⁻¹)
    apply IsHermitian.map _ Complex.ofReal (by intro x; simp)
    simpa [isotropicCompanion, conjTranspose_eq_transpose_of_trivial] using h.isHermitian
  have hSh : S.IsHermitian := (sampleCovariance_posSemidef X).isHermitian.map _ (by intro x; simp)
  have ht := gram_trace_shift_identity A Yᵀ z (hW ▸ hermitian_shift_isUnit hWh hz)
    (hS ▸ hermitian_shift_isUnit hSh hz)
  rw [hW,hS] at ht
  have hZ : z ≠ 0 := fun h => by simp [h] at hz
  have he (i) : q i/(1+q i) = 1 + z*((S - z • 1)⁻¹ i i) := by
    have hr : (S - z • 1)⁻¹ i i = -1/(z*(1+q i)) := ordinary_coordinate_schur X i hz
    rw [hr]
    have hden : 1+q i ≠ 0 := (ordinaryCompanion_denom_bound X i hz).1
    field_simp [hZ, hden]
    ring
  change 1+z*((W-z • 1)⁻¹.trace / n) = (n : ℂ)⁻¹ * ∑ i, q i/(1+q i)
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  change 1+z*((W-z • 1)⁻¹.trace / n) = (n : ℂ)⁻¹ * ((p : ℂ)+z*(S-z • 1)⁻¹.trace)
  rw [← ht]
  field_simp [show (n : ℂ) ≠ 0 by exact_mod_cast hn.ne']

end Papers.arxiv_2612_42617
