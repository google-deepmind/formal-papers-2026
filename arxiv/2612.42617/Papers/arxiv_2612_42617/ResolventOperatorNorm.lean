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

public import Papers.arxiv_2612_42617.RegularizedOrder

/-! # Operator norm bounds for Hermitian resolvents -/

@[expose] public section

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

variable {p : ℕ} {A B : Matrix (Fin p) (Fin p) ℂ} {z : ℂ}

/-- A Hermitian matrix has no spectrum in the upper half-plane. -/
theorem hermitian_shift_isUnit (hA : A.IsHermitian) (hz : 0 < z.im) :
    IsUnit (A - z • 1) := by
  have hn : z ∉ spectrum ℂ A := fun h => hz.ne' (hA.isSelfAdjoint.im_eq_zero_of_mem_spectrum h)
  simpa only [Algebra.algebraMap_eq_smul_one, neg_sub] using (spectrum.notMem_iff.mp hn).neg

private theorem ofReal_sub_ne_zero (x : ℝ) (hz : 0 < z.im) : (x : ℂ) - z ≠ 0 := by
  intro h
  have := congrArg Complex.im (sub_eq_zero.mp h)
  simpa [hz.ne'] using this.symm

/-- In the spectral basis, a centered resolvent acts by its scalar multipliers. -/
private theorem norm_resolvent_sub_scalar (hA : A.IsHermitian) (hz : 0 < z.im) (c : ℂ) :
    ‖(A - z • 1)⁻¹ - c • 1‖ =
      ‖fun i => ((hA.eigenvalues i : ℂ) - z)⁻¹ - c‖ := by
  let U := Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
  let d := fun i => (hA.eigenvalues i : ℂ) - z
  have hshift : U (diagonal d) = A - z • 1 := by
    calc
      _ = U (diagonal (RCLike.ofReal ∘ hA.eigenvalues) - z • 1) := by
        rw [smul_one_eq_diagonal, diagonal_sub]
        rfl
      _ = _ := by
        rw [map_sub, map_smul, map_one]; exact congrArg (· - z • 1) hA.spectral_theorem.symm
  have hinv : (A - z • 1)⁻¹ = U (diagonal fun i => (d i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [← hshift, ← map_mul, diagonal_mul_diagonal]
    simp only [d, mul_inv_cancel₀ (ofReal_sub_ne_zero _ hz), diagonal_one, map_one]
  have heq : (A - z • 1)⁻¹ - c • 1 = U (diagonal fun i => (d i)⁻¹ - c) := by
    rw [hinv, ← diagonal_sub, ← smul_one_eq_diagonal, map_sub, map_smul, map_one]
  rw [heq]
  simp only [U, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  rfl

/-- The resolvent of a Hermitian matrix has norm at most the reciprocal height. -/
theorem norm_hermitian_resolvent_le (hA : A.IsHermitian) (hz : 0 < z.im) :
    ‖(A - z • 1)⁻¹‖ ≤ 1 / z.im := by
  suffices h : ‖(A - z • 1)⁻¹ - (0 : ℂ) • 1‖ ≤ 1 / z.im by simpa using h
  rw [norm_resolvent_sub_scalar hA hz]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  simp only [sub_zero, norm_inv, one_div]
  apply inv_anti₀ hz
  simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos hz] using
    Complex.abs_im_le_norm ((hA.eigenvalues i : ℂ) - z)

private theorem norm_scalar_resolvent_sub_center (x : ℝ) (hz : 0 < z.im) :
    ‖((x : ℂ) - z)⁻¹ - Complex.I / (2 * (z.im : ℂ))‖ = 1 / (2 * z.im) := by
  let w := (x : ℂ) - z
  have hw : w ≠ 0 := ofReal_sub_ne_zero x hz
  have hy : (z.im : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have hnum : 2 * (z.im : ℂ) - Complex.I * w = -Complex.I * (star w) := by
    apply Complex.ext <;> simp [w, Complex.mul_re, Complex.mul_im]
    ring
  have heq : w⁻¹ - Complex.I / (2 * (z.im : ℂ)) =
      (-Complex.I * star w) / (2 * (z.im : ℂ) * w) := by
    rw [← hnum]
    field_simp
  change ‖w⁻¹ - _‖ = _
  rw [heq, norm_div, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, norm_star,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz, one_mul]
  norm_num
  field_simp [norm_ne_zero_iff.mpr hw]

/-- All Hermitian resolvents of height η lie in a common operator norm ball
of radius 1/(2η) centered at i/(2η) times the identity. -/
theorem norm_hermitian_resolvent_sub_center_le (hA : A.IsHermitian) (hz : 0 < z.im) :
    ‖(A - z • 1)⁻¹ - (Complex.I / (2 * (z.im : ℂ))) • 1‖ ≤ 1 / (2 * z.im) := by
  rw [norm_resolvent_sub_scalar hA hz]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  exact (norm_scalar_resolvent_sub_center _ hz).le

/-- The sharp uniform bound for the difference of two Hermitian resolvents. -/
theorem norm_hermitian_resolvent_sub_resolvent_le (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hz : 0 < z.im) : ‖(A - z • 1)⁻¹ - (B - z • 1)⁻¹‖ ≤ 1 / z.im := by
  let C : Matrix (Fin p) (Fin p) ℂ := (Complex.I / (2 * (z.im : ℂ))) • 1
  calc
    _ = ‖((A - z • 1)⁻¹ - C) - ((B - z • 1)⁻¹ - C)‖ := by congr 1; abel
    _ ≤ _ := norm_sub_le _ _
    _ ≤ 1 / (2 * z.im) + 1 / (2 * z.im) :=
      add_le_add (norm_hermitian_resolvent_sub_center_le hA hz)
        (norm_hermitian_resolvent_sub_center_le hB hz)
    _ = _ := by ring

open scoped ComplexOrder in
/-- The normalized trace bound is attained in dimension one, even for positive
semidefinite matrices. The perturbation rank and the height both equal one. -/
theorem resolvent_trace_rank_sharp_example :
    let A := (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    let B : Matrix (Fin 1) (Fin 1) ℂ := 0
    let z := 1 + Complex.I
    A.PosSemidef ∧ B.PosSemidef ∧ (A - B).rank = 1 ∧ z.im = 1 ∧
      ‖(A - z • 1)⁻¹.trace - (B - z • 1)⁻¹.trace‖ = 1 := by
  dsimp only
  refine ⟨Matrix.PosSemidef.one.smul (by norm_num : 0 ≤ (2 : ℂ)), .zero, ?_, by simp, ?_⟩
  · simp [rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_iff_ne_zero.mpr (two_ne_zero : (2 : ℂ) ≠ 0))]
  simp only [Matrix.inv_subsingleton, Matrix.trace_diagonal, Fin.sum_univ_one, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, Matrix.zero_apply, mul_one,
    Ring.inverse_eq_inv]
  suffices h : ((2 : ℂ) - (1 + Complex.I))⁻¹ - (0 - (1 + Complex.I))⁻¹ = 1 by rw [h, norm_one]
  apply Complex.ext <;> norm_num [Complex.inv_re, Complex.inv_im, Complex.normSq_apply]

section Real

variable {P Q : Covariance p}

private theorem psd_add_one_posDef (hP : P.PosSemidef) : (P + 1).PosDef :=
  Matrix.PosDef.posSemidef_add hP Matrix.PosDef.one

theorem psd_add_one_isUnit (hP : P.PosSemidef) : IsUnit (P + 1) :=
  (psd_add_one_posDef hP).isUnit

theorem psd_add_one_inv_isUnit (hP : P.PosSemidef) : IsUnit (P + 1)⁻¹ :=
  (psd_add_one_posDef hP).inv.isUnit

theorem psd_add_one_inv_nonneg (hP : P.PosSemidef) : 0 ≤ (P + 1)⁻¹ :=
  (psd_add_one_posDef hP).inv.posSemidef.nonneg

theorem psd_add_one_inv_le_one (hP : P.PosSemidef) : (P + 1)⁻¹ ≤ 1 := by
  simpa using matrix_inv_antitone_posDef Matrix.PosDef.one (psd_add_one_posDef hP)
    (le_add_of_nonneg_left hP.nonneg)

/-- At shift −1, two positive semidefinite matrices have resolvents
whose difference has operator norm at most one. -/
theorem norm_psd_add_one_inv_sub_inv_le_one (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    ‖(P + 1)⁻¹ - (Q + 1)⁻¹‖ ≤ 1 := by
  let D := (P + 1)⁻¹ - (Q + 1)⁻¹
  have hD : IsSelfAdjoint D := (psd_add_one_posDef hP).inv.isHermitian.isSelfAdjoint.sub
    (psd_add_one_posDef hQ).inv.isHermitian.isSelfAdjoint
  have hu : D ≤ algebraMap ℝ (Covariance p) 1 := by
    rw [map_one]
    exact (sub_le_self _ (psd_add_one_inv_nonneg hQ)).trans (psd_add_one_inv_le_one hP)
  have hl : algebraMap ℝ (Covariance p) (-1) ≤ D := by
    rw [map_neg, map_one]
    exact (neg_le_neg (psd_add_one_inv_le_one hQ)).trans (neg_le_sub_iff_le_add.mpr
      (by simpa using psd_add_one_inv_nonneg hP))
  change ‖D‖ ≤ 1
  rw [← cfc_id' ℝ D hD]
  apply norm_cfc_le zero_le_one
  intro y hy
  exact abs_le.mpr ⟨(algebraMap_le_iff_le_spectrum hD).mp hl y hy,
    (le_algebraMap_iff_spectrum_le hD).mp hu y hy⟩

/-- A norm bound on a positive semidefinite matrix gives a dimension-free
lower bound on the normalized trace of its resolvent at −1. -/
theorem normalizedTrace_inv_add_one_lower {n : ℕ} {W : Covariance n} {K : ℝ}
    (hn : 0 < n) (hW : W.PosSemidef) (hK : 0 ≤ K) (hWK : ‖W‖ ≤ K) :
    1 / (1 + K) ≤ (W + 1)⁻¹.trace / (n : ℝ) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hpos : 0 < 1 + K := by positivity
  have hupper : W ≤ K • 1 := by
    rw [← Algebra.algebraMap_eq_smul_one,
      le_algebraMap_iff_spectrum_le hW.isHermitian.isSelfAdjoint]
    intro x hx
    exact (Real.le_norm_self x).trans ((spectrum.norm_le_norm_of_mem hx).trans hWK)
  have hshift : W + 1 ≤ (1 + K) • 1 := by
    rw [add_smul, one_smul, add_comm (1 : Covariance n)]
    exact add_le_add_left hupper 1
  have hinv := matrix_inv_antitone_posDef (psd_add_one_posDef hW)
    (Matrix.PosDef.one.smul hpos) hshift
  let : Invertible (1 + K) := invertibleOfNonzero hpos.ne'
  have htrace := (Matrix.le_iff.mp hinv).trace_nonneg
  rw [Matrix.trace_sub, Matrix.inv_smul _ _ (by simp), invOf_eq_inv, inv_one, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htrace
  exact (le_div_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ))).mpr
    (by simpa [one_div] using sub_nonneg.mp htrace)

end Real
end Papers.arxiv_2612_42617
