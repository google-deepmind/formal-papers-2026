/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.HermitianComplexification
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-! # The resolvent bound for a complex ridge pencil -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder InnerProductSpace

variable {d : Type*} [Fintype d] [DecidableEq d]

private theorem hermitian_norm_diagonal {𝕜 : Type*} [RCLike 𝕜] {S : Matrix d d 𝕜}
    (hS : S.IsHermitian) : ‖S‖ = ‖RCLike.ofReal (K := 𝕜) ∘ hS.eigenvalues‖ := by
  calc ‖S‖ = _ := congrArg norm hS.spectral_theorem
       _ = _ := by simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
         CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]

/-- Complexification preserves the Euclidean operator norm of a real symmetric matrix. -/
theorem realMatrix_complex_opNorm_eq {S : Matrix d d ℝ} (hS : S.IsHermitian) :
    ‖S.map Complex.ofReal‖ = ‖S‖ := by
  rw [hermitian_norm_diagonal (realMatrix_complex_isHermitian hS), hermitian_norm_diagonal hS]
  have same : (realMatrix_complex_isHermitian hS).eigenvalues = hS.eigenvalues := by
    unfold IsHermitian.eigenvalues
    rw [realMatrix_complex_orderedEigenvalues]
  rw [same]
  change ‖fun i ↦ (hS.eigenvalues i : ℂ)‖ = ‖hS.eigenvalues‖
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa only [Complex.norm_real] using norm_le_pi_norm hS.eigenvalues i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa only [Complex.norm_real] using norm_le_pi_norm (fun i ↦ (hS.eigenvalues i : ℂ)) i

private theorem posSemidef_complex_ofReal {S : Matrix d d ℝ} (hS : S.PosSemidef) :
    (S.map Complex.ofReal).PosSemidef := by
  apply (realMatrix_complex_isHermitian hS.isHermitian).posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  change 0 ≤ (realMatrix_complex_isHermitian hS.isHermitian).eigenvalues i
  unfold IsHermitian.eigenvalues
  rw [realMatrix_complex_orderedEigenvalues]
  exact hS.eigenvalues_nonneg i

/-- The real lower bound transfers to the Hermitian order on complex matrices. -/
theorem realMatrix_complex_lower_bound {B : Matrix d d ℝ} {ℓ : ℝ} (hB : ℓ • 1 ≤ B) :
    (ℓ:ℂ) • 1 ≤ B.map Complex.ofReal := by
  apply Matrix.le_iff.mpr
  have h := posSemidef_complex_ofReal (Matrix.le_iff.mp hB)
  have id : (B-ℓ • 1).map Complex.ofReal = B.map Complex.ofReal - (ℓ:ℂ) • 1 := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rwa [id] at h

/-- The imaginary part of the pencil form controls the smallest singular value
throughout the upper half-plane. -/
theorem complexPencil_isUnit_and_norm_inv_le (B C : Matrix d d ℂ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hB : (ℓ:ℂ) • 1 ≤ B) (hC : C.IsHermitian) (z : ℂ) (hz : 0 < z.im) :
    IsUnit (z • B-C) ∧ ‖(z • B-C)⁻¹‖ ≤ 1/(ℓ*z.im) := by
  let A := z • B-C
  let L := toEuclideanCLM (n := d) (𝕜 := ℂ)
  have hBH : B.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp
    ((Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hℓ.le)).nonneg.trans hB)).isHermitian
  have coercive (u : EuclideanSpace ℂ d) : (ℓ*z.im)*‖u‖ ≤ ‖L A u‖ := by
    by_cases hu : u = 0
    · simp [hu]
    have hnu := norm_pos_iff.mpr hu
    let q := fun M : Matrix d d ℂ ↦ star (ofLp u) ⬝ᵥ (M *ᵥ ofLp u)
    have self : star (ofLp u) ⬝ᵥ ofLp u = ((‖u‖^2 : ℝ):ℂ) := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
        Complex.ofReal_pow]
      rfl
    have hl := (Matrix.le_iff.mp hB).re_dotProduct_nonneg (ofLp u)
    change 0 ≤ (star (ofLp u) ⬝ᵥ ((B-(ℓ:ℂ) • 1) *ᵥ ofLp u)).re at hl
    simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      self, ← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re, sub_nonneg] at hl
    have him : (q A).im = z.im*(q B).re := by
      have hbi : (q B).im = 0 := hBH.im_star_dotProduct_mulVec_self _
      have hci : (q C).im = 0 := hC.im_star_dotProduct_mulVec_self _
      change (star (ofLp u) ⬝ᵥ ((z • B-C) *ᵥ ofLp u)).im = _
      simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      change (z*q B-q C).im = _
      simp [Complex.mul_im, hbi, hci]
    have hi : q A = inner ℂ u (L A u) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      exact dotProduct_comm _ _
    apply le_of_mul_le_mul_right _ hnu
    calc (ℓ*z.im)*‖u‖*‖u‖ = z.im*(ℓ*‖u‖^2) := by ring
         _ ≤ z.im*(q B).re := mul_le_mul_of_nonneg_left hl hz.le
         _ = (q A).im := him.symm
         _ ≤ ‖q A‖ := Complex.im_le_norm _
         _ ≤ ‖L A u‖*‖u‖ := by rw [hi, mul_comm]; exact norm_inner_le_norm _ _
  have hu : IsUnit A := by
    apply mulVec_injective_iff_isUnit.mp
    intro v w hv
    have hzero : A *ᵥ (v-w) = 0 := by rw [mulVec_sub, hv, sub_self]
    have hb := coercive (toLp 2 (v-w))
    simp only [L, toEuclideanCLM_toLp, hzero, toLp_zero, norm_zero] at hb
    have hz' := nonpos_of_mul_nonpos_right hb (mul_pos hℓ hz)
    exact sub_eq_zero.mp (congrArg ofLp (norm_eq_zero.mp (le_antisymm hz' (norm_nonneg _))))
  refine ⟨hu, ?_⟩
  change ‖L A⁻¹‖ ≤ _
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  have hprod := congrArg (fun M ↦ L M u) (mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hu))
  change L (A*A⁻¹) u = L 1 u at hprod
  simp only [map_mul, map_one, mul_apply_eq_comp, one_apply_eq_self] at hprod
  have hb := coercive (L A⁻¹ u)
  rw [hprod] at hb
  calc ‖L A⁻¹ u‖ ≤ ‖u‖/(ℓ*z.im) := (le_div_iff₀ (mul_pos hℓ hz)).mpr (by linarith only [hb])
       _ = _ := by ring

/-- The resolvent estimate for the complexification of a real ridge pencil. -/
theorem realPencil_complex_isUnit_and_norm_inv_le (B C : Matrix d d ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hB : ℓ • 1 ≤ B) (hC : C.IsHermitian) (z : ℂ) (hz : 0 < z.im) :
    let A := z • B.map Complex.ofReal - C.map Complex.ofReal
    IsUnit A ∧ ‖A⁻¹‖ ≤ 1/(ℓ*z.im) :=
  complexPencil_isUnit_and_norm_inv_le _ _ hℓ (realMatrix_complex_lower_bound hB)
    (realMatrix_complex_isHermitian hC) z hz

end Papers.arxiv_2612_50207
