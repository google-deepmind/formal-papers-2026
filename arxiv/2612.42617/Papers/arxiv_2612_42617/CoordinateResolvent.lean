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

public import Papers.arxiv_2612_42617.BulkWindowMass

/-!
# The leave-one-column resolvent identity

Removing the distinguished column from the companion Gram matrix expresses a
diagonal entry of the full sample Gram resolvent in terms of one quadratic
form. The identity is deterministic and retains the sample normalization.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

variable {n p : ℕ} {𝕜 : Type*} [Field 𝕜]

/-- The totalized inverse is Borel measurable, including at singular matrices. -/
theorem measurable_matrixInverse {𝕜 : Type*} [RCLike 𝕜] :
    Measurable (fun A : Matrix (Fin p) (Fin p) 𝕜 => A⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable

/-- Scaled companion Gram matrix omitting column i, expressed only in the
remaining columns. The real design can be included into the complex field. -/
def leaveOneCompanion (X : Matrix (Fin n) (Fin p) 𝕜) (t : 𝕜) (i : Fin p) :
    Matrix (Fin n) (Fin n) 𝕜 :=
  t • ∑ j ∈ Finset.univ.erase i, vecMulVec (X.col j) (X.col j)

theorem leaveOneCompanion_eq_sub_column (X : Matrix (Fin n) (Fin p) 𝕜) (t : 𝕜) (i : Fin p) :
    leaveOneCompanion X t i = t • (X * Xᵀ - vecMulVec (X.col i) (X.col i)) := by
  have hall : ∑ j, vecMulVec (X.col j) (X.col j) = X * Xᵀ := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.mul_apply, vecMulVec_apply, transpose_apply]
    rfl
  unfold leaveOneCompanion
  congr 1
  apply eq_sub_iff_add_eq.mpr
  rw [Finset.sum_erase_add _ _ (Finset.mem_univ i), hall]

/-- The exact diagonal resolvent identity at every parameter for which the
two shifted Gram matrices are invertible. No separate scalar denominator
assumption is needed. -/
theorem coordinateResolvent_eq_leaveOne {X : Matrix (Fin n) (Fin p) 𝕜} (t z : 𝕜) (i : Fin p)
    (hA : IsUnit (t • (Xᵀ * X) - z • 1))
    (hC : IsUnit (leaveOneCompanion X t i - z • 1)) :
    (t • (Xᵀ * X) - z • 1 : Matrix (Fin p) (Fin p) 𝕜)⁻¹ i i =
      -1 / (z * (1 + t * (X.col i ⬝ᵥ ((leaveOneCompanion X t i - z • 1)⁻¹ *ᵥ X.col i)))) := by
  let A := t • (Xᵀ * X) - z • 1
  let C := leaveOneCompanion X t i - z • 1
  let x := X.col i
  let r := C⁻¹ *ᵥ x
  let e : Fin p → 𝕜 := Pi.single i 1
  let d := 1 + t * (x ⬝ᵥ r)
  let v := t • (Xᵀ *ᵥ r) - d • e
  have hCr : C *ᵥ r = x := by
    simp only [r, mulVec_mulVec, Matrix.mul_nonsing_inv C
      ((Matrix.isUnit_iff_isUnit_det C).mp hC), one_mulVec]
  have hXv : X *ᵥ v = z • r := by
    have h := hCr
    change (leaveOneCompanion X t i - z • 1) *ᵥ r = x at h
    rw [leaveOneCompanion_eq_sub_column] at h
    simp only [sub_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec, ← mulVec_mulVec] at h
    ext k
    have hk := congrFun h k
    have he : X *ᵥ e = x := mulVec_single_one _ _
    simp only [v, mulVec_sub, mulVec_smul, he, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, d] at hk ⊢
    change t * ((X *ᵥ (Xᵀ *ᵥ r)) k - x k * (x ⬝ᵥ r)) - z * r k = x k at hk
    linear_combination hk
  have hAv : A *ᵥ v = (z*d) • e := by
    simp only [A, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, hXv, mulVec_smul]
    ext k
    simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hv : v = (z*d) • (A⁻¹ *ᵥ e) := by
    have h := congrArg (fun y => A⁻¹ *ᵥ y) hAv
    simpa only [mulVec_mulVec, Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
      one_mulVec, mulVec_smul] using h
  have hi := congrFun hv i
  have hquad : (Xᵀ *ᵥ r) i = x ⬝ᵥ r := rfl
  simp only [v, e, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hquad, Pi.single_eq_same,
    mul_one, mulVec_single_one, col_apply] at hi
  have hprod : A⁻¹ i i * (z * d) = -1 := by dsimp [d] at hi ⊢; linear_combination -hi
  have hden : z * d ≠ 0 := by intro h; simp [h] at hprod
  change A⁻¹ i i = -1 / (z * d)
  exact (eq_div_iff hden).mpr hprod

/-- The real companion is positive semidefinite for every realized design. -/
theorem leaveOneCompanion_posSemidef (X : Matrix (Fin n) (Fin p) ℝ) {t : ℝ}
    (ht : 0 ≤ t) (i : Fin p) : (leaveOneCompanion X t i).PosSemidef := by
  apply PosSemidef.smul _ ht
  apply posSemidef_sum
  intro j _
  simpa only [star_trivial] using posSemidef_vecMulVec_self_star (X.col j)

private theorem isUnit_shift_of_psd {A : Covariance p} (hA : A.PosSemidef) (z : ℂ)
    (hz : z.im ≠ 0 ∨ z = -1) : IsUnit (A.map Complex.ofReal - z • 1) := by
  rcases hz with h | rfl
  · have hH := hA.isHermitian.map Complex.ofReal (by intro x; simp)
    have hn : z ∉ spectrum ℂ (A.map Complex.ofReal) :=
      fun hz' => h (hH.isSelfAdjoint.im_eq_zero_of_mem_spectrum hz')
    simpa only [Algebra.algebraMap_eq_smul_one, neg_sub] using (spectrum.notMem_iff.mp hn).neg
  · let F : Covariance p →+* Matrix (Fin p) (Fin p) ℂ := Complex.ofRealHom.mapMatrix
    have h := (regularizedPopulation_posDef hA (r := 1) (by norm_num)).isUnit.map F
    have he : F A = A.map Complex.ofReal := rfl
    simpa only [regularizedPopulation, one_smul, map_add, he, map_one,
      neg_smul, sub_neg_eq_add] using h

private theorem complex_leaveOneCompanion (X : Matrix (Fin n) (Fin p) ℝ) (t : ℝ) (i : Fin p) :
    leaveOneCompanion (X.map Complex.ofReal) (t : ℂ) i =
      (leaveOneCompanion X t i).map Complex.ofReal := by
  ext a b
  simp [leaveOneCompanion, Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply, Matrix.col_apply]

/-- The manuscript's qᵢ, evaluated at an arbitrary real test column v. The
companion in this quadratic form depends only on columns other than i. -/
noncomputable def leaveOneQuadratic (X : Design n p) (i : Fin p) (v : Fin n → ℝ) (z : ℂ) : ℂ :=
  let C := leaveOneCompanion (designMatrix X) (n : ℝ)⁻¹ i
  let w := fun k => (v k : ℂ)
  (n : ℂ)⁻¹ * (w ⬝ᵥ ((C.map Complex.ofReal - z • 1)⁻¹ *ᵥ w))

/-- The leave-one-column identity for the real sample covariance, including
all nonreal parameters and the negative real parameter −1. -/
theorem sample_coordinateResolvent_eq_leaveOne (X : Design n p) (i : Fin p) (z : ℂ)
    (hz : z.im ≠ 0 ∨ z = -1) :
    (((sampleCovariance X).map Complex.ofReal - z • 1)⁻¹ i i) =
      -1 / (z * (1 + leaveOneQuadratic X i ((designMatrix X).col i) z)) := by
  let Y := (designMatrix X).map Complex.ofReal
  let C := leaveOneCompanion (designMatrix X) (n : ℝ)⁻¹ i
  have hgram : (n : ℂ)⁻¹ • (Yᵀ * Y) = (sampleCovariance X).map Complex.ofReal := by
    ext j k
    simp [Y, sampleCovariance, Matrix.smul_apply, Matrix.mul_apply]
  have hcomp : leaveOneCompanion Y (n : ℂ)⁻¹ i = C.map Complex.ofReal := by
    simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using
      complex_leaveOneCompanion (designMatrix X) (n : ℝ)⁻¹ i
  have hA := isUnit_shift_of_psd (sampleCovariance_posSemidef X) z hz
  have hC := isUnit_shift_of_psd (leaveOneCompanion_posSemidef (designMatrix X)
    (by positivity : 0 ≤ (n : ℝ)⁻¹) i) z hz
  rw [← hgram] at hA
  change IsUnit (C.map Complex.ofReal - z • 1) at hC
  rw [← hcomp] at hC
  have h := coordinateResolvent_eq_leaveOne (X := Y) (n : ℂ)⁻¹ z i hA hC
  rw [hgram, hcomp] at h
  exact h

private theorem weighted_resolvent_fraction {γ : 𝕜} (hγ : γ ≠ 0) (z q : 𝕜) :
    γ * (-1 / (z * (1 + γ * q))) = -1 / (z * (q + γ⁻¹)) := by
  rw [show 1 + γ * q = γ * (q + γ⁻¹) by rw [mul_add, mul_inv_cancel₀ hγ, add_comm]]
  calc γ * (-1 / (z * (γ * (q + γ⁻¹)))) =
         (γ * γ⁻¹) * (-1 / (z * (q + γ⁻¹))) := by
           simp only [div_eq_mul_inv, _root_.mul_inv_rev]; ring
       _ = _ := by
         rw [mul_inv_cancel₀ hγ, one_mul]
theorem leaveOneQuadratic_smul (X : Design n p) (i : Fin p) (v : Fin n → ℝ) (z : ℂ) (c : ℝ) :
    leaveOneQuadratic X i (c • v) z = (c : ℂ)^2 * leaveOneQuadratic X i v z := by
  have hw : (fun k => (((c • v) k : ℝ) : ℂ)) = (c : ℂ) • (fun k => (v k : ℂ)) := by
    ext k
    simp [Pi.smul_apply, smul_eq_mul]
  simp only [leaveOneQuadratic, hw, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- The unweighted diagonal entry in equation `schur_identity_new`, with
the population scale γ made explicit inside the denominator. -/
theorem sample_coordinateResolvent_eq_scaled_leaveOne (X : Design n p) (i : Fin p) (v : Fin n → ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) (hcol : (designMatrix X).col i = Real.sqrt γ • v)
    (z : ℂ) (hz : z.im ≠ 0 ∨ z = -1) :
    (((sampleCovariance X).map Complex.ofReal - z • 1)⁻¹ i i) =
      -1 / (z * (1 + (γ : ℂ) * leaveOneQuadratic X i v z)) := by
  rw [sample_coordinateResolvent_eq_leaveOne X i z hz, hcol, leaveOneQuadratic_smul,
    ← Complex.ofReal_pow, Real.sq_sqrt hγ]

/-- the paper's weighted Schur identity. X is the rescaled design; its distinguished
column is √γ times v. This statement can be applied before conditioning on
the remaining columns. -/
theorem weighted_sample_coordinateResolvent (X : Design n p) (i : Fin p) (v : Fin n → ℝ)
    {γ : ℝ} (hγ : 0 < γ) (hcol : (designMatrix X).col i = Real.sqrt γ • v)
    (z : ℂ) (hz : z.im ≠ 0 ∨ z = -1) :
    (γ : ℂ) * (((sampleCovariance X).map Complex.ofReal - z • 1)⁻¹ i i) =
      -1 / (z * (leaveOneQuadratic X i v z + (γ : ℂ)⁻¹)) := by
  rw [sample_coordinateResolvent_eq_scaled_leaveOne X i v hγ.le hcol z hz]
  exact weighted_resolvent_fraction
    (by exact_mod_cast hγ.ne') _ _
/-- Real negative-parameter identity for the inverse used in the window
transfer, with the same standardized column and the same normalization. -/
theorem weighted_sample_negativeResolvent (X : Design n p) (i : Fin p) (v : Fin n → ℝ)
    {γ : ℝ} (hγ : 0 < γ) (hcol : (designMatrix X).col i = Real.sqrt γ • v) :
    let C := leaveOneCompanion (designMatrix X) (n : ℝ)⁻¹ i
    let q := (n : ℝ)⁻¹ * (v ⬝ᵥ ((C+1)⁻¹ *ᵥ v))
    γ * (sampleCovariance X + 1)⁻¹ i i = 1 / (q + γ⁻¹) := by
  intro C q
  have hA := (regularizedPopulation_posDef (sampleCovariance_posSemidef X) (r :=
    1) (by norm_num)).isUnit
  have hC := (regularizedPopulation_posDef (leaveOneCompanion_posSemidef (designMatrix X)
    (by positivity : 0 ≤ (n : ℝ)⁻¹) i) (r := 1) (by norm_num)).isUnit
  have hs := coordinateResolvent_eq_leaveOne (X := designMatrix X) (n : ℝ)⁻¹ (-1) i
    (by simpa [regularizedPopulation, sampleCovariance] using hA)
    (by simpa [regularizedPopulation] using hC)
  change γ * (sampleCovariance X + 1)⁻¹ i i = _
  have hraw : (sampleCovariance X + 1)⁻¹ i i = -1 / ((-1) * (1 + γ * q)) := by
    simp only [neg_smul, one_smul, sub_neg_eq_add, hcol, mulVec_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul] at hs
    have hb : (n : ℝ)⁻¹ * (Real.sqrt γ * (Real.sqrt γ * (v ⬝ᵥ ((C+1)⁻¹ *ᵥ v)))) = γ * q := by
      calc _ = (Real.sqrt γ)^2 * q := by dsimp only [q]; ring
           _ = _ := by rw [Real.sq_sqrt hγ.le]
    rw [← hb]
    exact hs
  rw [hraw, weighted_resolvent_fraction hγ.ne', neg_one_mul, neg_div_neg_eq]

end Papers.arxiv_2612_42617
