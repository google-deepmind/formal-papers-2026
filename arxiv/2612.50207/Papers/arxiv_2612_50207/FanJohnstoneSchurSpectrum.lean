/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FanJohnstoneSchurMatrix
public import Papers.arxiv_2612_50207.FanJohnstoneWeightCharpoly
public import Papers.arxiv_2612_50207.FiniteEdgeBranch
import Mathlib.Tactic

/-! # Spectra of the signed sample covariance weights -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix Polynomial
open scoped MatrixOrder

private theorem fullHatWeight_charpoly {n q : ℕ} (hn : 0<n) (Y : Matrix (Fin n) (Fin q) ℝ)
    (y t : ℝ) (hy : 0<y) :
    (t • 1 - t⁻¹ • ridgeHatMatrix n Y y).charpoly =
      (diagonal (finiteSchurWeights (ridgeHatSpectrum hn y hy Y) t)).charpoly := by
  have h := (Matrix.nonneg_iff_posSemidef.mp (ridgeHatMatrix_nonneg_le_one n Y hn hy).1).isHermitian
  have hw : finiteSchurWeights (ridgeHatSpectrum hn y hy Y) t = fun j ↦ t-t⁻¹*h.eigenvalues j := by
    funext j
    change t-h.eigenvalues j/t = _
    rw [div_eq_inv_mul]
  rw [hw]
  exact hermitian_affine_charpoly h t t⁻¹

/-- With known means, the signed weights are exactly t−hⱼ/t, with multiplicities. -/
theorem fanJohnstoneSchurWeight_known_charpoly {n q : ℕ} (hn : 0<n)
    (Y : Matrix (Fin n) (Fin q) ℝ) (y t : ℝ) (hy : 0<y) :
    (fanJohnstoneSchurWeight n false Y y t).charpoly =
      (diagonal (finiteSchurWeights (ridgeHatSpectrum hn y hy Y) t)).charpoly := by
  simpa [fanJohnstoneSchurWeight,schurObservationProjection] using fullHatWeight_charpoly hn Y y t hy

private theorem embedded_hat {m q : ℕ} (n : ℕ) (O : Matrix (Fin (m+1)) (Fin m) ℝ)
    (hO : Oᵀ*O=1) (Z : Matrix (Fin m) (Fin q) ℝ) (y : ℝ) :
    ridgeHatMatrix n (O*Z) y = O*ridgeHatMatrix n Z y*Oᵀ := by
  simp only [ridgeHatMatrix,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Oᵀ O,hO,Matrix.one_mul]

/-- Exactly one t weight disappears under sample centering. Any index of a zero
hat eigenvalue can represent this change, even if that eigenvalue is repeated. -/
theorem fanJohnstoneSchurWeight_centered_charpoly {n q : ℕ} (hn : 0<n)
    (Y : Matrix (Fin n) (Fin q) ℝ) (y t : ℝ) (hy : 0<y) (ht : 0<t) (j : Fin n)
    (hj : ridgeHatSpectrum hn y hy (sampleCenter n * Y) j = 0) :
    (fanJohnstoneSchurWeight n true Y y t).charpoly =
      (diagonal (finiteSchurWeights
        (Function.update (ridgeHatSpectrum hn y hy (sampleCenter n * Y)) j (t^2)) t)).charpoly := by
  classical
  cases n with
  | zero => omega
  | succ m =>
    let P := sampleCenter (m+1)
    let h := ridgeHatSpectrum hn y hy (P*Y)
    let r := finiteSchurWeights h t
    have hj' : h j = 0 := hj
    have hrj : r j = t := by simp [r,finiteSchurWeights,hj']
    have hupdate : finiteSchurWeights (Function.update h j (t^2)) t = Function.update r j 0 := by
      funext i
      by_cases hi : i=j
      · subst i
        simp only [finiteSchurWeights,Function.update_self]
        rw [sq,mul_div_cancel_right₀ _ ht.ne',sub_self]
      · simp only [r,finiteSchurWeights,Function.update_of_ne hi]
    change (fanJohnstoneSchurWeight (m+1) true Y y t).charpoly =
      (diagonal (finiteSchurWeights (Function.update h j (t^2)) t)).charpoly
    rw [hupdate]
    obtain ⟨O,hO⟩ := exists_centeringContrast m
    let Z := Oᵀ * Y
    let K := (-t⁻¹) • ridgeHatMatrix (m+1) Z y
    have hP : P = O*Oᵀ := hO.2.symm
    have hY : P*Y = O*Z := by rw [hP,Matrix.mul_assoc]
    have hmid : t • 1 - t⁻¹ • ridgeHatMatrix (m+1) (P*Y) y = t • 1 + O*K*Oᵀ := by
      rw [hY,embedded_hat _ O hO.1]
      simp only [K,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_neg,Matrix.neg_mul,neg_smul,sub_eq_add_neg]
    have hbig : (t • 1+O*K*Oᵀ).charpoly = (diagonal r).charpoly := by
      rw [← hmid]
      exact fullHatWeight_charpoly hn (P*Y) y t hy
    have hsmall : fanJohnstoneSchurWeight (m+1) true Y y t = O*(t • 1+K)*Oᵀ := by
      change P*(t • 1 - t⁻¹ • ridgeHatMatrix (m+1) (P*Y) y)*P = _
      rw [hmid,hP]
      simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
        Matrix.one_mul,Matrix.mul_assoc,← Matrix.mul_assoc Oᵀ O,hO.1]
    apply mul_right_cancel₀ (X_sub_C_ne_zero t)
    rw [hsmall,contrast_shift_charpoly O hO.1 K t,hbig]
    simpa only [hrj] using (diagonal_zero_update_charpoly r j).symm

end Papers.arxiv_2612_50207
