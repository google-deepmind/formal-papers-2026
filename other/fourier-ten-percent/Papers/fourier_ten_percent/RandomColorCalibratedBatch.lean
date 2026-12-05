/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.RandomColorBarrier
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Bound

/-! A calibrated colored batch from the centered reference compression. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace RandomColorCalibratedBatch
open Matrix Finset RandomColorBarrier RandomHermitianBorder RandomHermitianGap
open scoped Matrix Matrix.Norms.L2Operator

variable {I J K : Type*} [Fintype I] [DecidableEq I]

/-- A reference inverse and a quantitative calibration give genuine
invertibility of the observed auxiliary. -/
theorem isUnit_of_inverse_calibration (A B : Matrix I I ℂ) [Invertible B]
    {e L : ℝ} (close : ‖A - B‖ ≤ e) (bounded : ‖B⁻¹‖ ≤ L) (small : e * L < 1) : IsUnit A := by
  have close' : ‖B-A‖≤e := by simpa only [norm_sub_rev B A] using close
  have ht : ‖(B-A)*B⁻¹‖<1 := lt_of_le_of_lt ((l2_opNorm_mul _ _).trans
    (mul_le_mul close' bounded (norm_nonneg _) ((norm_nonneg _).trans close'))) small
  have eqn : (1-(B-A)*B⁻¹)*B=A := by
    rw [sub_mul,one_mul,Matrix.mul_assoc,Matrix.inv_mul_of_invertible,Matrix.mul_one]
    abel
  exact eqn ▸ (isUnit_one_sub_of_norm_lt_one ht).mul (isUnit_of_invertible B)

omit [DecidableEq I] in
/-- Compression against the block diagonal reference is exactly the sum over
the site columns, in the given realization of the colors. -/
theorem compression_is_site_sum [Fintype K] [DecidableEq K]
    (F : Matrix J (I × K) ℂ) (D : K → Matrix I I ℂ) :
    F*blockDiagonal D*Fᴴ =
      ∑ k,(F.submatrix id (fun i => (i,k)))*(D k)*(F.submatrix id (fun i => (i,k)))ᴴ := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply,
    Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq, Matrix.sum_apply]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]

/-- The separately calibrated inverses are the inverse of the entire
reference block for any actual choice of site colors. -/
@[instance_reducible] def diagonalInvertible [Fintype K] [DecidableEq K] (D : K → Matrix I I ℂ)
    [∀ k, Invertible (D k)] : Invertible (blockDiagonal D) where
  invOf := blockDiagonal (fun k => (D k)⁻¹)
  invOf_mul_self := by
    rw [←blockDiagonal_mul]
    simp only [Matrix.inv_mul_of_invertible, ← Pi.one_def, blockDiagonal_one]
  mul_invOf_self := by
    rw [←blockDiagonal_mul]
    simp only [Matrix.mul_inv_of_invertible, ← Pi.one_def, blockDiagonal_one]

theorem diagonal_inverse [Fintype K] [DecidableEq K] (D : K → Matrix I I ℂ)
    [∀ k, Invertible (D k)] : (blockDiagonal D)⁻¹=blockDiagonal (fun k => (D k)⁻¹) := by
  let := diagonalInvertible D
  exact Matrix.invOf_eq_nonsing_inv _ |>.symm

/-- The two measured batch errors control the real Schur complement. Here
the capture bound is on the actual sum of independently colored site terms. -/
theorem calibrated_colored_batch {C V Aux Site : Type*}
    [Fintype C] [Fintype V] [Fintype Aux] [Fintype Site]
    [DecidableEq C] [DecidableEq V] [DecidableEq Aux] [DecidableEq Site]
    (W : Matrix C C ℂ) (B : Matrix V V ℂ) (base updated : Site → Matrix Aux Aux ℂ)
    (G : Matrix C (Aux × Site) ℂ) (F : Matrix V (Aux × Site) ℂ)
    [Invertible W] [∀ i, Invertible (base i)] [∀ i, Invertible (updated i)]
    (hw : W.IsHermitian) (hb : B.IsHermitian)
    (baseH : ∀ i, (base i).IsHermitian) (newH : ∀ i, (updated i).IsHermitian)
    {e L η b : ℝ}
    (calibration : ‖auxiliarySchur W G (blockDiagonal base) - blockDiagonal updated‖ ≤ e)
    (refInverse : ‖blockDiagonal (fun k => (updated k)⁻¹)‖ ≤ L) (small : e * L < 1)
    (capture : ‖∑ k, (F.submatrix id (fun i => (i, k))) * (updated k)⁻¹ *
                     (F.submatrix id (fun i => (i, k)))ᴴ‖ ≤ η)
    (budget : ‖F‖ ^ 2 * ((L / (1 - e * L)) * e * L) + η ≤ b)
    (gaps : ∀ j i, e < |(newH j).eigenvalues i|) (outside : ∀ i, b < |hw.eigenvalues i|) :
    let hNew := schur_right_hermitian (direct W B) (stack G F) (blockDiagonal base)
      (direct_hermitian hw hb) (blocks_hermitian baseH)
    let cost := ∑ i,((npos (newH i):ℤ)-npos (baseH i))
    (npos (shift_hermitian (direct_hermitian hw hb) (-b)):ℤ)+cost ≤ npos hNew ∧
      (npos hNew:ℤ) ≤ npos (shift_hermitian (direct_hermitian hw hb) b)+cost := by
  let := diagonalInvertible base
  let := diagonalInvertible updated
  let R := auxiliarySchur W G (blockDiagonal base)
  let Y := blockDiagonal updated
  have inv : ‖Y⁻¹‖≤L := by simpa only [Y,diagonal_inverse] using refInverse
  let : Invertible R := (isUnit_of_inverse_calibration R Y calibration inv small).invertible
  have cap : ‖F*Y⁻¹*Fᴴ-0‖≤η := by
    simpa only [Y,diagonal_inverse,sub_zero,compression_is_site_sum] using capture
  have bound := deletion_drift F R Y 0 calibration inv small cap
  rw [sub_zero] at bound
  exact actual_colored_batch W B base updated G F hw hb baseH newH
    (bound.trans budget) calibration gaps outside

end RandomColorCalibratedBatch

end

end Papers.fourier_ten_percent
