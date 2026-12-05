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

public import Papers.fourier_ten_percent.RandomColorCalibratedBatch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Calibrated Schur elimination for the scalar exterior branch of the
identical-selector two-projection model. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierScalarRevealSchur
open Finset Matrix RandomHermitianBorder RandomHermitianGap RandomColorBarrier
  RandomColorCalibratedBatch
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

/-- The scalar multiple of the identity on the two Boolean coordinates. -/
@[expose] def scalarBlock (a : ℝ) : Matrix Bool Bool ℂ := (a:ℂ) • 1

theorem scalar_hermitian (a : ℝ) : (scalarBlock a).IsHermitian := by
  unfold scalarBlock IsHermitian
  simp [conjTranspose_smul]

private theorem scalar_diagonal (a : ℝ) : scalarBlock a = realDiag (fun _ : Bool => a) := by
  ext i j
  by_cases h : i=j <;> simp [scalarBlock, realDiag, h]

/-- The inverse data for a nonzero scalar block. -/
@[instance_reducible] def scalar_invertible (a : ℝ) (ha : a ≠ 0) : Invertible (scalarBlock a) where
  invOf := scalarBlock a⁻¹
  invOf_mul_self := by
    rw [scalar_diagonal,scalar_diagonal]
    ext i j
    by_cases h : i=j <;> simp [h, realDiag, Matrix.one_apply, ha]
  mul_invOf_self := by
    rw [scalar_diagonal,scalar_diagonal]
    ext i j
    by_cases h : i=j <;> simp [h, realDiag, Matrix.one_apply, ha]

theorem scalar_inverse (a : ℝ) (ha : a ≠ 0) : (scalarBlock a)⁻¹ = scalarBlock a⁻¹ := by
  let := scalar_invertible a ha
  exact (Matrix.invOf_eq_nonsing_inv (scalarBlock a)).symm

theorem scalar_eigenvalue (a : ℝ) (i : Bool) : (scalar_hermitian a).eigenvalues i=a := by
  let h := scalar_hermitian a
  let U := (h.eigenvectorUnitary : Matrix Bool Bool ℂ)
  have unit : Uᴴ*U=1 := Unitary.star_mul_self_of_mem h.eigenvectorUnitary.2
  have sp : Uᴴ*scalarBlock a*U = diagonal (fun i => (h.eigenvalues i:ℂ)) := by
    simpa only [U, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using
      h.conjStarAlgAut_star_eigenvectorUnitary
  change Uᴴ * ((a:ℂ) • (1:Matrix Bool Bool ℂ)) * U = _ at sp
  rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,unit] at sp
  have entry := congrFun (congrFun sp i) i
  exact_mod_cast (by simpa using entry.symm : (h.eigenvalues i:ℂ) = (a:ℂ))

/-- The two scalar pivots have identical inertia if the reciprocal update
denominator is positive. All four sign choices across two basis columns are covered. -/
theorem zero_cost (δ m : ℝ) (hd : δ ≠ 0) (denom : 0 < 1 - m * δ) :
    npos (scalar_hermitian (m-δ⁻¹))=npos (scalar_hermitian (-δ⁻¹)) := by
  have eqn : m-δ⁻¹=(-δ⁻¹)*(1-m*δ) := by field_simp; ring
  unfold npos
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro i
  simp only [scalar_eigenvalue,eqn,mul_pos_iff_of_pos_right denom]

variable {I C W K : Type*} [Fintype I] [Fintype C] [Fintype W] [Fintype K]
variable [DecidableEq I] [DecidableEq C] [DecidableEq W] [DecidableEq K]

/-- One common-shift sparse update on a unitary window chart. The only random
matrix inequalities are compression calibration, capture and signed drift.
The exterior positivity condition forces every site correction to vanish. -/
theorem upper_step {A A' : Matrix I I ℂ} (hA : A.IsHermitian) (hA' : A'.IsHermitian)
    (E : Matrix I (Bool × K) ℂ) (δ : K → ℝ) (m : ℝ)
    (nonzero : ∀ i, δ i ≠ 0) (positive : ∀ i, 0 < 1 - m * δ i)
    (update : A' = A + E * blockDiagonal (fun i => scalarBlock (δ i)) * Eᴴ)
    (Q : Matrix I (C ⊕ W) ℂ) (left : Q * Qᴴ = 1) (right : Qᴴ * Q = 1)
    (O : Matrix C C ℂ) (B : Matrix W W ℂ) [Invertible O]
    (hO : O.IsHermitian) (hB : B.IsHermitian)
    (basis : Qᴴ * A * Q = direct O B)
    (G : Matrix C (Bool × K) ℂ) (F : Matrix W (Bool × K) ℂ)
    (columns : Qᴴ * E = stack G F) {u L η b : ℝ}
    (calibration : ‖auxiliarySchur O G (blockDiagonal (fun i => scalarBlock (-(δ i)⁻¹))) -
      blockDiagonal (fun i => scalarBlock (m - (δ i)⁻¹))‖ ≤ u)
    (refInverse : ‖blockDiagonal (fun i => scalarBlock (m - (δ i)⁻¹)⁻¹)‖ ≤ L)
    (small : u * L < 1)
    (drift : ‖∑ k, (F.submatrix id (fun i => (i, k))) * scalarBlock (m - (δ k)⁻¹)⁻¹ *
      (F.submatrix id (fun i => (i, k)))ᴴ‖ ≤ η)
    (budget : ‖F‖ ^ 2 * ((L / (1 - u * L)) * u * L) + η ≤ b)
    (gaps : ∀ i, u < |m - (δ i)⁻¹|) (outside : ∀ i, b < |hO.eigenvalues i|) :
    npos hA' ≤ npos (shift_hermitian hA b) := by
  let T i := scalarBlock (-(δ i)⁻¹)
  let V i := scalarBlock (m-(δ i)⁻¹)
  have hn (i : K) : m-(δ i)⁻¹≠0 := by
    intro e
    have he := sub_eq_zero.mp e
    have bad := positive i
    rw [he,inv_mul_cancel₀ (nonzero i),sub_self] at bad
    exact lt_irrefl _ bad
  let (i : K) : Invertible (T i) := scalar_invertible _ (neg_ne_zero.mpr (inv_ne_zero (nonzero i)))
  let (i : K) : Invertible (V i) := scalar_invertible _ (hn i)
  have hT (i : K) : (T i).IsHermitian := scalar_hermitian _
  have hV (i : K) : (V i).IsHermitian := scalar_hermitian _
  have hg (i : K) (j : Bool) : u < |(hV i).eigenvalues j| := by
    rw [show (hV i).eigenvalues j = m-(δ i)⁻¹ from scalar_eigenvalue _ _]
    exact gaps i
  have vi (i : K) : (V i)⁻¹ = scalarBlock ((m-(δ i)⁻¹)⁻¹) := scalar_inverse _ (hn i)
  have href : ‖blockDiagonal (fun i => (V i)⁻¹)‖ ≤ L := by simpa only [vi] using refInverse
  have hdrift : ‖∑ k,(F.submatrix id (fun i => (i,k)))*(V k)⁻¹*
      (F.submatrix id (fun i => (i,k)))ᴴ‖ ≤ η := by simpa only [vi] using drift
  have bounds := calibrated_colored_batch O B T V G F hO hB hT hV calibration
    href small hdrift budget hg outside
  have reference (i : K) : (T i)⁻¹ = -scalarBlock (δ i) := by
    rw [show (T i)⁻¹=scalarBlock (-(δ i)⁻¹)⁻¹ from scalar_inverse _
        (neg_ne_zero.mpr (inv_ne_zero (nonzero i)))]
    simp [scalarBlock]
  have pivot : (blockDiagonal T)⁻¹ = -blockDiagonal (fun i => scalarBlock (δ i)) := by
    rw [diagonal_inverse]
    simp_rw [reference]
    exact blockDiagonal_neg _
  have xy : Qᴴ*A'*Q = direct O B-stack G F*(blockDiagonal T)⁻¹*(stack G F)ᴴ := by
    rw [update,Matrix.mul_add,Matrix.add_mul,basis,pivot,←columns,conjTranspose_mul,
        conjTranspose_conjTranspose]
    simp only [Matrix.mul_neg,Matrix.neg_mul,sub_neg_eq_add,Matrix.mul_assoc]
  have hnew := schur_right_hermitian (direct O B) (stack G F) (blockDiagonal T)
    (direct_hermitian hO hB) (blocks_hermitian hT)
  have nnew := npos_congruent hA' hnew ⟨Q,Qᴴ,left,right,xy.symm⟩
  have oldcongr := unitary_chart_shift A Q left right b
  rw [basis] at oldcongr
  have nold := npos_congruent (shift_hermitian hA b)
      (shift_hermitian (direct_hermitian hO hB) b) oldcongr
  have cost (i : K) : (npos (hV i):ℤ) - npos (hT i)=0 := by
    exact sub_eq_zero.mpr (congrArg (fun x : ℕ => (x:ℤ))
        (zero_cost (δ i) m (nonzero i) (positive i)))
  have top := bounds.2
  simp only [cost,sum_const_zero,add_zero] at top
  omega

end FourierScalarRevealSchur

end

end Papers.fourier_ten_percent
