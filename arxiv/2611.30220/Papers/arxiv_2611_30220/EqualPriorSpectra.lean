/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Papers.arxiv_2611_30220.NonzeroSpectrum
public import Papers.arxiv_2611_30220.BinarySignalColumns

/-! Spectra of the classical record and the average signal state for two
equiprobable pure signals, in arbitrary finite ambient dimension. -/
public section
noncomputable section
open Matrix Polynomial
open scoped BigOperators
namespace Papers.arxiv_2611_30220.BinarySpectra
open Papers.arxiv_2611_30220.Helstrom
open Papers.arxiv_2611_30220.Pinching
open Measurement
variable {D : Type*} [Fintype D] [DecidableEq D]

private theorem gram_charpoly (z : ℂ) :
    ((1 / 2 : ℂ) • !![1, z; star z, 1]).charpoly =
      (diagonal ![(((1 + ‖z‖) / 2 : ℝ) : ℂ), (((1 - ‖z‖) / 2 : ℝ) : ℂ)]).charpoly := by
  let G : Matrix (Fin 2) (Fin 2) ℂ := (1/2 : ℂ) • !![1,z; star z,1]
  let L : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(((1+‖z‖)/2:ℝ):ℂ),(((1-‖z‖)/2:ℝ):ℂ)]
  have hz : z * star z = (‖z‖:ℂ)^2 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  have ht : G.trace = L.trace := by
    simp only [trace, smul_of, one_div, RCLike.star_def, smul_cons, smul_eq_mul, mul_one,
      smul_empty, diag_apply, of_apply, cons_val', cons_val_fin_one, Fin.sum_univ_two,
      Fin.isValue, cons_val_zero, cons_val_one, Complex.ofReal_div, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_sub, diagonal_apply_eq, G, L]
    ring
  have hd : G.det = L.det := by
    change z * (starRingEnd ℂ) z = (‖z‖:ℂ)^2 at hz
    simp only [smul_of, one_div, RCLike.star_def, smul_cons, smul_eq_mul, mul_one, smul_empty,
      det_fin_two, Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
      cons_val_one, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_ofNat, Complex.ofReal_sub, det_diagonal, Fin.prod_univ_two, G, L]
    linear_combination - (1/4 : ℂ) * hz
  change G.charpoly = L.charpoly
  rw [Matrix.charpoly_fin_two,Matrix.charpoly_fin_two,ht,hd]

theorem two_column_spectrum (v w : D → ℂ) (hv : amplitude v v = 1) (hw : amplitude w w = 1) :
    let V := columns v w
    let s := ‖amplitude v w‖
    nonzeroSpectrum (((1/2 : ℂ) • V)*V.conjTranspose) =
      ({(((1+s)/2:ℝ):ℂ),(((1-s)/2:ℝ):ℂ)} : Multiset ℂ).filter (· ≠ 0) := by
  dsimp only
  rw [nonzeroSpectrum_mul_comm,Matrix.mul_smul,column_gram v w hv hw,
    ← diagonal_pair_spectrum]
  exact congrArg (fun f : ℂ[X] => f.roots.filter (· ≠ 0)) (gram_charpoly (amplitude v w))

/-- The joint state always has two eigenvalues 1/2. The average has the
two listed eigenvalues up to zeros; at unit overlap it has just one nonzero
eigenvalue, also when the signal space itself is one-dimensional. -/
theorem equal_prior_spectra (v w : D → ℂ) (hv : amplitude v v = 1) (hw : amplitude w w = 1) :
    let A := binaryBlocks (1/2) v w
    let s := ‖amplitude v w‖
    nonzeroSpectrum (jointState A) =
      {(1/2 : ℂ),1/2} ∧
    nonzeroSpectrum (∑ x, A x) =
      ({(((1+s)/2:ℝ):ℂ),(((1-s)/2:ℝ):ℂ)} : Multiset ℂ).filter (· ≠ 0) := by
  dsimp only
  constructor
  · rw [joint_factorization,two_column_spectrum _ _ (tagged_normalized 0 v hv)
      (tagged_normalized 1 w hw),tagged_orthogonal]
    norm_num
  · rw [average_factorization,two_column_spectrum _ _ hv hw]

end Papers.arxiv_2611_30220.BinarySpectra
