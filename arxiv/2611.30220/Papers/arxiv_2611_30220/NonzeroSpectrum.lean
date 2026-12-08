/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Papers.arxiv_2611_30220.BinaryPureHelstrom
public import Papers.arxiv_2611_30220.UniformErrorEndpoint
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Papers.arxiv_2611_30220.DensityDeterminant

/-! Nonzero eigenvalues counted with algebraic multiplicity, and their
relation to the determinant integral defining subentropy. -/
public section
noncomputable section
open Matrix Polynomial MeasureTheory
open scoped BigOperators
namespace Papers.arxiv_2611_30220.BinarySpectra
open Representations
open DeterminantComparison

variable {D K : Type*} [Fintype D] [DecidableEq D] [Fintype K] [DecidableEq K]

/-- The nonzero roots of the characteristic polynomial, counted with multiplicity. -/
@[expose] def nonzeroSpectrum (A : Matrix D D ℂ) : Multiset ℂ :=
  A.charpoly.roots.filter (· ≠ 0)

private theorem filter_zero_copies (n : ℕ) :
    (n • ({0} : Multiset ℂ)).filter (· ≠ 0) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [succ_nsmul,Multiset.filter_add,ih]

/-- Rectangular products in either order have the same nonzero eigenvalues,
including their multiplicities. -/
theorem nonzeroSpectrum_mul_comm (A : Matrix D K ℂ) (B : Matrix K D ℂ) :
    nonzeroSpectrum (A * B) = nonzeroSpectrum (B * A) := by
  have h := congrArg (fun f : ℂ[X] => f.roots.filter (· ≠ 0)) (Matrix.charpoly_mul_comm' A B)
  simpa only [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
    (Matrix.charpoly_monic _).ne_zero),Polynomial.roots_X_pow,Multiset.filter_add,
    filter_zero_copies,zero_add,nonzeroSpectrum] using h

private theorem prod_filter_zero (r : Multiset ℂ) (t : ℝ) :
    ((r.filter (· ≠ 0)).map (fun z => 1 + (t : ℂ) * z)).prod =
      (r.map (fun z => 1 + (t : ℂ) * z)).prod := by
  induction r using Multiset.induction with
  | empty => simp
  | cons a r ih =>
    by_cases ha : a = 0
    · subst a; simp [ih]
    · simp [ha,ih]

theorem shifted_det_nonzeroSpectrum {A : Matrix D D ℂ} (hA : A.IsHermitian) (t : ℝ) :
    (1 + t • A).det = ((nonzeroSpectrum A).map (fun z => 1 + (t : ℂ) * z)).prod := by
  rw [nonzeroSpectrum,prod_filter_zero,hA.roots_charpoly_eq_eigenvalues,
    Multiset.map_map,det_spectral hA]
  change (∏ i, ((1+t*hA.eigenvalues i : ℝ):ℂ)) = ∏ i, (1+(t:ℂ)*(hA.eigenvalues i:ℂ))
  push_cast
  rfl

theorem subentropy_eq_of_nonzeroSpectrum {A : Matrix D D ℂ} {B : Matrix K K ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : nonzeroSpectrum A = nonzeroSpectrum B) :
    matrixSubentropy A = matrixSubentropy B := by
  unfold matrixSubentropy
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by
    simp only [subentropyKernel,shifted_det_nonzeroSpectrum hA,shifted_det_nonzeroSpectrum hB,h]

/-- The two spectral values of a binary diagonal matrix; a zero value is
omitted, while a repeated nonzero value retains both copies. -/
theorem diagonal_pair_spectrum (a b : ℝ) :
    nonzeroSpectrum (diagonal ![(a : ℂ), (b : ℂ)]) =
      (({(a : ℂ), (b : ℂ)} : Multiset ℂ).filter (· ≠ 0)) := by
  unfold nonzeroSpectrum
  rw [Matrix.charpoly_diagonal,Fin.prod_univ_two]
  simp [Polynomial.roots_mul,Polynomial.X_sub_C_ne_zero]

end Papers.arxiv_2611_30220.BinarySpectra
