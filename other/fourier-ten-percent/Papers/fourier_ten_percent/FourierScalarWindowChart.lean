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

public import Papers.fourier_ten_percent.RandomColorSpectralWindow

/-! Diagonal spectral charts for the exterior Schur test, in the actual
eigenbasis and with arbitrary observed frame columns. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierScalarWindowChart
open Matrix Finset RandomHermitianBorder RandomColorSpectralWindow
open scoped Matrix Matrix.Norms.L2Operator

variable {I K : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

/-- Indices with eigenvalue of absolute value greater than the window radius. -/
abbrev Outside (h : A.IsHermitian) (g : ℝ) := {i : I // ¬ |h.eigenvalues i| ≤ g}
/-- Indices with eigenvalue of absolute value at most the window radius. -/
abbrev Inside (h : A.IsHermitian) (g : ℝ) := {i : I // |h.eigenvalues i| ≤ g}
/-- Contiguous coordinates for the eigenvalues outside the window. -/
abbrev OutFin (h : A.IsHermitian) (g : ℝ) := Fin (Fintype.card (Outside h g))
/-- Contiguous coordinates for the eigenvalues inside the window. -/
abbrev InFin (h : A.IsHermitian) (g : ℝ) := Fin (Fintype.card (Inside h g))

/-- Identify the contiguous exterior coordinates with their original eigenvalue indices. -/
def outIndex (h : A.IsHermitian) (g : ℝ) := (Fintype.equivFin (Outside h g)).symm
/-- Identify the contiguous window coordinates with their original eigenvalue indices. -/
def inIndex (h : A.IsHermitian) (g : ℝ) := (Fintype.equivFin (Inside h g)).symm

/-- First the eigenvalues outside the window, then those inside. -/
def splitIndex (h : A.IsHermitian) (g : ℝ) : OutFin h g ⊕ InFin h g ≃ I :=
  ((Equiv.sumCongr (outIndex h g) (inIndex h g)).trans (Equiv.sumComm _ _)).trans
    (Equiv.sumCompl (fun i => |h.eigenvalues i| ≤ g))

/-- The eigenvector matrix with exterior columns followed by window columns. -/
def Q (h : A.IsHermitian) (g : ℝ) : Matrix I (OutFin h g ⊕ InFin h g) ℂ :=
  (h.eigenvectorUnitary : Matrix I I ℂ).submatrix id (splitIndex h g)

/-- The diagonal matrix of eigenvalues outside the window. -/
def O (h : A.IsHermitian) (g : ℝ) : Matrix (OutFin h g) (OutFin h g) ℂ :=
  realDiag (fun j => h.eigenvalues (outIndex h g j).val)

/-- The diagonal matrix of eigenvalues inside the window. -/
def W (h : A.IsHermitian) (g : ℝ) : Matrix (InFin h g) (InFin h g) ℂ :=
  realDiag (fun j => h.eigenvalues (inIndex h g j).val)

theorem outside_herm (h : A.IsHermitian) (g : ℝ) : (O h g).IsHermitian := by
  simp [O, realDiag, IsHermitian, diagonal_conjTranspose]
theorem window_herm (h : A.IsHermitian) (g : ℝ) : (W h g).IsHermitian := by
  simp [W, realDiag, IsHermitian, diagonal_conjTranspose]

theorem unit_left (h : A.IsHermitian) (g : ℝ) : Q h g * (Q h g)ᴴ = 1 := by
  unfold Q
  have hu : (h.eigenvectorUnitary : Matrix I I ℂ) * (h.eigenvectorUnitary : Matrix I I ℂ)ᴴ = 1 :=
    Unitary.mul_star_self_of_mem h.eigenvectorUnitary.2
  rw [conjTranspose_submatrix,submatrix_mul_equiv,hu,submatrix_id_id]

theorem unit_right (h : A.IsHermitian) (g : ℝ) : (Q h g)ᴴ * Q h g = 1 := by
  unfold Q
  have hu : (h.eigenvectorUnitary : Matrix I I ℂ)ᴴ * (h.eigenvectorUnitary : Matrix I I ℂ) = 1 :=
    Unitary.star_mul_self_of_mem h.eigenvectorUnitary.2
  rw [conjTranspose_submatrix,←submatrix_mul _ _ _ _ _ Function.bijective_id,
    hu,submatrix_one _ (splitIndex h g).injective]

theorem chart (h : A.IsHermitian) (g : ℝ) : (Q h g)ᴴ * A * Q h g = direct (O h g) (W h g) := by
  let U := (h.eigenvectorUnitary : Matrix I I ℂ)
  let q := splitIndex h g
  have he : (Q h g)ᴴ * A * Q h g = (Uᴴ*A*U).submatrix q q := by
    unfold Q
    rw [conjTranspose_submatrix]
    change Uᴴ.submatrix q id * A.submatrix id id * U.submatrix id q = _
    rw [←submatrix_mul _ _ _ _ _ Function.bijective_id,
      ←submatrix_mul _ _ _ _ _ Function.bijective_id]
  have hs : Uᴴ * A * U = realDiag h.eigenvalues := by
    simpa only [U, realDiag, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using
      h.conjStarAlgAut_star_eigenvectorUnitary
  rw [he,hs]
  unfold direct O W realDiag
  rw [submatrix_diagonal _ _ q.injective,fromBlocks_diagonal]
  apply congrArg diagonal
  funext j
  cases j <;> rfl

/-- Rows of the frame in the exterior eigenvector coordinates. -/
@[expose] def G (h : A.IsHermitian) (g : ℝ) (E : Matrix I K ℂ) : Matrix (OutFin h g) K ℂ :=
  ((h.eigenvectorUnitary : Matrix I I ℂ)ᴴ * E).submatrix (fun j => (outIndex h g j).val) id

/-- Rows of the frame in the window eigenvector coordinates. -/
@[expose] def F (h : A.IsHermitian) (g : ℝ) (E : Matrix I K ℂ) : Matrix (InFin h g) K ℂ :=
  ((h.eigenvectorUnitary : Matrix I I ℂ)ᴴ * E).submatrix (fun j => (inIndex h g j).val) id

theorem columns (h : A.IsHermitian) (g : ℝ) (E : Matrix I K ℂ) :
    (Q h g)ᴴ * E = stack (G h g E) (F h g E) := by
  ext j k
  cases j <;> rfl

theorem outside_unit (h : A.IsHermitian) (g : ℝ) (hg : 0 ≤ g) : IsUnit (O h g) := by
  apply Matrix.isUnit_diagonal.mpr
  apply Pi.isUnit_iff.mpr
  intro j
  apply isUnit_iff_ne_zero.mpr
  have ha := (outIndex h g j).property
  have hn : h.eigenvalues (outIndex h g j).val ≠ 0 := by
    intro eq
    apply ha
    simpa [eq] using hg
  exact Complex.ofReal_ne_zero.mpr hn

/-- The gap concerns the actual ordered eigenvalues of the outside block,
including cases where mathlib's chosen eigenbasis reorders its diagonal. -/
theorem outside_gap (h : A.IsHermitian) (g : ℝ) {b : ℝ} (hbg : b ≤ g) (i : OutFin h g) :
    b < |(outside_herm h g).eigenvalues i| := by
  have hit := (outside_herm h g).eigenvalues_mem_spectrum_real i
  rw [←spectrum.algebraMap_mem_iff ℂ] at hit
  change ((_ : ℝ):ℂ) ∈ spectrum ℂ
      (diagonal (fun j => (h.eigenvalues (outIndex h g j).val : ℂ))) at hit
  rw [spectrum_diagonal] at hit
  obtain ⟨j,hj⟩ := hit
  change (h.eigenvalues (outIndex h g j).val : ℂ) = ((outside_herm h g).eigenvalues i:ℂ) at hj
  rw [←Complex.ofReal_inj.mp hj]
  exact hbg.trans_lt (lt_of_not_ge (outIndex h g j).property)

private theorem diagonal_compression {N : Type*} [Fintype N] [DecidableEq N] (X : Matrix N K ℂ)
    (w : N → ℝ) (i k : K) : (Xᴴ * realDiag w * X) i k =
      ∑ j, star (X j i) * (w j:ℂ) * X j k := by
  rw [Matrix.mul_apply]
  simp only [realDiag,mul_diagonal,conjTranspose_apply]

/-- Any actual compressed spectral multiplier splits into the two measured frame blocks. -/
theorem compression_split (h : A.IsHermitian) (g : ℝ) (E : Matrix I K ℂ) (f : ℝ → ℝ) :
    Eᴴ * spectral h f * E =
      (G h g E)ᴴ * realDiag (fun j => f (h.eigenvalues (outIndex h g j).val)) * G h g E +
      (F h g E)ᴴ * realDiag (fun j => f (h.eigenvalues (inIndex h g j).val)) * F h g E := by
  let U := (h.eigenvectorUnitary : Matrix I I ℂ)
  let X := Uᴴ * E
  have eq : Eᴴ * spectral h f * E = Xᴴ * realDiag (fun j => f (h.eigenvalues j)) * X := by
    simp only [spectral,X,U,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [eq]
  ext i k
  rw [Matrix.add_apply,diagonal_compression,diagonal_compression,diagonal_compression]
  rw [←(splitIndex h g).sum_comp (fun j : I => star (X j i) * (f (h.eigenvalues j) : ℂ) * X j k),
    Fintype.sum_sum_type]
  rfl

/-- The positive window projection compressed against the literal observed columns. -/
theorem compressed_window (h : A.IsHermitian) (g : ℝ) (E : Matrix I K ℂ) :
    Eᴴ * spectral h (windowValue g) * E = (F h g E)ᴴ * F h g E := by
  rw [compression_split h g E]
  have ho : ∀ j, windowValue g (h.eigenvalues (outIndex h g j).val) = 0 :=
    fun j => ite_eq_right (outIndex h g j).property
  have hi : ∀ j, windowValue g (h.eigenvalues (inIndex h g j).val) = 1 :=
    fun j => ite_eq_left (inIndex h g j).property
  simp only [ho,hi,realDiag,Complex.ofReal_zero,Complex.ofReal_one,diagonal_zero,diagonal_one,
    Matrix.mul_zero,Matrix.zero_mul,zero_add,Matrix.mul_one]

/-- The inverse of the old pencil on the complementary spectral subspace, zero on the window. -/
def inverseValue (g x : ℝ) := if |x| ≤ g then 0 else x⁻¹

theorem outside_inverse (h : A.IsHermitian) (g : ℝ) (hg : 0 ≤ g) :
    (O h g)⁻¹ = realDiag (fun j => (h.eigenvalues (outIndex h g j).val)⁻¹) := by
  apply Matrix.inv_eq_left_inv
  unfold O realDiag
  rw [diagonal_mul_diagonal,← diagonal_one]
  apply congrArg diagonal
  funext j
  have hn : h.eigenvalues (outIndex h g j).val ≠ 0 := by
    intro eq
    apply (outIndex h g j).property
    simpa [eq] using hg
  simp [Complex.ofReal_inv,hn]

/-- The complementary resolvent compression in the Schur calibration uses the same
actual inverse and the same new-site columns as the spectral chart. -/
theorem compressed_inverse (h : A.IsHermitian) (g : ℝ) (hg : 0 ≤ g) (E : Matrix I K ℂ) :
    Eᴴ * spectral h (inverseValue g) * E = (G h g E)ᴴ * (O h g)⁻¹ * G h g E := by
  rw [compression_split h g E,outside_inverse h g hg]
  have ho (j) : inverseValue g (h.eigenvalues (outIndex h g j).val) =
      (h.eigenvalues (outIndex h g j).val)⁻¹ := ite_eq_right (outIndex h g j).property
  have hi : ∀ j, inverseValue g (h.eigenvalues (inIndex h g j).val) = 0 :=
    fun j => ite_eq_left (inIndex h g j).property
  simp only [ho,hi,realDiag,Complex.ofReal_zero,diagonal_zero,
    Matrix.mul_zero,Matrix.zero_mul,add_zero]

end FourierScalarWindowChart

end

end Papers.fourier_ten_percent
