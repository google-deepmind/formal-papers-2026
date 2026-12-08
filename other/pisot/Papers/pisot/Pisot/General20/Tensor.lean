/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

public section

namespace Papers.pisot.Pisot.General20

open scoped BigOperators
open Matrix

variable {ι κ μ τ R L : Type*}

section Tensor
variable [Fintype τ] [CommRing R]

/-- The Kronecker power with all ordered tuples as coordinates. -/
@[expose] def tensorMatrix (A : Matrix ι κ R) : Matrix (τ → ι) (τ → κ) R :=
  Matrix.of fun i j ↦ ∏ a, A (i a) (j a)

theorem tensorMatrix_mul [DecidableEq τ] [Fintype κ] (A : Matrix ι κ R) (B : Matrix κ μ R) :
    tensorMatrix (τ := τ) (A * B) = tensorMatrix (τ := τ) A * tensorMatrix (τ := τ) B := by
  classical
  ext i j
  simp only [tensorMatrix, Matrix.of_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum _

theorem tensorMatrix_diagonal [DecidableEq ι] [DecidableEq (τ → ι)] (z : ι → R) :
    tensorMatrix (τ := τ) (Matrix.diagonal z) = Matrix.diagonal (fun i ↦ ∏ a, z (i a)) := by
  classical
  ext i j
  by_cases h : i = j
  · subst j
    simp [tensorMatrix]
  · obtain ⟨a,ha⟩ := Function.ne_iff.mp h
    rw [Matrix.diagonal_apply_ne _ h]
    change (∏ b, Matrix.diagonal z (i b) (j b)) = 0
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    exact Matrix.diagonal_apply_ne _ ha

theorem tensorMatrix_one [DecidableEq ι] [DecidableEq (τ → ι)] :
    tensorMatrix (τ := τ) (1 : Matrix ι ι R) = 1 := by
  classical
  simpa [Matrix.diagonal_one] using
    (tensorMatrix_diagonal (τ := τ) (fun _ : ι ↦ (1 : R)))

theorem tensorMatrix_map [CommRing L] (f : R →+* L) (A : Matrix ι κ R) :
    tensorMatrix (τ := τ) (A.map f) = (tensorMatrix A).map f := by
  classical
  ext i j
  simp [tensorMatrix]

end Tensor

section Minors
variable [Fintype τ] [DecidableEq τ] [CommRing R]

/-- Ordered maximal minors, including repeated-coordinate zero entries. -/
def minorArray (B : Matrix ι τ R) (i : τ → ι) : R :=
  (B.submatrix i id).det

theorem minorArray_mul_left [Fintype κ] (A : Matrix ι κ R) (B : Matrix κ τ R) :
    minorArray (A * B) = (tensorMatrix A).mulVec (minorArray B) := by
  classical
  funext i
  let g (a : τ) (j : κ) : τ → R := A (i a) j • B j
  have h : (A * B).submatrix i id = Matrix.of (fun a ↦ ∑ j, g a j) := by
    ext a b
    simp [Matrix.mul_apply, g, Matrix.submatrix_apply, Finset.sum_apply]
  change ((A * B).submatrix i id).det = _
  rw [h]
  change Matrix.detRowAlternating.toMultilinearMap (fun a ↦ ∑ j, g a j) = _
  rw [MultilinearMap.map_sum]
  change (∑ j : τ → κ, _) = ∑ j : τ → κ, _
  apply Finset.sum_congr rfl
  intro j _
  exact Matrix.det_mul_column (fun a ↦ A (i a) (j a)) (B.submatrix j id)

theorem minorArray_mul_right (B : Matrix ι τ R) (H : Matrix τ τ R) (i : τ → ι) :
    minorArray (B * H) i = H.det * minorArray B i := by
  have h : (B * H).submatrix i id = (B.submatrix i id) * H := by
    ext a b
    rfl
  rw [minorArray, h, Matrix.det_mul, mul_comm]
  rfl

theorem minorArray_map [CommRing L] (f : R →+* L) (B : Matrix ι τ R) (i : τ → ι) :
    minorArray (B.map f) i = f (minorArray B i) := by
  change ((B.submatrix i id).map f).det = f (B.submatrix i id).det
  exact (f.map_det _).symm

end Minors

section Independence
variable [DecidableEq τ] [Field L]

theorem exists_matrix_leftInverse_of_columns [Fintype ι] [Finite τ] (B : Matrix ι τ L)
    (hind : LinearIndependent L B.col) : ∃ A : Matrix τ ι L, A * B = 1 := by
  classical
  let _ := Fintype.ofFinite τ
  have hi : Function.Injective B.mulVec := Matrix.mulVec_injective_iff.mpr hind
  obtain ⟨a, ha⟩ := B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨LinearMap.toMatrix' a, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
  exact ha

theorem minorArray_ne_zero_of_columns [Finite ι] [Fintype τ] (B : Matrix ι τ L)
    (hind : LinearIndependent L B.col) :
    minorArray B ≠ 0 := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨A,hA⟩ := exists_matrix_leftInverse_of_columns B hind
  intro h
  have hz : minorArray (1 : Matrix τ τ L) = 0 := by
    rw [← hA, minorArray_mul_left, h, Matrix.mulVec_zero]
  have h1 := congrFun hz id
  simp [minorArray] at h1

end Independence

end Papers.pisot.Pisot.General20
