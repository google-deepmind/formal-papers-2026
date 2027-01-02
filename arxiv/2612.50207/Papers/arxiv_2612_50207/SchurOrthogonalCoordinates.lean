/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Ordered eigenvalues after rotating and reordering the signal coordinates -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix

variable {ι j : Type*} [Fintype ι] [DecidableEq ι] [Fintype j] [DecidableEq j]

omit [DecidableEq ι] [Fintype j] [DecidableEq j] in
/-- The rotated and reindexed matrix is symmetric for any change of coordinates. -/
theorem orthogonalCoordinates_isHermitian (K U : Matrix ι ι ℝ)
    (hK : K.IsHermitian) (e : j ≃ ι) : ((Uᵀ * K * U).submatrix e e).IsHermitian := by
  apply IsHermitian.submatrix
  simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_mul U hK

private theorem charpoly_orthogonalCoordinates (K U : Matrix ι ι ℝ) (hU : Uᵀ * U = 1)
    (e : j ≃ ι) : ((Uᵀ * K * U).submatrix e e).charpoly = K.charpoly := calc
  _ = (Uᵀ * K * U).charpoly := charpoly_reindex e.symm (Uᵀ * K * U)
  _ = (U * (Uᵀ * K)).charpoly := charpoly_mul_comm (Uᵀ * K) U
  _ = K.charpoly := by rw [← Matrix.mul_assoc, mul_eq_one_comm.mp hU, Matrix.one_mul]

private theorem eigenvalues₀_eq_of_charpoly (B : Matrix j j ℝ) (K : Matrix ι ι ℝ)
    (hB : B.IsHermitian) (hK : K.IsHermitian) (hc : B.charpoly = K.charpoly)
    (i : Fin (Fintype.card j)) (k : Fin (Fintype.card ι)) (hik : i.val = k.val) :
    hB.eigenvalues₀ i = hK.eigenvalues₀ k := by
  have hl : List.ofFn hB.eigenvalues₀ = List.ofFn hK.eigenvalues₀ := by
    rw [← hB.sort_roots_charpoly_eq_eigenvalues₀, ← hK.sort_roots_charpoly_eq_eigenvalues₀, hc]
  obtain ⟨i,hi⟩ := i
  obtain ⟨k,hk⟩ := k
  change i = k at hik
  subst k
  simpa only [List.getElem?_ofFn, dite_eq_left hi, dite_eq_left hk, Option.some.injEq] using
    congrArg (fun l : List ℝ ↦ l[i]?) hl

/-- An orthogonal change of coordinates followed by a permutation preserves every ordered
eigenvalue. The numerical indices can be equal even when their coordinate types differ. -/
theorem eigenvalues₀_orthogonalCoordinates (K U : Matrix ι ι ℝ) (hK : K.IsHermitian)
    (hU : Uᵀ * U = 1) (e : j ≃ ι) (i : Fin (Fintype.card j)) (k : Fin (Fintype.card ι))
    (hik : i.val = k.val) :
    (orthogonalCoordinates_isHermitian K U hK e).eigenvalues₀ i = hK.eigenvalues₀ k :=
  eigenvalues₀_eq_of_charpoly _ K (orthogonalCoordinates_isHermitian K U hK e) hK
    (charpoly_orthogonalCoordinates K U hU e) i k hik

end Papers.arxiv_2612_50207
