/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic

/-! # Characteristic polynomials of projected signed weights -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix Polynomial

/-- Compression into an observation space of codimension one adds one zero
eigenvalue, including when the compressed matrix is itself singular. -/
private theorem contrast_charpoly {m : ℕ} (O : Matrix (Fin (m+1)) (Fin m) ℝ) (hO : Oᵀ*O=1)
    (B : Matrix (Fin m) (Fin m) ℝ) :
    (O*B*Oᵀ).charpoly = X*B.charpoly := by
  have h := charpoly_mul_comm_of_le (O*B) Oᵀ (by simp)
  simpa only [Fintype.card_fin,Nat.add_sub_cancel_left,pow_one,← Matrix.mul_assoc Oᵀ,hO,one_mul]
    using h

private theorem shift_charpoly {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    (t • 1 + B).charpoly = B.charpoly.comp (X-C t) := by
  have he : t • 1 + B = B - Matrix.scalar (Fin m) (-t) := by
    rw [Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal,neg_smul]
    abel
  rw [he,charpoly_sub_scalar,map_neg,sub_eq_add_neg]

/-- For a shift before or after compression, the extra observation direction
has eigenvalue zero or t respectively. This identity retains both multiplicities. -/
theorem contrast_shift_charpoly {m : ℕ} (O : Matrix (Fin (m+1)) (Fin m) ℝ)
    (hO : Oᵀ*O=1) (K : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    (O*(t • 1+K)*Oᵀ).charpoly * (X-C t) =
      X*(t • 1+O*K*Oᵀ).charpoly := by
  rw [contrast_charpoly O hO,shift_charpoly,shift_charpoly,contrast_charpoly O hO,
    mul_comp,X_comp]
  ring

/-- An affine function of a real symmetric matrix has the same characteristic
polynomial as that affine function of its diagonal eigenvalue matrix. -/
theorem hermitian_affine_charpoly {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (t z : ℝ) :
    (t • 1 - z • H).charpoly = (diagonal (fun j ↦ t-z*hH.eigenvalues j)).charpoly := by
  let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
  have hU : Uᵀ*U=1 := by
    simpa only [U,Unitary.coe_star,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hV := mul_eq_one_comm.mp hU
  have hspec : H = U * diagonal hH.eigenvalues * Uᵀ := by
    simpa only [U,Unitary.conjStarAlgAut_apply,star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial,RCLike.ofReal_real_eq_id,Function.id_comp]
      using hH.spectral_theorem
  have hdiag : diagonal (fun j ↦ t-z*hH.eigenvalues j) =
      t • (1 : Matrix (Fin n) (Fin n) ℝ) - z • diagonal hH.eigenvalues := by
    ext i j
    by_cases hi : i=j <;> simp [hi]
  have hconj : Uᵀ * (t • 1 - z • H) * U = diagonal (fun j ↦ t-z*hH.eigenvalues j) := by
    rw [hdiag]
    conv_lhs => rw [hspec]
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
      Matrix.mul_assoc,hU,Matrix.mul_one,← Matrix.mul_assoc Uᵀ U,one_mul]
  rw [← hconj, charpoly_mul_comm (Uᵀ * (t • 1-z • H)) U, ← Matrix.mul_assoc,hV,one_mul]

/-- Replacing a single diagonal element by zero replaces its linear factor by X. -/
theorem diagonal_zero_update_charpoly {n : ℕ} (r : Fin n → ℝ) (j : Fin n) :
    (diagonal (Function.update r j 0)).charpoly * (X-C (r j)) =
      X*(diagonal r).charpoly := by
  classical
  simp only [charpoly_diagonal]
  rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ X-C (Function.update r j 0 i))
    (Finset.mem_univ j),← Finset.mul_prod_erase Finset.univ (fun i ↦ X-C (r i)) (Finset.mem_univ j)]
  have he : (∏ i ∈ Finset.univ.erase j, (X-C (Function.update r j 0 i))) =
      ∏ i ∈ Finset.univ.erase j, (X-C (r i)) :=
    Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [he, Function.update_self,map_zero,sub_zero]
  ring

end Papers.arxiv_2612_50207
