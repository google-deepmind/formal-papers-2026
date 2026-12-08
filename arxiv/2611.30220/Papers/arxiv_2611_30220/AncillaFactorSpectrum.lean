/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.AncillaReplicatedFactor
public import Papers.arxiv_2611_30220.UniformDensity
public import Papers.arxiv_2611_30220.SubentropyIntegral
import all Papers.arxiv_2611_30220.MatrixStrongConcavity

/-! Spectral formulas for the ancillary determinant factor and the original purity. -/
public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Kronecker

namespace Papers.arxiv_2611_30220.AncillaLimit
open ConditionalContinuity DeterminantComparison Representations

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The reciprocal determinant for the integral in Appendix C repeats each eigenvalue
of the signal matrix with ancillary multiplicity `k+1`. -/
theorem determinantIntegrand_replicated (M : Matrix D D ℂ) (hM : M.PosSemidef) (k : ℕ) (t : ℝ) :
    determinantIntegrand (M ⊗ₖ uniformMatrix (Fin (k+1))) t =
      ((1+t)⁻¹ - replicatedFactor hM.isHermitian.eigenvalues k t) / t^2 := by
  let K := Fin (k+1)
  let c := 1 / (Fintype.card K : ℝ)
  let A := fun _ : K ↦ c • M
  have htensor : M ⊗ₖ uniformMatrix K = blockDiagonal A := by
    have hu : uniformMatrix K = diagonal (fun _ : K ↦ (c : ℂ)) := by
      ext i j
      by_cases hij : i = j <;> simp [uniformMatrix, Matrix.diagonal, hij, c]
    rw [hu]
    rw [kroneckerMap_diagonal_right (· * ·) mul_zero]
    ext ⟨i,x⟩ ⟨j,y⟩
    by_cases h : x = y
    · subst y
      simp [A, Complex.real_smul, mul_comm]
    · simp [blockDiagonal_apply_ne _ _ _ h]
  have hshift : 1 + t • (M ⊗ₖ uniformMatrix K) =
      blockDiagonal (fun _ : K ↦ 1 + (t*c) • M) := by
    rw [htensor, ← blockDiagonal_one, ← blockDiagonal_smul, ← blockDiagonal_add]
    congr 1
    funext x
    simp [A, smul_smul]
  let V := ∏ i, (1 + t * hM.isHermitian.eigenvalues i / (k+1 : ℕ))
  have hbase : (1 + (t*c) • M).det = (V : ℂ) := by
    rw [det_spectral hM.isHermitian]
    simp only [V, Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro i _
    congr 2
    simp [c, K, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  have hdet : (1 + t • (M ⊗ₖ uniformMatrix K)).det = ((V^(k+1) : ℝ) : ℂ) := by
    rw [hshift, det_blockDiagonal]
    simp only [hbase, Finset.prod_const, Finset.card_univ, K, Fintype.card_fin,
      Complex.ofReal_pow]
  unfold determinantIntegrand replicatedFactor
  rw [hdet, Complex.ofReal_re]
  simp only [one_div, inv_pow, V]

/-- The second moment of the eigenvalues is the original state's purity. -/
theorem sum_eigenvalues_sq_eq_purity (M : Matrix D D ℂ) (hM : M.PosSemidef) :
    (∑ i, hM.isHermitian.eigenvalues i ^ 2) = (M * M).trace.re := by
  simpa only [StrongConcavity.hsSquared, hM.isHermitian.eq, StrongConcavity.energy] using
    (StrongConcavity.hs_spectrum hM.isHermitian).symm

end Papers.arxiv_2611_30220.AncillaLimit
