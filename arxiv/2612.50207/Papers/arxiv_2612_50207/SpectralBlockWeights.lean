/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field

/-! # Marginal traces of a finite spectral expansion -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

variable {m : ℕ} {I J : Type*}

/-- The normalized squared mass of a vector on the coordinates selected by `f`. -/
noncomputable def blockSpectralWeight (n : ℕ) (f : Fin m → I) (v : I → ℝ) : ℝ :=
  (∑ i, (v (f i)) ^ 2) / n

theorem blockSpectralWeight_nonneg (n : ℕ) (f : Fin m → I) (v : I → ℝ) :
    0 ≤ blockSpectralWeight n f v :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg (v (f i))) (Nat.cast_nonneg n)

variable [Fintype J]

/-- Restricting the spectral expansion to the chosen coordinates and taking its
normalized trace gives the same linear combination of the block weights. -/
theorem normalized_trace_spectral_sum (n : ℕ) (f : Fin m → I) (v : J → I → ℝ)
    (c : J → ℝ) :
    ((∑ j, c j • Matrix.vecMulVec (v j) (v j)).submatrix f f).trace / n =
      ∑ j, c j * blockSpectralWeight n f (v j) := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, ← sq]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum, blockSpectralWeight, mul_div_assoc]

/-- The total block weight is the normalized block trace of the unweighted expansion. -/
theorem normalized_trace_projector_sum (n : ℕ) (f : Fin m → I) (v : J → I → ℝ) :
    ((∑ j, Matrix.vecMulVec (v j) (v j)).submatrix f f).trace / n =
      ∑ j, blockSpectralWeight n f (v j) := by
  simpa only [one_smul, one_mul] using normalized_trace_spectral_sum n f v (fun _ ↦ 1)

end Papers.arxiv_2612_50207.SphericalDesign
