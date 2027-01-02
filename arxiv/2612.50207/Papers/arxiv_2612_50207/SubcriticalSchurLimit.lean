/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PlantedSchurMatrix
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-! # A positive lower bound for the subcritical signal Schur limit -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix
open scoped MatrixOrder

/-- Below the detection threshold, the determinant divided by the trace gives a positive
lower bound for the zero-overlap Schur matrix in Appendix A.1. -/
theorem oraclePlantedSchur_zero_floor {g k r : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hsub : r^2 < g*k) :
    let d := (g*k-r^2)/(g+k)
    0 < d ∧ d • 1 ≤ oraclePlantedSchur g k r 0 0 := by
  intro d
  let M := oraclePlantedSchur g k r 0 0
  have ht := add_pos hg hk
  refine ⟨div_pos (sub_pos.mpr hsub) ht, ?_⟩
  change d • 1 ≤ M
  rw [Matrix.le_iff]
  have he : M - d • 1 = (g+k)⁻¹ • (Mᴴ*M) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, d, oraclePlantedSchur, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul] <;>
        field_simp [ht.ne'] <;> ring
  rw [he]
  exact (posSemidef_conjTranspose_mul_self M).smul (inv_nonneg.mpr ht.le)

end Papers.arxiv_2612_50207
