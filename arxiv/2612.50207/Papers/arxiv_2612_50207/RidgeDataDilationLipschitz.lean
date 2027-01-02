/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.RidgeDataDilation
public import Papers.arxiv_2612_50207.FrobeniusSpectralLipschitz
public import Papers.arxiv_2612_50207.RidgeDataScalar
import Mathlib.Tactic

/-! # Frobenius Lipschitz bound for the ridge whitening of a data matrix -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix
open scoped Matrix.Norms.Frobenius

variable {r p : ℕ}
local notation "Rect" => Matrix (Fin r) (Fin p) ℝ

/-- The two off-diagonal blocks in a symmetric dilation contribute equally to its
squared Frobenius norm. -/
theorem ridgeDataDilation_frobenius (W : Rect) :
    ‖ridgeDataDilation W‖ = Real.sqrt 2 * ‖W‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by norm_num), frobenius_norm_sq_eq_sum_sq,
    frobenius_norm_sq_eq_sum_sq]
  have swap : (∑ j : Fin p, ∑ i : Fin r, W i j ^ 2) =
      ∑ i : Fin r, ∑ j : Fin p, W i j ^ 2 := Finset.sum_comm
  simp [ridgeDataDilation, Fintype.sum_sum_type, swap, two_mul]

private theorem dilation_sub (U V : Rect) :
    ridgeDataDilation U - ridgeDataDilation V = ridgeDataDilation (U - V) := by
  ext (i|i) (j|j) <;> simp [ridgeDataDilation]

/-- For fixed positive ridge penalty the rectangular data whitening map has
Frobenius Lipschitz constant equal to the reciprocal square root of the penalty. -/
theorem ridgeDataWhitening_frobenius_lipschitz (U V : Rect) {l : ℝ} (hl : 0 < l) :
    ‖ridgeDataWhitening U l - ridgeDataWhitening V l‖ ≤
      (Real.sqrt l)⁻¹ * ‖U-V‖ := by
  have bound := frobenius_cfc_sub_le (ridgeDataDilation U) (ridgeDataDilation V)
    (ridgeDataDilation_isHermitian U) (ridgeDataDilation_isHermitian V)
    (fun t : ℝ ↦ t / Real.sqrt (t^2 + l)) (inv_nonneg.mpr (Real.sqrt_nonneg l))
    (ridgeScalar_sub_le hl)
  rw [ridgeDataDilation_cfc U hl, ridgeDataDilation_cfc V hl, dilation_sub, dilation_sub,
    ridgeDataDilation_frobenius, ridgeDataDilation_frobenius,
    mul_left_comm (Real.sqrt l)⁻¹] at bound
  exact (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2))).mp bound

end Papers.arxiv_2612_50207
