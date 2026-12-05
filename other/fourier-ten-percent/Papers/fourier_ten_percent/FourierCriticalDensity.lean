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

public import Papers.fourier_ten_percent.RandomDenseCompression
import Mathlib.Tactic.Linarith

/-! A quantitative comparison of a principal compression with a jointly supported unit vector. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace RandomDenseCompression
open Matrix
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Euclidean operator norm of the principal submatrix on the selected coordinates. -/
@[expose] def principalNorm (F : Matrix ι ι ℂ) (s : Finset ι) : ℝ :=
  ‖F.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)‖

private theorem mask_pythagoras (s : Finset ι) (v : EuclideanSpace ℂ ι) :
    ‖rectMap (coordP s) v‖ ^ 2 + ‖v - rectMap (coordP s) v‖ ^ 2 = ‖v‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2 (fun _ : ι => ℂ), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [rect_coordP_apply, hi]

theorem norm_unitary_apply (F : Matrix ι ι ℂ) (hF : F ∈ unitary (Matrix ι ι ℂ))
    (x : EuclideanSpace ℂ ι) : ‖rectMap F x‖ = ‖x‖ := by
  let U := Unitary.linearIsometryEquiv
    ((Unitary.map (.ofClass (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)))) ⟨F, hF⟩)
  rw [matrix_square_rect_eq]
  exact U.norm_map x

theorem principalNorm_le_one (F : Matrix ι ι ℂ) (hF : F ∈ unitary (Matrix ι ι ℂ))
    (s : Finset ι) : principalNorm F s ≤ 1 := by
  unfold principalNorm
  rw [Matrix.cstar_norm_def, ← matrix_square_rect_eq, principal_eq s F,
    Matrix.mul_assoc, rectMap_mul, rectMap_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa only [ContinuousLinearMap.comp_apply, one_mul, norm_unitary_apply F hF,
    coord_rectMap_isometry] using
    rect_coordJ_adj_le s (rectMap F (rectMap (coordJ s) x))

/-- Deleting coordinates costs at most three halves of the deleted input and output energy. -/
theorem principalNorm_deficit (F : Matrix ι ι ℂ) (hF : F ∈ unitary (Matrix ι ι ℂ))
    (s : Finset ι) (x : EuclideanSpace ℂ ι) (hn : ‖x‖ = 1) :
    let y := rectMap F x
    let P := rectMap (coordP s)
    1 - principalNorm F s ≤ (3 / 2 : ℝ) * (‖x - P x‖ ^ 2 + ‖y - P y‖ ^ 2) := by
  let L := rectMap F
  let y := L x
  let P := rectMap (coordP s)
  let J := rectMap (coordJ s)
  let R := rectMap (coordJ s)ᴴ
  let A := F.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)
  have hPR : P = J.comp R := by
    change rectMap (coordP s) = _
    rw [coordP, rectMap_mul]
  have hA : rectMap A = R.comp (L.comp J) := by
    change rectMap (F.submatrix _ _) = _
    rw [principal_eq s F, Matrix.mul_assoc, rectMap_mul, rectMap_mul]
  have hy : ‖y‖ = 1 := (norm_unitary_apply F hF x).trans hn
  have hpX := mask_pythagoras s x
  have hpY := mask_pythagoras s y
  change ‖P x‖ ^ 2 + ‖x - P x‖ ^ 2 = ‖x‖ ^ 2 at hpX
  change ‖P y‖ ^ 2 + ‖y - P y‖ ^ 2 = ‖y‖ ^ 2 at hpY
  rw [hn, one_pow] at hpX
  rw [hy, one_pow] at hpY
  have hD : ‖P y - L (P x)‖ ≤ ‖y - P y‖ + ‖x - P x‖ := by
    calc
      _ ≤ ‖P y - y‖ + ‖y - L (P x)‖ := by
        simpa only [dist_eq_norm] using dist_triangle (P y) y (L (P x))
      _ = _ := by rw [norm_sub_rev (P y) y]
                  change _ + ‖L x - L (P x)‖ = _
                  rw [← map_sub]; rw [show ‖L (x - P x)‖ = _ from norm_unitary_apply F hF _]
  have hD2 := pow_le_pow_left₀ (norm_nonneg _) hD 2
  rw [@norm_sub_sq ℂ _ _ _ _, show ‖L (P x)‖ = _ from norm_unitary_apply F hF _] at hD2
  have hi : inner ℂ (P y) (L (P x)) = inner ℂ (R y) (rectMap A (R x)) := by
    rw [hPR, hA]
    change inner ℂ (J (R y)) (L (J (R x))) = inner ℂ (R y) (R (L (J (R x))))
    rw [show R = ContinuousLinearMap.adjoint J from rectMap_star _,
      ContinuousLinearMap.adjoint_inner_right]
  have hRy : ‖R y‖ ≤ 1 := (rect_coordJ_adj_le s y).trans_eq hy
  have hRx : ‖R x‖ ≤ 1 := (rect_coordJ_adj_le s x).trans_eq hn
  have hB : RCLike.re (inner ℂ (P y) (L (P x))) ≤ ‖rectMap A‖ := by
    rw [hi]
    calc
      _ ≤ ‖R y‖ * ‖rectMap A (R x)‖ := re_inner_le_norm _ _
      _ ≤ ‖rectMap A (R x)‖ := mul_le_of_le_one_left (norm_nonneg _) hRy
      _ ≤ ‖rectMap A‖ * ‖R x‖ := (rectMap A).le_opNorm _
      _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) hRx
  change 1 - ‖A‖ ≤ (3 / 2 : ℝ) * (‖x - P x‖ ^ 2 + ‖y - P y‖ ^ 2)
  rw [Matrix.cstar_norm_def, ← matrix_square_rect_eq]
  nlinarith only [hB, hD2, hpX, hpY, sq_nonneg (‖x - P x‖ - ‖y - P y‖)]

end RandomDenseCompression

end

end Papers.fourier_ten_percent
