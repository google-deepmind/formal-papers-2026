/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Three.ProjectionAreas

/-!
# The hollow determinant and the three square roots

A symmetric four-by-four matrix with zero diagonal and at most one
positive eigenvalue has nonpositive determinant. Completing the square
gives each triangle inequality, without requiring any entry to be positive.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace Papers.HeineShephard.Planar.Coordinate

private theorem det_nonpos {B : Mat 4} (hs : B.IsSymm) (hi : IndexOne B)
    (ht : B.trace = 0) : B.det ≤ 0 := by
  obtain ⟨hh, hp⟩ := (indexOne_iff hs).mp hi
  rw [hh.det_eq_prod_eigenvalues]
  rw [hh.trace_eq_sum_eigenvalues] at ht
  change ∑ i, hh.eigenvalues i = 0 at ht
  change ∏ i, hh.eigenvalues i ≤ 0
  by_cases h : ∃ i, 0 < hh.eigenvalues i
  · obtain ⟨i, hi⟩ := h
    have hn : 0 ≤ ∏ j ∈ univ.erase i, -hh.eigenvalues j := by
      apply prod_nonneg
      intro j hj
      refine neg_nonneg.mpr (le_of_not_gt fun hj' => (mem_erase.mp hj).1 ?_)
      exact card_le_one.mp hp j (mem_filter.mpr ⟨mem_univ _, hj'⟩)
        i (mem_filter.mpr ⟨mem_univ _, hi⟩)
    rw [prod_neg, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at hn
    norm_num at hn
    rw [← prod_erase_mul _ _ (mem_univ i)]
    exact mul_nonpos_of_nonpos_of_nonneg hn hi.le
  · have hz := (sum_eq_zero_iff_of_nonpos
      (fun i _ => le_of_not_gt (fun he => h ⟨i, he⟩))).mp ht
    rw [prod_eq_zero (mem_univ 0) (hz 0 (mem_univ _))]

private theorem sqrt_bound {x y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : (x - y - z) ^ 2 ≤ 4 * y * z) :
    Real.sqrt x ≤ Real.sqrt y + Real.sqrt z := by
  have he : x - y - z ≤ 2 * Real.sqrt (y * z) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hy hz)]
    linarith
  rw [Real.sqrt_mul hy] at he
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt hy, Real.sq_sqrt hz]
  linarith

/-- The three opposite products of complementary entries of a hollow
matrix satisfy the square-root criterion, including the singular case. -/
theorem hollow_triangle {a b c d e f : ℝ}
    (ha : 0 ≤ a * f) (hb : 0 ≤ b * e) (hc : 0 ≤ c * d)
    (hi : IndexOne !![0, f, e, d; f, 0, c, b; e, c, 0, a; d, b, a, 0]) :
    RootTriangle a b c d e f := by
  let B : Mat 4 := !![0, f, e, d; f, 0, c, b; e, c, 0, a; d, b, a, 0]
  have hs : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have ht : B.trace = 0 := by simp [B, Matrix.trace, Fin.sum_univ_four]
  have hd := det_nonpos hs hi ht
  have he : B.det = (a*f - b*e - c*d)^2 - 4 * (b*e) * (c*d) := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    norm_num [B, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
    ring
  rw [he] at hd
  exact ⟨sqrt_bound hb hc (by linarith), sqrt_bound ha hc (by linarith),
    sqrt_bound ha hb (by linarith)⟩

end Papers.HeineShephard.Planar.Coordinate

end
end
