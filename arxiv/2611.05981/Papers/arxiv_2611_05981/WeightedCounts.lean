module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.RandomFormula
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Ring

/-!
# Weighted counts for the proof of Lemma 2.8

Factor the first two moments across independent clauses. We keep the clause
weight arbitrary so the second moment has just a single-clause correlation in it.
-/

namespace Papers.arxiv_2611_05981.Weighted

public section

open Finset

noncomputable section

variable {n k m : ℕ} (w : Assignment n → RandomClause n k → ℝ)

/-- Sum of products of clause weights over the whole cube. -/
@[expose] def total (d : FormulaDraw n k m) : ℝ := ∑ x, ∏ j, w x (d j)

/-- Sum of the squared products, denoted by `V` in Appendix A. -/
@[expose] def squares (d : FormulaDraw n k m) : ℝ := ∑ x, (∏ j, w x (d j)) ^ 2

/-- Joint moment for a single uniformly drawn clause. -/
@[expose] def correlation (_hkn : k ≤ n) (x y : Assignment n) : ℝ :=
  (∑ c, w x c * w y c) / Fintype.card (RandomClause n k)

theorem squares_nonneg (d : FormulaDraw n k m) : 0 ≤ squares w d :=
  sum_nonneg (fun _ _ ↦ sq_nonneg _)

/-- Only solutions contribute to the total. -/
theorem total_sq_le (hw : ∀ x c, ¬(sat (drawClause c) x).Nonempty → w x c = 0)
    (d : FormulaDraw n k m) : total w d ^ 2 ≤ (drawSolutions d).card * squares w d := by
  have he : total w d = ∑ x ∈ drawSolutions d, ∏ j, w x (d j) := by
    symm
    refine sum_subset (subset_univ _) fun x _ hx ↦ ?_
    simp only [drawSolutions, mem_solutions, Satisfies, drawFormula, mem_univ,
      forall_true_left, not_forall] at hx
    obtain ⟨j, hj⟩ := hx
    exact prod_eq_zero (mem_univ j) (hw x _ hj)
  rw [he]
  refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _

theorem mean_product (hkn : k ≤ n) (g : RandomClause n k → ℝ) :
    (∑ d : FormulaDraw n k m, drawMass hkn d * ∏ j, g (d j)) =
      ((∑ c, g c) / Fintype.card (RandomClause n k)) ^ m := by
  simp only [drawMass, ← mul_sum]
  rw [← Fintype.prod_sum (fun _ : Fin m ↦ g), prod_const, card_fin,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, mul_comm, ← div_eq_mul_inv, ← div_pow]

theorem mean_total (hkn : k ≤ n) {a : ℝ}
    (hw : ∀ x, (∑ c, w x c) / Fintype.card (RandomClause n k) = a) :
    (∑ d : FormulaDraw n k m, drawMass hkn d * total w d) = 2 ^ n * a ^ m := by
  simp only [total, mul_sum]
  rw [sum_comm]
  simp only [mean_product, hw, sum_const, card_univ, Assignment, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem mean_squares (hkn : k ≤ n) {b : ℝ}
    (hw : ∀ x, (∑ c, w x c ^ 2) / Fintype.card (RandomClause n k) = b) :
    (∑ d : FormulaDraw n k m, drawMass hkn d * squares w d) = 2 ^ n * b ^ m := by
  simpa only [total, squares, prod_pow] using
    mean_total (m := m) (fun x c ↦ w x c ^ 2) hkn hw

/-- The second moment as a sum over pairs of assignments. -/
theorem mean_total_sq (hkn : k ≤ n) :
    (∑ d : FormulaDraw n k m, drawMass hkn d * total w d ^ 2) =
      ∑ x, ∑ y, correlation w hkn x y ^ m := by
  have he (d : FormulaDraw n k m) : total w d ^ 2 =
      ∑ x, ∑ y, ∏ j, w x (d j) * w y (d j) := by
    simp only [total, sq, sum_mul_sum, prod_mul_distrib]
  simp only [he, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ ↦ mean_product hkn (fun c ↦ w x c * w y c)

/-- The relative variance target can be checked entirely on assignment pairs. -/
theorem variance_eq (hkn : k ≤ n) {a : ℝ}
    (hw : ∀ x, (∑ c, w x c) / Fintype.card (RandomClause n k) = a) :
    (∑ d : FormulaDraw n k m, drawMass hkn d * (total w d - 2 ^ n * a ^ m) ^ 2) =
      (∑ x, ∑ y, correlation w hkn x y ^ m) - (2 ^ n * a ^ m) ^ 2 := by
  let A := (2 : ℝ) ^ n * a ^ m
  have h (d : FormulaDraw n k m) :
      drawMass hkn d * (total w d - A) ^ 2 = drawMass hkn d * total w d ^ 2 -
        2 * (drawMass hkn d * total w d) * A + drawMass hkn d * A ^ 2 := by ring
  change ∑ d : FormulaDraw n k m, drawMass hkn d * (total w d - A) ^ 2 = _
  simp only [h, sum_add_distrib, sum_sub_distrib, ← sum_mul]
  rw [← mul_sum, mean_total w hkn hw, sum_drawMass, mean_total_sq]
  unfold A
  ring

end

end

end Papers.arxiv_2611_05981.Weighted
