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

public import Papers.arxiv_2611_05981.WeightedCounts
public import Papers.arxiv_2611_05981.WeightedRatio
public import Papers.arxiv_2611_05981.WeightedVariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Overlap estimate needed for Lemma 2.8

The deviation of the one-clause cross moment from the independent value is
the function called `f(R)` in Appendix A. The remaining estimate is an average
over the Boolean cube with no formula randomness left.
-/

namespace Papers.arxiv_2611_05981.Weighted

public section

open Finset

noncomputable section

variable {n k m : ℕ}

/-- Relative deviation of the joint weight of two assignments on one clause.
Only the large-width branch is used. -/
@[expose] def deviation (hkn : k ≤ n) (x y : Assignment n) : ℝ :=
  if 16 ≤ k then correlation weight hkn x y / center k ^ 2 - 1 else 0

/-- The exponential-moment estimate after averaging over pairs, with the
number of pairs cleared. -/
@[expose] def OverlapBound (hkn : k ≤ n) (m : ℕ) : Prop :=
  0 < n ∧ (∑ x, ∑ y, (Real.exp (m * |deviation hkn x y|) - 1)) ≤
    ((2 : ℝ) ^ n) ^ 2 / (10 * n)

theorem weight_nonneg (x : Assignment n) (c : RandomClause n k) :
    0 ≤ weight x c := by
  refine mul_nonneg (by positivity) (sum_nonneg fun A _ ↦ ?_)
  rcases BooleanFunction.walshChar_eq_one_or_neg_one A c.2 with h | h <;>
    rcases BooleanFunction.walshChar_eq_one_or_neg_one A (forbiddenSigns c.1 x) with g | g <;>
    rw [h, g] <;> norm_num

private theorem power_deviation (hk : 16 ≤ k) (hkn : k ≤ n) (x y : Assignment n) (m : ℕ) :
    correlation weight hkn x y ^ m - (center k ^ 2) ^ m ≤
      (center k ^ 2) ^ m * (Real.exp (m * |deviation hkn x y|) - 1) := by
  have ha : 0 < center k := by linarith [center_lower hk]
  have hc : 0 ≤ correlation weight hkn x y :=
    div_nonneg (sum_nonneg fun c _ ↦ mul_nonneg (weight_nonneg x c) (weight_nonneg y c))
      (by positivity)
  have he : correlation weight hkn x y / center k ^ 2 = deviation hkn x y + 1 := by
    rw [deviation, ite_eq_left hk, sub_add_cancel]
  have hb : correlation weight hkn x y / center k ^ 2 ≤ Real.exp |deviation hkn x y| := by
    rw [he]
    exact (add_le_add_left (le_abs_self _) _).trans (Real.add_one_le_exp _)
  rw [mul_sub, mul_one, Real.exp_nat_mul, ← mul_pow]
  gcongr
  exact (div_le_iff₀' (by positivity : 0 < center k ^ 2)).mp hb

/-- Control the variance of the weighted count by the remaining exponential moment. -/
theorem variance_of_overlap (hk : 16 ≤ k) (hkn : k ≤ n) (h : OverlapBound hkn m) :
    (∑ d : FormulaDraw n k m, drawMass hkn d * (total weight d - 2 ^ n * center k ^ m) ^ 2) ≤
      (2 ^ n * center k ^ m) ^ 2 / (10 * n) := by
  rw [variance_eq weight hkn (weight_mean hkn)]
  have he : (2 ^ n * center k ^ m) ^ 2 =
      ∑ _x : Assignment n, ∑ _y : Assignment n, (center k ^ 2) ^ m := by
    simp only [sum_const, card_univ, Assignment, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [he, ← sum_sub_distrib]
  simp only [← sum_sub_distrib]
  refine (sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ power_deviation hk hkn x y m).trans ?_
  simp only [← mul_sum]
  refine (mul_le_mul_of_nonneg_left h.2 (by positivity : 0 ≤ (center k ^ 2) ^ m)).trans_eq ?_
  rw [← he]
  ring

open scoped Classical in
/-- First conclusion of Lemma 2.8 assuming only the exponential-moment bound
for the overlap. The weighted count has been eliminated from the hypothesis. -/
theorem cutoff_of_overlap (hk : 16 ≤ k) (hkn : k ≤ n) (h : OverlapBound hkn m) :
    (∑ d : FormulaDraw n k m with ¬ CountCut d, drawMass hkn d) ≤ 1 / (2 * (n : ℝ)) := by
  have hc : 0 < center k := by linarith [center_lower hk]
  exact cutoff_of_variance hkn h.1 (total weight) (squares weight)
    (by positivity) (by positivity) (squares_nonneg weight)
    (total_sq_le weight (fun _ _ ↦ weight_zero)) (mean_squares weight hkn (weight_sq_mean hkn))
    (ratio_bound hk n m) (variance_of_overlap hk hkn h)

open BooleanFunction (walshChar)

/-- The signs cancel before the scope average. Only matching characters of
degree at least four enter the relative deviation. -/
theorem deviation_eq (hk : 16 ≤ k) (hkn : k ≤ n) (x y : Assignment n) :
    deviation hkn x y = (((2 : ℝ) ^ k)⁻¹ ^ 2 / center k ^ 2) *
      ((∑ s : Scope n k, ∑ A ∈ high s,
        walshChar A (forbiddenSigns s x) * walshChar A (forbiddenSigns s y)) / n.choose k) := by
  have hc : 0 < center k := by linarith [center_lower hk]
  have hp : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  rw [deviation, ite_eq_left hk, correlation, Fintype.sum_sigma, card_randomClause]
  simp only [sum_weight_mul_weight, ← mul_sum, sum_add_distrib, sum_const, card_univ,
    card_scope, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  ring

end

end

end Papers.arxiv_2611_05981.Weighted
