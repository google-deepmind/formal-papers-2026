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

public import Papers.arxiv_2611_05981.Pair
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting very close pairs in Appendix A

Give a factor of `1 / k` to each disagreement. The sum of weights over the Boolean
cube is `(1 + 1 / k) ^ n`. A lower bound on individual weights in
a Hamming ball then yields an exponential upper bound on its cardinality.
-/

namespace Papers.arxiv_2611_05981.Weighted

open Finset

variable {n k : ℕ}

private noncomputable def nearWeight (k : ℕ) (x y : Assignment n) : ℝ :=
  ∏ i, if x i = y i then 1 else 1 / (k : ℝ)

private theorem nearWeight_sum (x : Assignment n) (k : ℕ) :
    (∑ y, nearWeight k x y) = (1 + 1 / (k : ℝ)) ^ n := by
  have h (i : Fin n) :
      (∑ j : Bool, if x i = j then 1 else 1 / (k : ℝ)) = 1 + 1 / (k : ℝ) := by
    rw [Fintype.sum_bool]
    cases x i <;> simp [add_comm]
  unfold nearWeight
  rw [← Fintype.prod_sum (fun i j ↦ if x i = j then 1 else 1 / (k : ℝ))]
  simp only [h, prod_const, card_fin]

private theorem nearWeight_lower (hk : 1 ≤ k) (x y : Assignment n) (b : ℝ)
    (hy : (hammingDist x y : ℝ) ≤ b / k * n) :
    1 ≤ Real.exp (b * Real.log k / k * n) * nearWeight k x y := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hpow : (k : ℝ) ^ hammingDist x y ≤ Real.exp (b * Real.log k / k * n) := by
    calc
      _ = Real.exp (hammingDist x y * Real.log k) := by rw [Real.exp_nat_mul, Real.exp_log hk0]
      _ ≤ Real.exp (b / k * n * Real.log k) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hy (Real.log_nonneg hk'))
      _ = _ := by congr 1; ring
  unfold nearWeight
  rw [prod_ite, prod_const, prod_const, one_pow, one_mul, one_div, inv_pow,
    ← div_eq_mul_inv]
  exact (one_le_div (pow_pos hk0 (hammingDist x y))).mpr hpow

/-- A uniform volume bound for any subset of the Hamming ball of radius
`b * n / k`. Both Appendix A and Lemma 7.9 use this estimate. -/
public theorem hamming_count (hk : 1 ≤ k) (x : Assignment n) (b : ℝ)
    (A : Finset (Assignment n)) (hA : ∀ y ∈ A, (hammingDist x y : ℝ) ≤ b / k * n) :
    (A.card : ℝ) ≤ Real.exp ((b * Real.log k / k + 1 / (k : ℝ)) * n) := by
  calc
    _ = ∑ _y ∈ A, (1 : ℝ) := by simp
    _ ≤ ∑ y ∈ A, Real.exp (b * Real.log k / k * n) * nearWeight k x y :=
      sum_le_sum fun y hy ↦ nearWeight_lower hk x y b (hA y hy)
    _ ≤ ∑ y, Real.exp (b * Real.log k / k * n) * nearWeight k x y := by
      refine sum_le_sum_of_subset_of_nonneg (subset_univ A) fun y _ _ ↦ ?_
      exact mul_nonneg (Real.exp_pos _).le (prod_nonneg fun _ _ ↦ by split <;> positivity)
    _ ≤ _ := by
      rw [← mul_sum, nearWeight_sum, add_mul, Real.exp_add, mul_comm (1 / (k : ℝ)),
        Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _)
        (Real.exp_pos _).le

/-- At most exponentially many partners have fewer than `8n / k` disagreements. -/
public theorem near_pair_count (hk : 16 ≤ k) (x : Assignment n) :
    ((univ.filter fun y : Assignment n ↦
      (1 - 8 / (k : ℝ)) * n < ((Papers.arxiv_2611_05981.agreement x y).card : ℝ)).card : ℝ) ≤
      Real.exp ((8 * Real.log k / k + 1 / (k : ℝ)) * n) := by
  refine hamming_count (by omega : 1 ≤ k) x 8 _ ?_
  intro y hy
  have hd : ((Papers.arxiv_2611_05981.agreement x y).card : ℝ) + hammingDist x y = n := by
    have h := card_filter_add_card_filter_not (s := univ) fun i ↦ x i = y i
    rw [card_fin] at h
    exact_mod_cast h
  linarith [(mem_filter.mp hy).2]

end Papers.arxiv_2611_05981.Weighted
