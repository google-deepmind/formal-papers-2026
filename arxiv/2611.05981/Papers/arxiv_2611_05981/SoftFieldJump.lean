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

public import Papers.arxiv_2611_05981.SoftFieldTune
import Mathlib.Tactic.Linarith

/-!
# A first moment bound for a pair of opposite fields
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

theorem exp_a_eq (z : ℝ) : exp (a z) = w (-z) := by
  have h := exp_neg_a z
  rw [show q z = 1 - q (-z) by rw [q_neg, sub_sub_cancel],
    sqrt_one_sub_q, one_div, exp_neg, inv_inj] at h
  exact h

theorem w_opposite (z : ℝ) : w z = exp z * w (-z) := by
  rw [← exp_a_eq, ← minus_eq z, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

theorem a_opposite (z : ℝ) : a (-z) = z + a z := by
  apply exp_strictMono.injective
  rw [exp_a_eq, neg_neg, exp_add, exp_a_eq, ← w_opposite]

theorem jump_weighted (z : ℝ) : w z * a z ≤ exp (-z) / 2 * w (-z) := by
  have he : w (-z) ≤ 1 + exp (-z) ^ 2 / 2 := by
    nlinarith only [w_sq (-z), w_pos (-z), sq_nonneg (w (-z) - 1)]
  have ha := add_one_le_exp (a z)
  rw [exp_a_eq] at ha
  have hh : exp z * a z ≤ exp (-z) / 2 := by
    have hp := mul_le_mul_of_nonneg_left (show a z ≤ exp (-z) ^ 2 / 2 by linarith only [ha, he])
      (exp_pos z).le
    rw [← mul_div_assoc, sq, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul] at hp
    exact hp
  rw [w_opposite, mul_right_comm]
  exact mul_le_mul_of_nonneg_right hh (w_nonneg _)

private theorem jump_pair_pos {z : ℝ} (hz : 0 ≤ z) :
    w z * a z + w (-z) * a (-z) ≤ z + 2 := by
  have h1 := exp_le_one_iff.mpr (neg_nonpos.mpr hz)
  have h2 := exp_pos (-z)
  have hw : w (-z) ≤ 1 + exp (-z) / 2 := by
    nlinarith only [w_sq (-z), sq_nonneg (w (-z) - 1), h1, h2]
  have hw' : w (-z) ≤ 3 / 2 := by linarith only [hw, h1]
  have hl : w z * a z ≤ 3 / 4 := by
    refine (jump_weighted z).trans ?_
    nlinarith only [h1, hw', w_nonneg (-z)]
  have ha : a z ≤ 1 / 2 := by
    have h := add_one_le_exp (a z)
    rw [exp_a_eq] at h
    linarith only [h, hw']
  have hr : w (-z) * a z ≤ 3 / 4 := by nlinarith only [hw', ha, w_nonneg (-z)]
  have hz' : z * exp (-z) ≤ 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    linarith only [add_one_le_exp z]
  rw [a_opposite]
  linarith only [hl, hr, hz', mul_le_mul_of_nonneg_right hw hz]

theorem jump_pair (z : ℝ) : w z * a z + w (-z) * a (-z) ≤ |z| + 2 := by
  rcases le_total 0 z with hz|hz
  · rw [abs_of_nonneg hz]
    exact jump_pair_pos hz
  · rw [abs_of_nonpos hz, add_comm (w _ * _)]
    simpa only [neg_neg] using jump_pair_pos (neg_nonneg.mpr hz)

end

end

end Papers.arxiv_2611_05981.SoftField
