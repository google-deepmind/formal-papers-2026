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

public import Papers.arxiv_2611_05981.WitnessMatrix
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-!
# Rational bounds for the constants in the witness count
-/

namespace Papers.arxiv_2611_05981.Witness

public section

noncomputable section

open Finset Real SoftField

theorem ratio_six : log (7 / 6) ≤ 0.1541508 := by
  have h := log_div_le_sum_range_add
    (show (0 : ℝ) ≤ 1 / 13 by norm_num) (by norm_num) 3
  rw [show (1 + (1 : ℝ) / 13) / (1 - 1 / 13) = 7 / 6 by norm_num] at h
  norm_num [sum_range_succ] at h
  linarith only [h]

theorem ratio_four : log (7 / 4) ≤ 0.5596158 := by
  have h := log_div_le_sum_range_add
    (show (0 : ℝ) ≤ 3 / 11 by norm_num) (by norm_num) 7
  rw [show (1 + (3 : ℝ) / 11) / (1 - 3 / 11) = 7 / 4 by norm_num] at h
  norm_num [sum_range_succ] at h
  linarith only [h]

theorem ratio_five : log (7 / 5) ≤ 0.3364723 := by
  have h := log_div_le_sum_range_add
    (show (0 : ℝ) ≤ 2 / 12 by norm_num) (by norm_num) 5
  rw [show (1 + (2 : ℝ) / 12) / (1 - 2 / 12) = 7 / 5 by norm_num] at h
  norm_num [sum_range_succ] at h
  linarith only [h]

theorem ratio_thirteen : 0.26826397 ≤ log (17 / 13) := by
  have h := sum_range_le_log_div
    (show (0 : ℝ) ≤ 4 / 30 by norm_num) (by norm_num) 4
  rw [show (1 + (4 : ℝ) / 30) / (1 - 4 / 30) = 17 / 13 by norm_num] at h
  norm_num [sum_range_succ] at h
  linarith only [h]

theorem ratio_twenty : 0.481838 ≤ log (34 / 21) := by
  have h := sum_range_le_log_div
    (show (0 : ℝ) ≤ 13 / 55 by norm_num) (by norm_num) 5
  rw [show (1 + (13 : ℝ) / 55) / (1 - 13 / 55) = 34 / 21 by norm_num] at h
  norm_num [sum_range_succ] at h
  linarith only [h]

theorem ratio_small : log (533929 / 500000) ≤ 0.0656548 := by
  have h := log_div_le_sum_range_add
    (show (0 : ℝ) ≤ 33929 / 1033929 by norm_num) (by norm_num) 3
  rw [show (1 + (33929 : ℝ) / 1033929) / (1 - 33929 / 1033929) = 533929 / 500000 by norm_num] at h
  norm_num [sum_range_succ] at h
  linarith only [h]

theorem ratio_large : 0.0442452 ≤ log (783929 / 750000) := by
  have h := sum_range_le_log_div
    (show (0 : ℝ) ≤ 33929 / 1533929 by norm_num) (by norm_num) 2
  rw [show (1 + (33929 : ℝ) / 1533929) / (1 - 33929 / 1533929) = 783929 / 750000 by norm_num] at h
  norm_num [sum_range_succ] at h
  linarith only [h]

theorem ratio_two : log (7 / 2) ≤ 1.2527631 := by
  rw [show (7 : ℝ) / 2 = 7 / 4 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
  linarith only [ratio_four, log_two_lt_d9]

theorem ratio_beta : 0.9614111 ≤ log (34 / 13) := by
  rw [show (34 : ℝ) / 13 = 17 / 13 * 2 by norm_num,
    log_mul (by norm_num) (by norm_num)]
  linarith only [ratio_thirteen, log_two_gt_d9]

theorem exp_center : exp (8 / 7) ≤ 3.135716 := by
  rw [← le_log_iff_exp_le (by norm_num), show (3.135716 : ℝ) = 783929 / 750000 * 3 by norm_num,
    log_mul (by norm_num) (by norm_num)]
  linarith only [ratio_large, log_three_gt_d9]

theorem log_center : log (3.135716 - 1) ≤ 0.7588021 := by
  rw [show (3.135716 : ℝ) - 1 = 533929 / 500000 * 2 by norm_num,
    log_mul (by norm_num) (by norm_num)]
  linarith only [ratio_small, log_two_lt_d9]

end

end

end Papers.arxiv_2611_05981.Witness
