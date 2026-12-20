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

public import Papers.arxiv_2611_05981.WitnessNumerics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Affine upper bounds for entropy and the nonempty-row term
-/

namespace Papers.arxiv_2611_05981.Witness

public section

noncomputable section

open Finset Real SoftField

variable {a b u x y z p β : ℝ}

/-- Binary entropy with natural logarithms. The endpoint values are zero. -/
@[expose] def entropy (b : ℝ) := -b * log b - (1 - b) * log (1 - b)

/-- Cross entropy against the distribution with first weight 2/7. -/
@[expose] def line (b : ℝ) := b * log (7 / 2) + (1 - b) * log (7 / 5)

/-- The limiting log cost per column. -/
@[expose] def price (β : ℝ) := log β + (β⁻¹ - 1) * log (1 - β)

theorem log_tangent (hx : 0 < x) (hy : 0 < y) :
    log x ≤ log y + (x - y) / y := by
  have hh := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at hh
  rw [sub_div, div_self hy.ne']
  linarith only [hh]

theorem entropy_term (hb : 0 ≤ b) (hp : 0 < p) :
    -b * log b ≤ b * log (1 / p) + (p - b) := by
  rcases hb.eq_or_lt with rfl | h
  · simpa using hp.le
  have ht := mul_le_mul_of_nonneg_left (log_tangent hp h) h.le
  rw [mul_add, mul_div_cancel₀ _ h.ne'] at ht
  rw [one_div, log_inv]
  linarith only [ht]

theorem entropy_le_line (hb : 0 ≤ b) (hc : b ≤ 1) : entropy b ≤ line b := by
  have h₁ := entropy_term hb (show (0 : ℝ) < 2 / 7 by norm_num)
  have h₂ := entropy_term (sub_nonneg.mpr hc) (show (0 : ℝ) < 5 / 7 by norm_num)
  rw [show (1 : ℝ) / (2 / 7) = 7 / 2 by norm_num] at h₁
  rw [show (1 : ℝ) / (5 / 7) = 7 / 5 by norm_num] at h₂
  rw [entropy, line]
  linarith only [h₁, h₂]

theorem line_le (hb : 0 ≤ b) (hc : b ≤ 1) :
    line b ≤ b * 1.2527631 + (1 - b) * 0.3364723 :=
  add_le_add (mul_le_mul_of_nonneg_left ratio_two hb)
    (mul_le_mul_of_nonneg_left ratio_five (sub_nonneg.mpr hc))

theorem price_le : price (13 / 34) ≤ -0.9614111 - 21 / 13 * 0.481838 := by
  rw [price, show ((13 : ℝ) / 34)⁻¹ - 1 = 21 / 13 by norm_num,
    show 1 - (13 : ℝ) / 34 = (34 / 21)⁻¹ by norm_num,
    show (13 : ℝ) / 34 = (34 / 13)⁻¹ by norm_num, log_inv, log_inv]
  linarith only [ratio_beta, ratio_twenty]

theorem log_row (hz : 0 < z) :
    log (exp z - 1) ≤ 0.7588021 + 3.135716 / (3.135716 - 1) * (z - 8 / 7) := by
  have hp := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hz))
  have ht := log_tangent hp (show (0 : ℝ) < 1 - 1 / 3.135716 by norm_num)
  have hs : 1 / 3.135716 * (8 / 7 - z + 1) ≤ exp (-z) := by
    refine (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by norm_num)).trans ?_
    have hu := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (exp_pos _) exp_center)
      (exp_pos (8 / 7 - z)).le
    refine hu.trans_eq ?_
    rw [one_div, ← exp_neg, ← exp_add, show -(8 / 7) + (8 / 7 - z) = -z by ring]
  have hu := (le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3.135716)).mpr exp_center
  rw [show 1 - 1 / (3.135716 : ℝ) = (3.135716 - 1) / 3.135716 by norm_num,
    log_div (by norm_num) (by norm_num)] at ht
  rw [show exp z - 1 = exp z * (1 - exp (-z)) by
    rw [mul_sub, mul_one, ← exp_add, add_neg_cancel, exp_zero], log_mul (exp_pos _).ne' hp.ne',
    log_exp]
  have he := log_center
  norm_num at hs ht hu he ⊢
  linarith only [hs, ht, hu, he]

end

end

end Papers.arxiv_2611_05981.Witness
