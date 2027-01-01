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

public import Papers.arxiv_2611_05981.WitnessPressure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An explicit finite bound for the column product
-/

namespace Papers.arxiv_2611_05981.Witness

public section

noncomputable section

open Finset Real SoftField

variable {a t ξ x : ℝ} {l r j : ℕ}

theorem growth_up (ha : 0 < a) (hx : a ≤ x) :
    (x + 1) * log (x + 1) - x * log x ≤ log x + 1 + 1 / a := by
  have hp := ha.trans_le hx
  have hh := log_tangent (show 0 < x + 1 by positivity) hp
  rw [add_sub_cancel_left] at hh
  have he := mul_le_mul_of_nonneg_left hh (show 0 ≤ x + 1 by positivity)
  have hc : (x + 1) * (1 / x) = 1 + 1 / x := by field_simp
  linarith only [he, hc, one_div_le_one_div_of_le ha hx]

theorem growth_down (hx : 0 < x) :
    (x + 1) * log (x + 1) - x * log x ≥ log x + 1 := by
  have hp : 0 < x + 1 := by positivity
  have he := mul_le_mul_of_nonneg_left (log_tangent hx hp) hp.le
  rw [mul_add, mul_div_cancel₀ _ hp.ne'] at he
  linarith only [he]

theorem log_rise_step (ha : 0 < a) (r : ℕ) :
    log (rise a (r + 1)) = log (rise a r) + log (a + r) - log (r + 1 : ℝ) := by
  have he := congrArg log (rise_step a r)
  rw [log_mul (by positivity) (rise_pos ha _).ne',
    log_mul (by positivity) (rise_pos ha _).ne'] at he
  linarith only [he]

theorem log_rise (ha : 0 < a) (l : ℕ) :
    (a + l) * log (a + l) - a * log a - l * log l ≤
      log (rise a l) + l / a + (if l = 0 then 0 else 1 + log l) := by
  induction l with
  | zero => simp [rise_zero]
  | succ l ih =>
    have ht := growth_up ha (le_add_of_nonneg_right (Nat.cast_nonneg l))
    rw [log_rise_step ha, ite_eq_right (Nat.succ_ne_zero l), Nat.cast_add, Nat.cast_one,
      ← add_assoc a, add_div]
    by_cases hl : l = 0
    · subst l
      simp only [Nat.cast_zero, add_zero, zero_div, zero_add, rise_zero, log_one] at ht ⊢
      linarith only [ht]
    · rw [ite_eq_right hl] at ih
      linarith only [ih, ht, growth_down (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hl))]

theorem log_coupon (ht : 0 < t) (hl : 0 < l) (hb : (l : ℝ) * t ≤ 1 / 2) :
    log (coupon l t) ≤ 2 + log l + l * price (l * t) := by
  have hp : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have hn : (l : ℝ) * t < 1 := by linarith only [hb]
  let a := 1 / t - l
  have ha : 0 < a := order_pos ht hn
  have he : (l : ℝ) ≤ a := by
    unfold a
    rw [le_sub_iff_add_le, le_div_iff₀ ht]
    linarith only [hb]
  have hh := log_rise ha l
  rw [ite_eq_right hl.ne'] at hh
  have hi : (l : ℝ) * price (l * t) =
      l * log l + a * log a - (a + l) * log (a + l) := by
    have ht' : 1 - l * t = a * t := by unfold a; field_simp
    have ha' : a + l = 1 / t := sub_add_cancel ..
    have hm : (l : ℝ) * ((l * t)⁻¹ - 1) = a := by unfold a; field_simp
    rw [price, ht', log_mul hp.ne' ht.ne', log_mul ha.ne' ht.ne', mul_add, ← mul_assoc, hm,
      ha', one_div, log_inv]
    have hs : 1 / t = a + l := ha'.symm
    rw [← one_div, hs]
    ring
  rw [hi, coupon_eq l ht, one_div, log_inv]
  linarith only [hh, (div_le_one ha).mpr he]

end

end

end Papers.arxiv_2611_05981.Witness
