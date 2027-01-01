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

public import Papers.arxiv_2611_05981.WitnessBinomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The cost of missing columns in the geometric series of words
-/

namespace Papers.arxiv_2611_05981.Witness

public section

noncomputable section

open Finset Real SoftField

variable {a t ξ x : ℝ} {l r j : ℕ}

/-- The finite product A in the weighted matrix bound. -/
@[expose] def coupon (l : ℕ) (t : ℝ) :=
  l.factorial * t ^ l / ∏ i ∈ range l, (1 - ((i : ℝ) + 1) * t)

theorem coupon_eq (l : ℕ) (ht : 0 < t) :
    coupon l t = 1 / rise (1 / t - l) l := by
  have he : (∏ i ∈ range l, (1 - ((i : ℝ) + 1) * t)) =
      (∏ i ∈ range l, (1 / t - l + i)) * t ^ l := by
    rw [← prod_range_reflect, ← card_range l, ← prod_const, card_range, ← prod_mul_distrib]
    refine prod_congr rfl fun i hi ↦ ?_
    have hl := mem_range.mp hi
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    field_simp
    ring
  rw [coupon, he, rise, one_div (_ / (l.factorial : ℝ)), inv_div]
  exact mul_div_mul_right _ _ (pow_ne_zero _ ht.ne')

theorem order_pos (ht : 0 < t) (hl : (l : ℝ) * t < 1) : 0 < 1 / t - l :=
  sub_pos.mpr ((lt_div_iff₀ ht).mpr hl)

theorem coupon_pos (ht : 0 < t) (hl : (l : ℝ) * t < 1) : 0 < coupon l t := by
  rw [coupon_eq l ht]
  exact one_div_pos.mpr (rise_pos (order_pos ht hl) _)

/-- Upper bound from a state with r columns still missing. -/
@[expose] def cover (a t ξ : ℝ) (r : ℕ) :=
  truncation a r ξ / (t * (a + r) * rise a r)

theorem cover_nonneg (ha : 0 < a) (ht : 0 < t) (hx : 0 ≤ ξ) (r : ℕ) :
    0 ≤ cover a t ξ r :=
  div_nonneg (sum_nonneg fun _ _ ↦ mul_nonneg (rise_pos ha _).le (pow_nonneg hx _))
    (mul_nonneg (by positivity) (rise_pos ha r).le)

theorem cover_step (ha : 0 < a) (ht : 0 < t) (ξ : ℝ) (r : ℕ) :
    t * (a + r) * cover a t ξ r = ξ ^ r + t * r * cover a t ξ (r - 1) := by
  have he := rise_pos ha r
  rw [cover]
  cases r with
  | zero =>
    simp only [trunc_zero, rise_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero, pow_zero]
    field_simp
  | succ r =>
    rw [trunc_step, cover, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have hr := rise_pos ha r
    field_simp
    linear_combination -(truncation a r ξ) * rise_step a r

theorem cover_eq (ht : 0 < t) (hl : (l : ℝ) * t < 1) (ξ : ℝ) (r : ℕ) :
    cover (1 / t - l) t ξ r =
      ξ ^ r + t * (((l : ℝ) - r) * cover (1 / t - l) t ξ r +
        r * cover (1 / t - l) t ξ (r - 1)) := by
  have he := cover_step (order_pos ht hl) ht ξ r
  rw [show t * (1 / t - l + r) = 1 - t * ((l : ℝ) - r) by field_simp; ring] at he
  linarith only [he]

theorem cover_start (ht : 0 < t) (hl : (l : ℝ) * t < 1) (hx : 0 ≤ ξ) (hy : ξ < 1) :
    cover (1 / t - l) t ξ l ≤ (1 - ξ) ^ ((l : ℝ) - 1 / t) * coupon l t := by
  rw [cover, sub_add_cancel, mul_one_div_cancel ht.ne', one_mul,
    coupon_eq l ht, ← neg_sub (1 / t) (l : ℝ), ← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right (trunc_le (order_pos ht hl) l hx hy)
    (rise_pos (order_pos ht hl) _).le

end

end

end Papers.arxiv_2611_05981.Witness
