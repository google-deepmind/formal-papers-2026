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

public import Papers.arxiv_2611_05981.CoreParameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Bounds for zero and single row probabilities
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

open ForcingDrift Filter

variable {k n s : ℕ} {a : ℝ}

theorem margin_pos (hk : Large k) : 0 < margin k := by
  have := hk.kpos
  unfold margin
  positivity

theorem margin_small (hk : Large k) : margin k ≤ 1 / (k : ℝ) ^ 2 := by
  have hp := hk.kpos
  have ht : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by have := hk.hk; omega)
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ ht (by decide : 2 ≤ 6))

theorem margin_le (hk : Large k) : margin k ≤ 1 := by
  have ht : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by have := hk.hk; omega)
  rw [margin, one_div]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ ht)

theorem margin_eps (hk : Large k) : margin k ≤ fraction k * eps k := by
  have hp := hk.kpos
  have ht : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by have := hk.hk; omega)
  refine le_trans ?_ (mul_le_mul (fraction_lower hk) (eps_bounds hk).1 (by positivity)
    (fraction_pos hk).le)
  rw [margin, one_div, one_div, one_div, ← mul_inv, ← pow_succ]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ ht (by decide : 2 + 1 ≤ 6))

theorem zero_rate (hk : Large k) (ha : level k + 3 * eps k ≤ a) :
    exp (-a) ≤ fraction k - margin k := by
  have hp := hk.eps_pos
  have hu := (eps_bounds hk).2
  have hr := fraction_pos hk
  have hb : 0 ≤ fraction k - margin k :=
    sub_nonneg.mpr ((margin_eps hk).trans (mul_le_of_le_one_right hr.le (by linarith)))
  refine (exp_le_exp.mpr (neg_le_neg ha)).trans ?_
  rw [neg_add, ← sub_eq_add_neg, exp_sub, exp_level hk, div_le_iff₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hb)
  nlinarith only [margin_eps hk, mul_le_mul_of_nonneg_left hu (margin_pos hk).le,
    margin_pos hk, mul_pos hr hp]

theorem level_cost (hk : Large k) : level k + 3 * eps k ≤ base k * (3 * eps k + 1) := by
  have hs : 0 < ForcingDrift.delta k := hk.delta_pos
  have he : ForcingDrift.delta k ≤ eps k * base k := by
    have hl : 1 ≤ ForcingDrift.delta k * base k := by
      rw [base, mul_add, hk.delta_mul]
      linarith only [hk.hb, mul_pos hs hk.bpos]
    rw [← delta_sq]
    nlinarith only [mul_le_mul_of_nonneg_left hl hs.le]
  nlinarith only [(level_bounds hk).2, he, mul_le_mul_of_nonneg_right
    (base_big hk) hk.eps_pos.le, hk.eps_pos]

theorem single_rate (hk : Large k) (ha : level k + 3 * eps k ≤ a) :
    a * exp (-a) ≤ 1 / k := by
  let t := level k + 3 * eps k
  have hl : 1 ≤ t := by
    unfold t
    linarith only [(level_bounds hk).1, base_big hk, hk.eps_pos]
  have hp := hk.kpos
  have hb := base_pos hk
  have ht : a ≤ t * exp (a - t) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith))
    have hx : t ≤ a := ha
    nlinarith only [hl, hx]
  refine (mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans ?_
  rw [mul_assoc, ← exp_add, show a - t + -a = -t by ring]
  unfold t
  rw [neg_add, ← sub_eq_add_neg, exp_sub, exp_level hk, fraction, ForcingDrift.factor]
  have hc := (level_cost hk).trans
    (mul_le_mul_of_nonneg_left (add_one_le_exp _) hb.le)
  field_simp
  exact hc

end

end

end Papers.arxiv_2611_05981.CoreLaw
