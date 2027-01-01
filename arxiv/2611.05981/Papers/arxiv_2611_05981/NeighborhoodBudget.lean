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

public import Papers.arxiv_2611_05981.NeighborhoodRequest
import Mathlib.Tactic.Linarith

/-!
# Absorbing the finite exploration error at the connectivity endpoint
-/

namespace Papers.arxiv_2611_05981.Neighborhood

public section

noncomputable section

open Real Finset SoftField TreeFlow Augmentation LocalRepair

variable {k H : ℕ}

/-- Label bound uniform over the radii selected in the endpoint proof. -/
@[expose] def limit (k : ℕ) := 1 + cost k (2 * k + 4)

theorem limit_le (h : H ≤ 2 * k + 4) : 1 + cost k H ≤ limit k :=
  Nat.add_le_add_left (Nat.pow_le_pow_right (by omega : 0 < 1 + 2 * k ^ 5) h) _

private theorem log_step (hk : 8 ≤ k) :
    log (1 + 2 * (k : ℝ) ^ 5) ≤ 3 + 5 * k := by
  have hr : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hm : 1 + 2 * (k : ℝ) ^ 5 ≤ 3 * (k : ℝ) ^ 5 := by
    linarith [one_le_pow₀ hr (n := 5)]
  have hp := zero_lt_one.trans_le hr
  refine (log_le_log (by positivity) hm).trans ?_
  rw [log_mul (by norm_num) (by positivity), log_pow, Nat.cast_ofNat]
  exact add_le_add (log_le_self (by norm_num)) (mul_le_mul_of_nonneg_left
    (log_le_self hp.le) (by norm_num))

theorem cutoff_estimate (hk : 8 ≤ k) :
    4 * cost k (2 * k + 4) * loss k ≤ 1 / (k : ℝ) := by
  have hp : 8 ≤ (k : ℝ) := by exact_mod_cast hk
  have hk' : 0 < (k : ℝ) := by linarith
  have hc (t : ℕ) : 0 < (cost k t : ℝ) := Nat.cast_pos.mpr (cost_pos _ _)
  unfold loss
  rw [← log_le_log_iff (by have := hc (2 * k + 4); positivity) (by positivity),
    log_mul (by have := hc (2 * k + 4); positivity) (exp_pos _).ne',
    log_mul (by norm_num) (hc _).ne', log_exp, log_div one_ne_zero hk'.ne', log_one]
  simp only [cost, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    log_pow]
  have h2 : 8 * (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have h4 : 64 * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := by
    linarith only [pow_le_pow_left₀ (by positivity) h2 2]
  linarith only [h4, h2, hp, log_le_self hk'.le, log_le_self (by norm_num : (0 : ℝ) ≤ 4),
    mul_le_mul_of_nonneg_left (log_step hk) (by positivity : 0 ≤ 2 * (k : ℝ) + 4)]

theorem total_error (hk : 8 ≤ k) (hh : H ≤ 2 * k + 4) :
    limit k * loss k + error k H ≤ 1 / (k : ℝ) := by
  have hc : 1 ≤ (cost k (2 * k + 4) : ℝ) := by exact_mod_cast cost_pos k _
  have he : (cost k H : ℝ) ≤ cost k (2 * k + 4) :=
    Nat.cast_le.mpr (Nat.le_of_add_le_add_left (limit_le hh))
  unfold limit error
  rw [Nat.cast_add, Nat.cast_one]
  refine le_trans ?_ (cutoff_estimate hk)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (loss_pos _).le

end

end

end Papers.arxiv_2611_05981.Neighborhood
