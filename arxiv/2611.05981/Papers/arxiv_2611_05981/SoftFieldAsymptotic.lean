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

public import Papers.arxiv_2611_05981.SoftFieldPayoff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-!
# The sixteenth-root parameter and the window at large widths
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

open Filter

/-- We use a = (log log k)^(1/16), so all powers in the window and
depth estimates can be compared using integer exponents. -/
structure Large (a : ℝ) : Prop where
  base : 32768 ≤ a
  constant : 1024 * stabilityConstant ≤ a
  depth : 2 * (depthConstant + 1) + 3 ≤ a
  doublings : a ^ 16 ≤ 2 ^ ⌈a⌉₊

theorem eventually_large : ∀ᶠ a : ℝ in atTop, Large a := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop 32768, eventually_ge_atTop (1024 * stabilityConstant),
    eventually_ge_atTop (2 * (depthConstant + 1) + 3),
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.eventually_le_const
      (show 0 < log 2 / 16 by positivity)] with a ha hc hd hl
  have h : 0 < a := by linarith only [ha]
  refine ⟨ha, hc, hd, (log_le_log_iff (by positivity) (by positivity)).mp ?_⟩
  rw [log_pow, log_pow, Nat.cast_ofNat]
  have he := (div_le_iff₀ h).mp hl
  linarith only [he, mul_le_mul_of_nonneg_right (Nat.le_ceil a) hp.le]

variable {a : ℝ}

theorem Large.one (h : Large a) : 1 ≤ a := by linarith only [h.base]

theorem Large.pos (h : Large a) : 0 < a := zero_lt_one.trans_le h.one

theorem Large.power (h : Large a) {m : ℕ} (hm : 1 ≤ m) : a ≤ a ^ m :=
  (pow_one a).symm.le.trans (pow_le_pow_right₀ h.one hm)

theorem Large.grow (h : Large a) {m n : ℕ} (hm : m < n) :
    32768 * a ^ m ≤ a ^ n := by
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left h.base (pow_nonneg h.pos.le m)).trans
    ((pow_succ a m).symm.le.trans (pow_le_pow_right₀ h.one hm))

theorem Large.window (h : Large a) : 2 ≤ a ^ 12 := by
  linarith only [h.base, h.power (m := 12) (by decide)]

theorem Large.cost (h : Large a) : stabilityConstant ≤ a ^ 12 * (1 / (2 * a)) ^ 10 := by
  have ha := h.pos
  calc
    _ ≤ a ^ 2 / 1024 := by linarith only [h.constant, h.power (m := 2) (by decide)]
    _ = _ := by field_simp; norm_num

theorem Large.exp_window (h : Large a) : 1000 * a ^ 16 ≤ exp (a ^ 12) := by
  have he := pow_div_factorial_le_exp (a ^ 12) (by positivity) 2
  rw [← pow_mul, show 12 * 2 = 24 by decide] at he
  norm_num [Nat.factorial] at he
  linarith only [he, h.grow (m := 16) (n := 24) (by decide), pow_nonneg h.pos.le 16]

theorem Large.exp_base (h : Large a) : 1000 * a ^ 16 ≤ exp (a ^ 16) :=
  h.exp_window.trans (exp_monotone (pow_le_pow_right₀ h.one (by decide)))

theorem Large.sibling (h : Large a) :
    2 * exp (a ^ 12) * (12 * a ^ 16) ^ 2 ≤ exp (a ^ 16) / 2 := by
  have hp := h.pos
  have hb : 2 * (12 * a ^ 16) ≤ exp (a ^ 12) := by
    linarith only [h.exp_window, pow_nonneg hp.le 16]
  have hc : 3 * a ^ 12 ≤ a ^ 16 := by
    linarith only [h.grow (m := 12) (n := 16) (by decide), pow_nonneg hp.le 12]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  refine le_trans ?_ (exp_monotone hc)
  rw [show (3 : ℝ) = (↑(3 : ℕ) : ℝ) by norm_num, exp_nat_mul]
  have hx := pow_le_pow_left₀ (by positivity) hb 2
  linarith only [mul_le_mul_of_nonneg_left hx (exp_pos (a ^ 12)).le]

theorem Large.layers (h : Large a) {r : ℕ}
    (hr : (r : ℝ) ≤ (depthConstant + 1) / (1 / (2 * a)) + ⌈a⌉₊) :
    (r : ℝ) + 1 ≤ a ^ 2 := by
  rw [div_div_eq_mul_div, div_one] at hr
  linarith only [hr, Nat.ceil_lt_add_one h.pos.le, h.one,
    mul_le_mul_of_nonneg_right h.depth h.pos.le]

end

end

end Papers.arxiv_2611_05981.SoftField
