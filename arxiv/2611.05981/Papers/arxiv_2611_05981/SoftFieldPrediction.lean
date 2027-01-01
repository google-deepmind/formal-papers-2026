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

public import Papers.arxiv_2611_05981.SoftFieldWidth
import Mathlib.Tactic.Linarith

/-!
# Expected normalized root flip in the finite recursion at the endpoint
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

variable {k r : ℕ} {a : ℝ} {P : Params}

theorem RateRange.ready (h : RateRange k a P) :
    Ready P (1 / (2 * a)) (12 * a ^ 16) ⌈a⌉₊ := by
  have hb := h.width.big
  have hp := hb.pos
  have h1 : 1 ≤ a ^ 16 := one_le_pow₀ hb.one
  have hh : 2 * exp P.T * (12 * a ^ 16) ^ 2 ≤ P.rate := by
    rw [h.T]
    exact hb.sibling.trans (by rw [← h.width.l_eq]; exact h.lower)
  refine ⟨h.T.symm ▸ hb.window, by positivity, (div_le_one (by positivity)).mpr
    (by linarith only [hb.one]), h.gap, ?_, by rw [h.T]; exact hb.cost,
    by linarith only [h1], hh, mul_le_mul_of_nonneg_left hb.doublings (by norm_num)⟩
  have h2 : P.T ≤ 12 * a ^ 16 := by
    rw [h.T]
    linarith only [pow_le_pow_right₀ hb.one (by decide : 12 ≤ 16), h1]
  have ht : P.T ≤ 2 * (12 * a ^ 16) ^ 2 := by
    nlinarith only [h1, h2]
  refine le_trans ?_ hh
  linarith only [mul_le_mul_of_nonneg_left ht (exp_pos P.T).le]

theorem RateRange.prefactor (h : RateRange k a P) :
    20 * (1 + 12 * a ^ 16) ≤ exp P.T ∧ P.factor (12 * a ^ 16) ≤ exp (4 * P.T) := by
  have he := h.width.big.exp_window
  rw [← h.T] at he
  have h1 : 1 ≤ a ^ 16 := one_le_pow₀ h.width.big.one
  refine ⟨by linarith only [h1, he], ?_⟩
  have hu : 1 + 2 * (12 * a ^ 16) ≤ exp P.T := by linarith only [h1, he]
  have hv : 1 + 4 * exp P.T * (10 * (1 + 12 * a ^ 16)) ≤ exp P.T ^ 3 := by
    have hx : 1 + 40 * (1 + 12 * a ^ 16) ≤ exp P.T := by linarith only [h1, he]
    have hh : 1 ≤ exp P.T := by linarith only [h1, he]
    linarith only [hh, mul_le_mul_of_nonneg_left hx (exp_pos P.T).le,
      pow_le_pow_right₀ hh (by decide : 2 ≤ 3)]
  unfold Params.factor
  refine (mul_le_mul hu hv (by positivity) (exp_pos P.T).le).trans_eq ?_
  rw [show (4 : ℝ) = (↑(4 : ℕ) : ℝ) by norm_num, exp_nat_mul]
  ring

theorem RateRange.overhead (h : RateRange k a P) (hr : (r : ℝ) + 1 ≤ a ^ 2) :
    20 * (1 + 12 * a ^ 16) * exp P.T * P.factor (12 * a ^ 16) ^ (r + 1) * 2 ≤
    exp (a ^ 16 - 2) := by
  have hb := h.width.big
  have hp := hb.pos
  have ho := pow_le_pow_left₀ (zero_le_one.trans (P.factor_ge (by positivity))) h.prefactor.2
    (r + 1)
  have h₂ : (2 : ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
  refine (mul_le_mul (mul_le_mul
    (mul_le_mul_of_nonneg_right h.prefactor.1 (exp_pos _).le) ho
    (pow_nonneg (zero_le_one.trans (P.factor_ge (by positivity))) _) (by positivity))
    h₂ (by norm_num) (by positivity)).trans ?_
  rw [← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add, Nat.cast_add, Nat.cast_one, h.T]
  refine exp_monotone ?_
  have he := mul_le_mul_of_nonneg_right hr (pow_nonneg hp.le 12)
  rw [← pow_add, show 2 + 12 = 14 by decide] at he
  linarith only [he, hb.grow (m := 14) (n := 16) (by decide),
    pow_le_pow_right₀ hb.one (by decide : 12 ≤ 14), one_le_pow₀ hb.one (n := 14)]

theorem Large.linear_layers (h : Large a)
    (hr : (r : ℝ) ≤ (depthConstant + 1) / (1 / (2 * a)) + ⌈a⌉₊) :
    (r : ℝ) + 1 ≤ (2 * (depthConstant + 1) + 3) * a := by
  rw [div_div_eq_mul_div, div_one] at hr
  linarith only [hr, Nat.ceil_lt_add_one h.pos.le, h.one]

theorem RateRange.predicted (h : RateRange k a P) :
    ∃ (r : ℕ) (θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 ∧
      (r : ℝ) + 1 ≤ (2 * (depthConstant + 1) + 3) * a ∧ log k ^ 10 / k ≤ P.predicted r θ := by
  obtain ⟨r, θ, ht, hr, hs⟩ := h.ready.prediction
  have hd := h.width.big.layers hr
  refine ⟨r, θ, ht, h.width.big.linear_layers hr, le_trans ?_ hs⟩
  have hl := h.width.lpos
  have hk := h.width.kpos
  have hδ : 0 < P.S := P.S_pos
  have hm := zero_lt_one.trans_le (P.factor_ge (b := 12 * a ^ 16) (by positivity))
  have hS : P.S ≤ k * (2 * log k) := by
    refine mul_le_mul ?_ h.rate_le P.pos.le hk.le
    rw [h.d]
    exact_mod_cast Nat.sub_le k 1
  apply (le_div_iff₀ (by positivity)).mpr
  let B := 20 * (1 + 12 * a ^ 16) * exp P.T * P.factor (12 * a ^ 16) ^ (r + 1)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  calc
    _ ≤ log k ^ 10 / k * (B * (k * (2 * log k))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hB) (by positivity)
    _ = B * 2 * log k ^ 11 := by field_simp
    _ ≤ exp (a ^ 16 - 2) * log k ^ 11 :=
      mul_le_mul_of_nonneg_right (h.overhead hd) (by positivity)
    _ = _ := by
      rw [h.width.l_eq, ← exp_nat_mul, ← exp_add]
      congr 1
      norm_num
      ring

end

end

end Papers.arxiv_2611_05981.SoftField
