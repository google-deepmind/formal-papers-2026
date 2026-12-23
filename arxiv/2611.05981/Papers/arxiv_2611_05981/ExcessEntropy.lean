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

public import Papers.arxiv_2611_05981.ExcessScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paying for the union over variable sets
-/

namespace Papers.arxiv_2611_05981.Excess

public section

noncomputable section

open Finset Real Obstruction Augmentation

variable {n k j : ℕ}

theorem label_choices (hk : Scale k) (hj : 0 < j) (n : ℕ) :
    (n.choose j : ℝ) ≤ boost n k j ^ j * ((k : ℝ) ^ 3) ^ j * exp j := by
  have hp := hk.kpos
  apply le_of_mul_le_mul_right _ (pow_pos (Nat.cast_pos.mpr hj : (0 : ℝ) < j) j)
  refine (choose_mul_exp n j (Nat.cast_nonneg _)).trans_eq ?_
  rw [mul_right_comm _ (exp _), ← mul_pow, ← mul_pow]
  have he : boost n k j * (k : ℝ) ^ 3 * j = n := by unfold boost; field_simp
  rw [he]

theorem weighted_choices (hk : Scale k) (hj : 0 < j) (n : ℕ) :
    (n.choose j : ℝ) * (2 ^ j * exp (2 * j)) ≤
      boost n k j ^ (j - 1) * n * exp ((3 * log k + 4) * j) := by
  have hp := hk.kpos
  have hb : boost n k j ≤ n := by
    have h₁ : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by have := hk.hk; omega)
    exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ h₁) (by exact_mod_cast hj))
  have ha : 0 ≤ boost n k j := by unfold boost; positivity
  have hle : boost n k j ^ j ≤ boost n k j ^ (j - 1) * n :=
    calc
      _ = boost n k j ^ (j - 1) * boost n k j := by rw [← pow_succ, Nat.sub_add_cancel hj]
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  have hc := (label_choices hk hj n).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle
      (by positivity : 0 ≤ ((k : ℝ) ^ 3) ^ j)) (exp_pos _).le)
  have h₂ : (2 : ℝ) ^ j ≤ exp j := by
    have hh : (2 : ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
    simpa only [← exp_nat_mul, mul_one] using pow_le_pow_left₀ (by norm_num) hh j
  refine (mul_le_mul hc (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le)
    (by positivity) (by positivity)).trans_eq ?_
  have he : ((k : ℝ) ^ 3) ^ j = exp (j * (3 * log k)) := by
    rw [exp_nat_mul, ← Nat.cast_ofNat (R := ℝ) (n := 3), exp_nat_mul, exp_log hp]
  rw [he, mul_assoc _ (exp (j * (3 * log k))), mul_assoc, ← exp_add, ← exp_add, ← exp_add]
  congr 2
  ring

theorem entropy_gap (hk : Scale k) (hn : 0 < n) (hl : (j : ℝ) ≤ sizeLimit n k) :
    7 * log n + (3 * log k + 4) * j ≤ threshold k * (log n / 2) := by
  have hn' := log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  have hp := hk.lpos
  have he : 7 + (3 * log k + 4) * (32 * log k ^ 5) ≤ 256 * log k ^ 6 / 2 := by
    have hh := mul_le_mul_of_nonneg_right hk.hl (pow_nonneg hp.le 5)
    have hu : 1 ≤ log k ^ 5 := one_le_pow₀ (by linarith only [hk.hl])
    linarith only [hh, hu]
  have ht : 256 * log k ^ 6 ≤ threshold k := Nat.le_ceil _
  unfold sizeLimit at hl
  linarith only [mul_le_mul_of_nonneg_right he hn',
    mul_le_mul_of_nonneg_left hl (show 0 ≤ 3 * log k + 4 by positivity),
    mul_le_mul_of_nonneg_right ht hn']

theorem count_absorb (hk : Scale k) (hn : 0 < n) (hl : (j : ℝ) ≤ sizeLimit n k) :
    n * exp ((3 * log k + 4) * j) * (n : ℝ) ^ 6 ≤ sqrt n ^ threshold k := by
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← exp_log (pow_pos (sqrt_pos.mpr hp) _), log_pow, log_sqrt hp.le]
  refine le_trans ?_ (exp_monotone (entropy_gap hk hn hl))
  rw [exp_add, mul_comm 7, show log n * 7 = (↑(7 : ℕ) : ℝ) * log n by push_cast; ring,
    exp_nat_mul, exp_log hp]
  exact le_of_eq (by ring)

end

end

end Papers.arxiv_2611_05981.Excess
