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

public import Papers.arxiv_2611_05981.RepairHighMark
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential budget for the high-degree cost in Lemma 3.3

The degree moment is evaluated at four. Half of its exponential weight
pays for the degree itself and the other half pays for the bounded
neighborhood and the Poisson exponent.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset ForcingDrift

variable {k n m r : ℕ}

/-- Cost multiplier of the degree moment after allowing for every possible
root within the tested radius. -/
@[expose] noncomputable def highFactor (k r : ℕ) : ℝ :=
  (1 + (k : ℝ)) * ballBound k (k ^ 4) (r + 1) / 2 ^ (k ^ 4)

theorem highFactor_nonneg (k r : ℕ) : 0 ≤ highFactor k r := by
  unfold highFactor
  positivity

private theorem volume (hk : 2 ≤ k) (r : ℕ) :
    ballBound k (k ^ 4) (r + 1) ≤ k ^ (6 * (r + 3)) := by
  have ht : r + 3 ≤ k ^ (r + 3) :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hk _)
  unfold ballBound
  rw [← pow_succ']
  calc
    _ ≤ ∑ _i ∈ range (r + 3), (k ^ 5) ^ (r + 3) :=
      sum_le_sum fun i hi ↦ Nat.pow_le_pow_right (by positivity) (mem_range.mp hi).le
    _ = (r + 3) * (k ^ 5) ^ (r + 3) := by simp
    _ ≤ k ^ (r + 3) * (k ^ 5) ^ (r + 3) := Nat.mul_le_mul_right _ ht
    _ = k ^ ((r + 3) + 5 * (r + 3)) := by rw [pow_add k (r + 3), pow_mul]
    _ = _ := by congr 1; omega

private theorem exponent_budget (hk : Large k) (hr : (r : ℝ) ≤ 26 * Real.log k) :
    k + 6 * ((r : ℝ) + 3) * Real.log k + 6 * k * Real.log k -
      (k : ℝ) ^ 4 * Real.log 2 ≤ -63 := by
  have he := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)
  rw [Real.log_inv] at he
  have h2 : 1 / 2 ≤ Real.log 2 := by linarith only [he]
  have hL := hk.lpos
  have hlog : Real.log k ≤ k := by linarith only [Real.log_le_sub_one_of_pos hk.kpos]
  have ht : 1000 ≤ (k : ℝ) := hk.hl.trans hlog
  have hs : 1000 ≤ (k : ℝ) ^ 2 := by nlinarith only [ht]
  linarith only [mul_le_mul_of_nonneg_right hr hL.le, hk.hlk, hlog, ht,
    mul_le_mul_of_nonneg_left hlog hk.kpos.le, mul_le_mul_of_nonneg_right ht hk.kpos.le,
    mul_le_mul_of_nonneg_right hs (sq_nonneg (k : ℝ)),
    mul_le_mul_of_nonneg_right h2 (show 0 ≤ (k : ℝ) ^ 4 by positivity)]

private theorem scalar_budget (hk : Large k) (hr : (r : ℝ) ≤ 26 * Real.log k) :
    highFactor k r * Real.exp (6 * k * Real.log k) ≤ 1 / 64 := by
  have h1 : 1 + (k : ℝ) ≤ Real.exp k := by rw [add_comm]; exact Real.add_one_le_exp _
  have h2 : (ballBound k (k ^ 4) (r + 1) : ℝ) ≤
      Real.exp (6 * ((r : ℝ) + 3) * Real.log k) := by
    have h := Nat.cast_le (α := ℝ) |>.mpr (volume hk.hk r)
    rw [Nat.cast_pow, ← Real.exp_log (pow_pos hk.kpos _), Real.log_pow, Nat.cast_mul,
      Nat.cast_add, Nat.cast_ofNat, Nat.cast_ofNat] at h
    exact h
  have h3 : (2 : ℝ) ^ (k ^ 4) = Real.exp ((k : ℝ) ^ 4 * Real.log 2) := by
    rw [← Nat.cast_pow, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  unfold highFactor
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul h1 h2 (Nat.cast_nonneg _) (Real.exp_pos _).le) (by positivity))
      (Real.exp_pos _).le).trans ?_
  rw [h3, div_mul_eq_mul_div, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
  refine (Real.exp_monotone (exponent_budget hk hr)).trans ?_
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (by linarith only [Real.add_one_le_exp 63])

theorem high_budget (hk : Large k) (hkn : k ≤ n) (hm : (m : ℝ) / n ≤ repairDensity k)
    (z : Assignment n) (u : Fin n) (hr : (r : ℝ) ≤ 26 * Real.log k) :
    highFactor k r * Real.exp (m * (degreePGF hkn z u - 1)) ≤ 1 / 64 := by
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_monotone ?_)
    (highFactor_nonneg k r)) (scalar_budget hk hr)
  have hn : 0 < n := (Nat.zero_lt_of_lt u.isLt)
  have ht := (hk.mean_of_density hn hm).trans hk.mean_le
  have hh := degreePGF_rate (m := m) (by have := hk.hk; omega) hkn z u
  linarith only [hh, mul_le_mul_of_nonneg_left ht hk.kpos.le]

end

end Papers.arxiv_2611_05981.LocalRepair
