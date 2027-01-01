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

public import Papers.arxiv_2611_05981.OverlapBasic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar estimates for the overlap calculation in Appendix A

We absorb the fourth power of the normalized agreement sum into its square
exponential moment. This lets the same moment control the central range and
any remaining pairs with a sufficiently small exponential weight.
-/

namespace Papers.arxiv_2611_05981.Weighted

public section

open Finset Filter

variable {n k j : ℕ} {t X v a : ℝ}

/-- The coefficient `a_k` in the central overlap bound. -/
@[expose] noncomputable def centralScale (k : ℕ) : ℝ := 512 * (k : ℝ) ^ 2 * (7 / 8) ^ k

theorem eventual_centralScale :
    ∀ᶠ k : ℕ in atTop, centralScale k ≤ 1 / 1000000 := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one 2
    (show (0 : ℝ) ≤ 7 / 8 by norm_num) (by norm_num)
  filter_upwards [h.eventually_le_const (show (0 : ℝ) < 1 / 512000000 by norm_num)] with k hk
  unfold centralScale
  linarith

private theorem power_four (ht : 0 ≤ t) (ht' : t ≤ 3 / 4) (hj : 4 ≤ j) :
    t ^ j ≤ 4 * t ^ 4 * (3 / 4) ^ j := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [pow_add, pow_add]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht ht' l) (pow_nonneg ht 4)).trans ?_
  linarith only [show 0 ≤ t ^ 4 * (3 / 4) ^ l by positivity]

/-- The missing low degrees supply a fourth power, while the binomial sum
over the remaining degrees costs at most a factor of `(7/4)^k`. -/
theorem high_sum_le {H : ℕ → ℝ} (ht : 0 ≤ t) (ht' : t ≤ 3 / 4)
    (hH : ∀ i ≤ k, |H i| ≤ t ^ i) :
    |∑ j ∈ Icc 4 k, (k.choose j : ℝ) * H j| ≤ 4 * t ^ 4 * (7 / 4) ^ k := by
  rw [show (7 : ℝ) / 4 = 3 / 4 + 1 by norm_num, add_pow, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ j ∈ Icc 4 k,
    4 * t ^ 4 * ((3 / 4) ^ j * 1 ^ (k - j) * (k.choose j : ℝ))) ?_ ?_
  · refine sum_le_sum fun j hj ↦ ?_
    obtain ⟨hl, hu⟩ := mem_Icc.mp hj
    rw [abs_mul, Nat.abs_cast, one_pow, mul_one, ← mul_assoc, mul_comm (k.choose j : ℝ)]
    exact mul_le_mul_of_nonneg_right ((hH j hu).trans (power_four ht ht' hl)) (by positivity)
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
    exact fun j hj ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hj).2)

theorem energy_le (x y : Assignment n) : energy x y ≤ n := by
  by_cases hn : 0 < n
  · have h : |bias (agreement x y)| ≤ 1 := by
      rw [bias, ite_eq_left hn, abs_div, Nat.abs_cast, div_le_iff₀ (by positivity)]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      simp [abs_agreement]
    exact mul_le_of_le_one_right (Nat.cast_nonneg n)
      (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h)
  · simp [energy, Nat.eq_zero_of_not_pos hn]

private theorem square_factor (hX : 0 ≤ X) : X ^ 2 + 1 ≤ 129 * Real.exp (X / 8) := by
  have h := Real.pow_div_factorial_le_exp (X / 8) (by positivity) 2
  norm_num [Nat.factorial] at h
  linarith only [h, Real.one_le_exp_iff.mpr (show 0 ≤ X / 8 by positivity)]

private theorem exp_sub_one (v : ℝ) : Real.exp v - 1 ≤ v * Real.exp v := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-v)) (Real.exp_pos v).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  linarith

/-- Absorb the polynomial in the central estimate into an exponential at
one quarter of the squared normalized agreement. -/
theorem central_exp (hn : 1 ≤ (n : ℝ)) (hX : 0 ≤ X) (hX' : X ≤ n)
    (ha' : a ≤ 1 / 1000000)
    (hv : v ≤ a * (X ^ 2 + 1) / n) :
    Real.exp v - 1 ≤ 1 / (2000 * n) * Real.exp (X / 4) := by
  have hn' : 0 < (n : ℝ) := by linarith
  have hh : v ≤ X / 8 + 1 := by
    refine hv.trans ((div_le_iff₀ hn').mpr ?_)
    have h1 := mul_le_mul_of_nonneg_right (show a ≤ 1 / 8 by linarith)
      (show 0 ≤ X ^ 2 + 1 by positivity)
    linarith only [h1, mul_le_mul_of_nonneg_left hX' hX, hn]
  have he : Real.exp v ≤ Real.exp (X / 8) * 3 := by
    refine (Real.exp_monotone hh).trans ?_
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le (Real.exp_pos _).le
  refine (exp_sub_one v).trans ?_
  have hpoly := mul_le_mul ha' (square_factor hX) (by positivity) (by positivity)
  refine (mul_le_mul (hv.trans (div_le_div_of_nonneg_right hpoly hn'.le)) he
    (Real.exp_pos _).le (by positivity)).trans ?_
  rw [show X / 4 = X / 8 + X / 8 by ring, Real.exp_add]
  field_simp
  norm_num

/-- An exponentially small contribution on pairs with large agreement bias. -/
theorem far_exp (hn : 4096000 ≤ (n : ℝ)) (hX : (n : ℝ) / 4 ≤ X) (hv : v ≤ n / 32) :
    Real.exp v - 1 ≤ 1 / (2000 * n) * Real.exp (X / 4) := by
  have hn' : 0 < (n : ℝ) := by linarith
  have hq := Real.pow_div_factorial_le_exp (n / (32 : ℝ)) (by positivity) 2
  norm_num [Nat.factorial] at hq
  have he : 2000 * (n : ℝ) ≤ Real.exp (n / (32 : ℝ)) := by
    linarith only [hq, mul_le_mul_of_nonneg_right hn hn'.le]
  refine (sub_le_self _ zero_le_one).trans ?_
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_monotone (by linarith)

end

end Papers.arxiv_2611_05981.Weighted
