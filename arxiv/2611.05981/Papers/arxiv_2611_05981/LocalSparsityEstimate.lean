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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential estimate for local sparsity

In the proof of Lemma 7.6, put `L = log (n/a)`. The prescribed sparsity radius forces
`L ≥ 100`. For widths at least sixteen, the negative exponent absorbs six copies of
`log n = L + log a`. This yields a single summable estimate across all set sizes.
-/

namespace Papers.arxiv_2611_05981

public section

namespace LocalSparsity

open Finset

variable {a k m n : ℕ}

/-- Bound the number of choices of an `a`-set by retaining one binomial term. -/
theorem choices (ha : 0 < (a : ℝ)) (hn : 0 < (n : ℝ)) (han : a ≤ n) :
    (n.choose a : ℝ) ≤ Real.exp (a + (a : ℝ) * Real.log (n / (a : ℝ))) := by
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (div_pos hn ha),
    ← div_le_iff₀ (by positivity), div_eq_mul_inv, ← inv_pow, inv_div]
  calc
    _ = ((a : ℝ) / n) ^ a * 1 ^ (n - a) * n.choose a := by rw [one_pow, mul_one, mul_comm]
    _ ≤ ((a : ℝ) / n + 1) ^ n := by
      rw [add_pow]
      exact single_le_sum (f := fun i => ((a : ℝ) / n) ^ i * 1 ^ (n - i) * n.choose i)
        (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le han))
    _ ≤ Real.exp ((a : ℝ) / n) ^ n :=
      pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
    _ = _ := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hn.ne']

private theorem ratio_large (hk : (16 : ℝ) ≤ k) (ha : 0 < (a : ℝ))
    (hsmall : (a : ℝ) ≤ ((k : ℝ) ^ (100 * ⌈Real.log k ^ 6⌉₊))⁻¹ * n) :
    100 ≤ Real.log (n / (a : ℝ)) := by
  have hk0 : (0 : ℝ) < k := by linarith
  have hlog : 1 ≤ Real.log k :=
    (Real.le_log_iff_exp_le hk0).mpr (by linarith [Real.exp_one_lt_three])
  have hp : 0 < Real.log k := by linarith
  have hc : (1 : ℝ) ≤ ⌈Real.log k ^ 6⌉₊ := by
    exact_mod_cast (Nat.ceil_pos.mpr (pow_pos hp 6))
  have hpow : 0 < (k : ℝ) ^ (100 * ⌈Real.log k ^ 6⌉₊) := by positivity
  rw [inv_mul_eq_div, le_div_iff₀ hpow, mul_comm] at hsmall
  have h := Real.log_le_log hpow ((le_div_iff₀ ha).mpr hsmall)
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h
  exact le_trans (by nlinarith [one_le_mul_of_one_le_of_one_le hc hlog]) h

private theorem log_tilt {L : ℝ} (hL : 100 ≤ L) (hk : (16 : ℝ) ≤ k) :
    7 / 8 * k * L ≤ (k : ℝ) * L - (L + k * Real.log 2) := by
  have h1 := mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ L by linarith)
  have h2 := mul_nonneg (sub_nonneg.mpr hL) (show 0 ≤ (k : ℝ) by linarith)
  have h3 := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
    (show 0 ≤ (k : ℝ) by linarith)
  linarith only [h1, h2, h3]

private theorem final_exponent {L t : ℝ} (hk : (0 : ℝ) < k) (ha : (16 : ℝ) ≤ a)
    (hL : 100 ≤ L) (he : Real.log n = L + Real.log a)
    (ht : 7 / 8 * k * L ≤ Real.log t) :
    (a : ℝ) + a * L + a - Real.log t * (2 * a / k) ≤ -(6 * Real.log n) := by
  have ht' : 7 / 4 * a * L ≤ Real.log t * (2 * a / k) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (by positivity))
    exact le_of_eq (by field_simp; ring)
  have h1 := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ L by linarith)
  have h2 := mul_nonneg (sub_nonneg.mpr hL) (Nat.cast_nonneg a : (0 : ℝ) ≤ a)
  linarith only [he, h1, h2, ht', Real.log_le_self (Nat.cast_nonneg a)]

private theorem tilted_moment (ha : (0 : ℝ) < a) (hn : (0 : ℝ) < n)
    (hm : m ≤ 2 ^ k * n) {t : ℝ} (ht : 1 ≤ t)
    (he : t = ((n : ℝ) / a) ^ k / ((n / (a : ℝ)) * 2 ^ k)) :
    (1 + (t - 1) * ((a : ℝ) / n) ^ k) ^ m ≤ Real.exp a := by
  have hd := sub_nonneg.mpr ht
  rw [add_comm]
  refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have hm' : (m : ℝ) ≤ 2 ^ k * n := by exact_mod_cast hm
  refine (mul_le_mul hm' (mul_le_mul_of_nonneg_right (sub_le_self t zero_le_one)
    (by positivity)) (by positivity) (by positivity)).trans ?_
  rw [he, div_pow, div_pow]
  exact le_of_eq (by field_simp)

/-- A single exponential tilt per size bounds its contribution to the union bound. -/
theorem layer_estimate (hk : 16 ≤ k) (hka : k ≤ a) (han : a ≤ n) (hm : m ≤ 2 ^ k * n)
    (hsmall : (a : ℝ) ≤ ((k : ℝ) ^ (100 * ⌈Real.log k ^ 6⌉₊))⁻¹ * n) :
    ∃ t : ℝ, 1 ≤ t ∧ (n.choose a : ℝ) *
      ((1 + (t - 1) * ((a : ℝ) / n) ^ k) ^ m / Real.exp (Real.log t * (2 * a / k))) ≤
      1 / (n : ℝ) ^ 6 := by
  have hk' : (16 : ℝ) ≤ k := by exact_mod_cast hk
  have ha' : (16 : ℝ) ≤ a := by exact_mod_cast hk.trans hka
  have ha : (0 : ℝ) < a := by linarith
  have hn := ha.trans_le (Nat.cast_le.mpr han)
  have hL := ratio_large hk' ha hsmall
  let t : ℝ := ((n : ℝ) / a) ^ k / ((n / (a : ℝ)) * 2 ^ k)
  have ht0 : 0 < t := by unfold t; positivity
  have hlog : 7 / 8 * k * Real.log (n / (a : ℝ)) ≤ Real.log t := by
    unfold t
    conv_rhs => rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_pow, Real.log_pow]
    exact log_tilt hL hk'
  have ht : 1 ≤ t := by
    rw [← Real.exp_log ht0, Real.one_le_exp_iff]
    have : 0 ≤ Real.log (n / (a : ℝ)) := by linarith
    exact le_trans (by positivity) hlog
  refine ⟨t, ht, ?_⟩
  rw [← mul_div_assoc]
  refine (div_le_div_of_nonneg_right (mul_le_mul (choices ha hn han)
    (tilted_moment ha hn hm ht rfl) (pow_nonneg (by
      have := sub_nonneg.mpr ht
      positivity) _) (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_sub]
  have he : Real.log n = Real.log (n / (a : ℝ)) + Real.log a := by
    rw [Real.log_div hn.ne' ha.ne', sub_add_cancel]
  refine (Real.exp_monotone (final_exponent (by linarith) ha' hL he hlog)).trans ?_
  rw [Real.exp_neg, ← Nat.cast_ofNat (n := 6), Real.exp_nat_mul, Real.exp_log hn, one_div]

end LocalSparsity

end

end Papers.arxiv_2611_05981
