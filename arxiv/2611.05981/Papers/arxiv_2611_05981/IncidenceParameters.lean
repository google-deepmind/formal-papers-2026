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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prefix parameters for the incidence estimate

The floor in the prefix length reduces the rate at which variables are forced.
We keep the factor `2^k / (2^k - 1)` in the upper bound for that rate and show
that it costs at most one additive unit for every width at least sixteen.
-/

namespace Papers.arxiv_2611_05981

public section

namespace AuxiliaryCore

open Filter

/-- The number `m₀` of clauses in the lowest-density prefix of Section 8. The formula
is used for `2 ≤ k`, where both logarithms and the denominator are defined. -/
@[expose] noncomputable def prefixCount (k n : ℕ) : ℕ :=
  if k < 2 then 0 else
    ⌊(2 : ℝ) ^ k / k * (Real.log k + Real.log (Real.log k) + Real.log (34 / 13)) * n⌋₊

/-- The quantity `N = n exp(-λ)` for the Poissonized planted law in Section 8. -/
@[expose] noncomputable def expectedUnforced (k n : ℕ) : ℝ :=
  if k < 2 ∨ n = 0 then 0 else
    n * Real.exp (-(k * (prefixCount k n : ℝ) / (n * ((2 : ℝ) ^ k - 1))))

variable {k n : ℕ}

private theorem power_bound (hk : 16 ≤ k) : 2 * (k : ℝ) + 1 ≤ 2 ^ k := by
  suffices h : 2 * k + 1 ≤ 2 ^ k by exact_mod_cast h
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    omega

private theorem offset_bounds {a : ℝ} (ha : 16 ≤ a) :
    0 ≤ Real.log a + Real.log (Real.log a) + Real.log (34 / 13) ∧
    Real.log a + Real.log (Real.log a) + Real.log (34 / 13) ≤ 2 * Real.log a := by
  have ha' : 0 < a := by linarith
  have hl : 1 ≤ Real.log a := (Real.le_log_iff_exp_le ha').mpr
    (by linarith [Real.exp_one_lt_three])
  have hl' : 0 < Real.log a := by linarith
  constructor
  · exact add_nonneg (add_nonneg hl'.le (Real.log_nonneg hl)) (Real.log_nonneg (by norm_num))
  have hq := Real.log_le_sub_one_of_pos (show 0 < a / 4 by positivity)
  rw [Real.log_div ha'.ne' (by norm_num)] at hq
  have hb := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
  have hc : Real.log a * (34 / 13) ≤ a := by linarith
  have h := Real.log_le_log (by positivity) hc
  rw [Real.log_mul hl'.ne' (by norm_num)] at h
  linarith

/-- The parameter estimates in the proof of Lemma 8.8. These bounds hold uniformly for all
`n ≥ k ≥ 16`, without an asymptotic error term. -/
theorem parameters_of_width (hk : 16 ≤ k) (hkn : k ≤ n) :
    (prefixCount k n : ℝ) ≤ (2 : ℝ) ^ k / k * (2 * Real.log k) * n ∧
    (n : ℝ) / (8 * k * Real.log k) ≤ expectedUnforced k n := by
  have hk' : (16 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl : 0 < Real.log k := Real.log_pos (by linarith)
  have hpow := power_bound hk
  have hd : 0 < (2 : ℝ) ^ k - 1 := by linarith
  let t := Real.log k + Real.log (Real.log k) + Real.log (34 / 13)
  obtain ⟨ht0, ht⟩ := offset_bounds hk'
  have hp : (prefixCount k n : ℝ) ≤ (2 : ℝ) ^ k / k * t * n := by
    rw [prefixCount, ite_eq_right (show ¬ k < 2 by omega)]
    exact Nat.floor_le (mul_nonneg (mul_nonneg (by positivity) ht0) hn0.le)
  constructor
  · exact hp.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht (by positivity)) hn0.le)
  have ht' : t ≤ (2 : ℝ) ^ k - 1 := by
    exact ht.trans (by linarith [Real.log_le_self hk0.le])
  have hrate : k * (prefixCount k n : ℝ) / (n * ((2 : ℝ) ^ k - 1)) ≤ t + 1 := by
    apply (div_le_iff₀ (mul_pos hn0 hd)).mpr
    calc
      _ ≤ (k : ℝ) * ((2 : ℝ) ^ k / k * t * n) := mul_le_mul_of_nonneg_left hp hk0.le
      _ = (2 : ℝ) ^ k * t * n := by field_simp
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right ht' hn0.le]
  have he : Real.exp (t + 1) ≤ 8 * k * Real.log k := by
    unfold t
    rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hk0, Real.exp_log hl,
      Real.exp_log (by norm_num)]
    have h3 := mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le
      (show 0 ≤ (k : ℝ) * Real.log k * (34 / 13) by positivity)
    linarith [mul_pos hk0 hl]
  rw [expectedUnforced, ite_eq_right (show ¬ (k < 2 ∨ n = 0) by omega),
    Real.exp_neg, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    (inv_anti₀ (Real.exp_pos _) ((Real.exp_le_exp.mpr hrate).trans he)) hn0.le

/-- A version with slack, convenient for use with the incidence probability bound. -/
theorem eventual_parameters : ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k ≤ n →
    (prefixCount k n : ℝ) ≤ (2 : ℝ) ^ k / k * (3 * Real.log k) * n ∧
    (n : ℝ) / (16 * k * Real.log k) ≤ expectedUnforced k n := by
  filter_upwards [eventually_ge_atTop 16] with k hk n hkn
  obtain ⟨hp, hu⟩ := parameters_of_width hk hkn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hl : 0 < Real.log k := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  constructor
  · exact hp.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity))
  · exact le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hk0.le) hl.le)) hu

/-- The complementary bound on `N` stated immediately before Lemma 8.8.
Here the loss of one clause from rounding is covered by `k ≤ n log k`. -/
theorem expectedUnforced_le (hk : 40 ≤ k) (hkn : k ≤ n) :
    expectedUnforced k n ≤ (n : ℝ) / 40 := by
  have hk' : (40 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hk0 : (0 : ℝ) < k := by linarith
  have hn0 := hk0.trans_le hkn'
  have hpow := power_bound (show 16 ≤ k by omega)
  have hd : 0 < (2 : ℝ) ^ k - 1 := by linarith
  have hl : 1 ≤ Real.log k :=
    (Real.le_log_iff_exp_le hk0).mpr (by linarith [Real.exp_one_lt_three])
  have ht : Real.log k ≤ Real.log k + Real.log (Real.log k) + Real.log (34 / 13) := by
    linarith [Real.log_nonneg hl, Real.log_nonneg (show (1 : ℝ) ≤ 34 / 13 by norm_num)]
  have hp : (2 : ℝ) ^ k / k * Real.log k * n ≤ (prefixCount k n : ℝ) + 1 := by
    rw [prefixCount, ite_eq_right (show ¬ k < 2 by omega)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity))
      hn0.le).trans (Nat.lt_floor_add_one _).le
  have hrate : Real.log k ≤ k * (prefixCount k n : ℝ) / (n * ((2 : ℝ) ^ k - 1)) := by
    apply (le_div_iff₀ (mul_pos hn0 hd)).mpr
    have hr := mul_le_mul_of_nonneg_left hp hk0.le
    rw [show (k : ℝ) * ((2 : ℝ) ^ k / k * Real.log k * n) =
      (2 : ℝ) ^ k * Real.log k * n by field_simp] at hr
    linarith [mul_le_mul_of_nonneg_right hl hn0.le]
  rw [expectedUnforced, ite_eq_right (show ¬ (k < 2 ∨ n = 0) by omega),
    Real.exp_neg, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num)
    (hk'.trans ((Real.log_le_iff_le_exp hk0).mp hrate))) hn0.le

end AuxiliaryCore

end

end Papers.arxiv_2611_05981
