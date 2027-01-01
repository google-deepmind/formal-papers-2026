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

public import Papers.arxiv_2611_05981.ConnectivityReduction
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exponential rate for forcing counts in Lemma 7.11(ii)

After paying the cost of the one-clause moment, the threshold leaves a
factor of the fourth power of the repair scale per variable. This factor
will be used to sum over all variable sets.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Connectivity

variable {n k m : ℕ}

private theorem log_repair_le (hk : 2 ≤ k) (hl : 1 ≤ Real.log k) :
    -Real.log (repairScale k) ≤ 200 * Real.log k ^ 7 := by
  rw [repairScale, ite_eq_left hk, Real.log_inv, neg_neg, Real.log_pow, Nat.cast_mul,
    Nat.cast_ofNat]
  have hceil := mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (show 0 ≤ Real.log k ^ 6 by positivity)).le (zero_le_one.trans hl)
  linarith only [hceil, le_self_pow₀ hl (show (7 : ℕ) ≠ 0 by decide)]

private theorem density_le (hk : 2 ≤ k) (hl : 1 ≤ Real.log k) :
    repairDensity k ≤ 2 ^ k / (k : ℝ) * (3 * Real.log k) := by
  rw [repairDensity, ite_eq_left hk]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hp : 0 < Real.log k := zero_lt_one.trans_le hl
  have ht := Real.log_le_sub_one_of_pos hp
  have hc : (Real.log (Real.log k) + 1 / 2) / Real.log k ≤ 1 :=
    (div_le_one hp).mpr (by linarith)
  have hq : 0 ≤ 6 * Real.log (Real.log k) ^ 2 / Real.log k ^ 2 := by positivity
  linarith only [hl, ht, hc, hq]

/-- Uniform exponential rate from the density bound. -/
theorem forcing_rate (hk : 2 ≤ k) (hl : 10000 ≤ Real.log k) (hn : 0 < n)
    (hm : (m : ℝ) / n ≤ repairDensity k) (a : ℕ) :
    m * ((k : ℝ) * a / n / 2 ^ k * (Real.exp 1 - 1)) - Real.log k ^ 8 * a ≤
      -11 * (a : ℝ) + Real.log (repairScale k ^ 4) * a := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h1 : 1 ≤ Real.log k := by linarith
  have hp : 0 < Real.log k := zero_lt_one.trans_le h1
  have he : (m : ℝ) * ((k : ℝ) / n / 2 ^ k) ≤ 3 * Real.log k := by
    have hh := hm.trans (density_le hk h1)
    field_simp at hh ⊢
    linarith only [hh]
  have hc := mul_le_mul he (show Real.exp 1 - 1 ≤ 2 by linarith [Real.exp_one_lt_three])
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr zero_le_one)) (by positivity)
  have h8 := mul_le_mul_of_nonneg_right hl (show 0 ≤ Real.log k ^ 7 by positivity)
  have rate : 6 * Real.log k - Real.log k ^ 8 ≤ -11 + Real.log (repairScale k ^ 4) := by
    rw [Real.log_pow, Nat.cast_ofNat]
    linarith only [log_repair_le hk h1, h8, le_self_pow₀ h1 (show (7 : ℕ) ≠ 0 by decide),
      one_le_pow₀ h1 (n := 7)]
  rw [mul_div_right_comm, mul_div_right_comm _ (a : ℝ) _]
  linarith only [mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg a),
    mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg a)]

end

end Papers.arxiv_2611_05981.LocalRepair
