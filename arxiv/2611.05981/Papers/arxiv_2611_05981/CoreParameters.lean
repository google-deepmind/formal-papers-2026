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

public import Papers.arxiv_2611_05981.ForcingDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Parameters for the star core comparison
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

open ForcingDrift Filter

variable {k n s : ℕ} {a : ℝ}

/-- Comparison fraction r of deleted variables. -/
@[expose] def fraction (k : ℕ) := 1 / ForcingDrift.factor k

/-- Comparison intensity x. -/
@[expose] def level (k : ℕ) := log (ForcingDrift.factor k)

/-- Deviation of one empirical frequency. -/
@[expose] def margin (k : ℕ) := 1 / (k : ℝ) ^ 6

/-- The numerical condition in Section 5.2. -/
@[expose] def Supercritical (k : ℕ) (a : ℝ) :=
  a ≤ k ∧ level k + 4 * eps k ≤ a * (1 - fraction k) ^ (k - 1)

theorem base_big (hk : Large k) : 1000 ≤ base k := by
  unfold base
  linarith only [hk.hl, hk.hb]

theorem base_pos (hk : Large k) : 0 < base k := lt_of_lt_of_le (by norm_num) (base_big hk)

theorem base_le (hk : Large k) : base k ≤ k := by
  unfold base
  nlinarith only [hk.hl, hk.hbl, hk.hlk]

theorem eps_bounds (hk : Large k) : 1 / (k : ℝ) ≤ eps k ∧ eps k ≤ 1 / 1000 := by
  have hp := hk.kpos
  have hl := hk.lpos
  constructor
  · rw [eps, div_le_div_iff₀ hp (by positivity)]
    nlinarith only [hk.hlk, mul_le_mul_of_nonneg_right
      (show 1 ≤ log (log k) ^ 2 by nlinarith only [hk.hb]) hp.le]
  · rw [← delta_sq]
    nlinarith only [hk.delta_pos, hk.delta_le]

theorem fraction_pos (hk : Large k) : 0 < fraction k := one_div_pos.mpr hk.factor_pos

theorem fraction_lower (hk : Large k) : 1 / (k : ℝ) ^ 2 ≤ fraction k :=
  one_div_le_one_div_of_le hk.factor_pos (by
    rw [ForcingDrift.factor, sq]
    exact mul_le_mul_of_nonneg_left (base_le hk) hk.kpos.le)

theorem fraction_upper (hk : Large k) : fraction k ≤ 1 / (1000 * (k : ℝ)) := by
  have hp := hk.kpos
  exact one_div_le_one_div_of_le (by positivity)
    ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left (base_big hk) hp.le))

theorem fraction_half (hk : Large k) : fraction k ≤ 1 / 2 := by
  have hp : 2 ≤ (k : ℝ) := by exact_mod_cast hk.hk
  exact (fraction_upper hk).trans (one_div_le_one_div_of_le (by norm_num) (by linarith))

theorem exp_level (hk : Large k) : exp (-level k) = fraction k := by
  rw [level, exp_neg, exp_log hk.factor_pos, fraction, one_div]

theorem level_bounds (hk : Large k) :
    base k ≤ level k ∧ level k ≤ base k + ForcingDrift.delta k := by
  have h := hk.lpos
  have he : base k = log k * (1 + ForcingDrift.delta k) := by
    unfold base ForcingDrift.delta
    field_simp
  have ht : 0 < 1 + ForcingDrift.delta k := add_pos zero_lt_one hk.delta_pos
  rw [level, ForcingDrift.factor, log_mul hk.kpos.ne' (base_pos hk).ne',
    he, log_mul h.ne' ht.ne', ← he, base]
  have hh := log_nonneg (le_add_of_nonneg_right hk.delta_pos.le)
  constructor <;> linarith only [hh, log_le_sub_one_of_pos ht]

end

end

end Papers.arxiv_2611_05981.CoreLaw
