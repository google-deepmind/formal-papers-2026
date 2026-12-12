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

public import Papers.arxiv_2611_05981.EscapeRates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The concentration scale of the local flow observable

The intensity after padding is `k² + 1` per variable. Even at depth
`⌈(log k)⁶⌉` the Lipschitz constant fits within the reciprocal repair scale.
The resulting tail bound suffices for the exceptional mass in Lemma 7.9.
-/

namespace Papers.arxiv_2611_05981.Escape

public section

open Filter Finset Connectivity

variable {n k L : ℕ}

/-- Upper bound on the insertion cost of bounded root scores in Lemma 4.11. -/
theorem score_cost (hk : 2 ≤ k) (hL : L ≤ ⌈Real.log k ^ 6⌉₊) :
    ((2 * k * ballBound k (k ^ 4) L : ℕ) : ℝ) ≤ (repairScale k)⁻¹ := by
  rw [repairScale, ite_eq_left hk, inv_inv]
  let q := ⌈Real.log k ^ 6⌉₊
  have hq : 0 < q := Nat.ceil_pos.mpr (pow_pos (Real.log_pos (by exact_mod_cast hk)) 6)
  have hs : ballBound k (k ^ 4) L ≤ (L + 2) * (k ^ 5) ^ (L + 2) := by
    unfold ballBound
    rw [← pow_succ']
    calc
      _ ≤ ∑ _i ∈ range (L + 2), (k ^ 5) ^ (L + 2) :=
        sum_le_sum fun i hi ↦ Nat.pow_le_pow_right (by positivity) (mem_range.mp hi).le
      _ = _ := by simp
  have ht : L + 2 ≤ k ^ (L + 2) :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hk _)
  have hc : 2 * k * ballBound k (k ^ 4) L ≤ k ^ (100 * q) := by
    calc
      _ ≤ k * k * (k ^ (L + 2) * (k ^ 5) ^ (L + 2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hk) (hs.trans (Nat.mul_le_mul_right _ ht))
      _ = k ^ (2 + ((L + 2) + 5 * (L + 2))) := by
        rw [pow_add k 2, pow_two k, pow_add k (L + 2), pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by change L ≤ q at hL; omega)
  exact_mod_cast hc

theorem inverse_le_tolerance (hk : 2 ≤ k) (hl : 2 ≤ Real.log k) :
    1 / (k : ℝ) ≤ treeTolerance k := by
  rw [treeTolerance, ite_eq_left hk]
  have hk0 : 0 < (k : ℝ) := by positivity
  have he := pow_le_pow_left₀ (by norm_num) hl 10
  field_simp
  linarith only [he]

private theorem exponent_rate (hk : 128 ≤ k) {ρ : ℝ} (hp : 0 < ρ) (hb : ρ ≤ 1 / (k : ℝ)) :
    20 * ρ ^ 8 ≤ (1 / (k : ℝ)) ^ 2 / (128 * ((k : ℝ) ^ 2 + 1 + 1) * ρ⁻¹ ^ 2) := by
  have hk' : (128 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k : ℝ) := by positivity
  have hk2 : (128 : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hk' 2
  have haux : 2560 * ((k : ℝ) ^ 2 + 1 + 1) ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ 2 := by
    nlinarith only [hk2, mul_le_mul_of_nonneg_left hk2 (sq_nonneg (k : ℝ))]
  have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hb 6)
    (show 0 ≤ 2560 * ((k : ℝ) ^ 2 + 1 + 1) * k ^ 2 by positivity)
  field_simp at hs ⊢
  nlinarith only [hs, haux]

/-- Absorb the prefactor three after fixing the width. -/
theorem score_rate (hk : 128 ≤ k) :
    ∀ᶠ n : ℕ in atTop,
      3 * Real.exp (-((1 / (k : ℝ)) ^ 2 * n) /
        (128 * ((k : ℝ) ^ 2 + 1 + 1) * (repairScale k)⁻¹ ^ 2)) ≤
          Real.exp (-10 * repairScale k ^ 8 * n) := by
  obtain ⟨hp, hb, _⟩ := repairScale_bounds (k := k) (by omega)
  have he := exponent_rate hk hp hb
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (Real.log 3 / (10 * repairScale k ^ 8))] with n hn
  have hl := (div_le_iff₀' (by positivity)).mp hn
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3), ← Real.exp_add]
  apply Real.exp_monotone
  rw [neg_div, mul_div_right_comm]
  linarith only [hl, mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n)]

end

end Papers.arxiv_2611_05981.Escape
