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
import Papers.arxiv_2611_05981.OverlapNear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hamming ball size in Lemma 7.9

At the repair scale, the logarithm of the reciprocal radius parameter grows
at most as the seventh power of `log k`. The weighted cube count then fits
inside the exponential budget from the tree tolerance.
-/

namespace Papers.arxiv_2611_05981.Escape

public section

open Finset Filter Connectivity

variable {n k : ℕ}

/-- The closed Hamming ball used to test displacement of the walk. -/
@[expose] noncomputable def ball (k : ℕ) (ρ : ℝ) (z : Assignment n) : Finset (Assignment n) :=
  univ.filter fun y ↦ (hammingDist z y : ℝ) ≤ 8 * Real.log (1 / ρ) * n / k

private theorem log_repair_le (hk : 2 ≤ k) (hl : 1 ≤ Real.log k) :
    Real.log (1 / repairScale k) ≤ 200 * Real.log k ^ 7 := by
  rw [repairScale, ite_eq_left hk, one_div, inv_inv, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  have hceil := mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (show 0 ≤ Real.log k ^ 6 by positivity)).le (zero_le_one.trans hl)
  linarith only [hceil, le_self_pow₀ hl (show (7 : ℕ) ≠ 0 by decide)]

private theorem rate_le (hk : 2 ≤ k) (hl : 10000 ≤ Real.log k) :
    8 * Real.log (1 / repairScale k) * Real.log k / k + 1 / (k : ℝ) ≤
      treeTolerance k / 8 := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h1 : 1 ≤ Real.log k := by linarith
  have hlog := mul_le_mul_of_nonneg_right (log_repair_le hk h1) (zero_le_one.trans h1)
  have h10 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hl 2)
    (show 0 ≤ Real.log k ^ 8 by positivity)
  rw [treeTolerance, ite_eq_left hk]
  field_simp
  linarith only [hlog, h10, one_le_pow₀ h1 (n := 8)]

/-- The bound is uniform in both the dimension and the initial assignment. -/
theorem eventual_ball :
    ∀ᶠ k : ℕ in atTop, ∀ (n : ℕ) (z : Assignment n),
      ((ball k (repairScale k) z).card : ℝ) ≤ Real.exp (treeTolerance k / 8 * n) := by
  filter_upwards [eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 10000]
      with k hk hl
  intro n z
  refine (Weighted.hamming_count (by omega : 1 ≤ k) z
    (8 * Real.log (1 / repairScale k)) _ ?_).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (rate_le hk hl) (Nat.cast_nonneg n)))
  intro y hy
  rw [div_mul_eq_mul_div]
  exact (mem_filter.mp hy).2

end

end Papers.arxiv_2611_05981.Escape
