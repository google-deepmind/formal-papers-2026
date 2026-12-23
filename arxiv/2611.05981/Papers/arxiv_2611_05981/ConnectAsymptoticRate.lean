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

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Comparing exponential rates in the proof of Theorem 1.1

At all densities `m / n ≤ 2 ^ k`, the costs of the Poisson comparison, the two
solution-count factors, and the overlap correction have total rate at most
`(4 + 2 * k ^ 3) / 2 ^ k + 2 * (2 / 3) ^ k`. This falls below half of `ρ ^ 10`
for all sufficiently large widths, with the ceiling in §7 retained.
-/

namespace Papers.arxiv_2611_05981.ConnectAsymptotic

public section

open Filter
open scoped Topology

private theorem eventual_log_seventh :
    ∀ᶠ k : ℕ in atTop, 2020 * Real.log k ^ 7 ≤ -Real.log (2 / 3) * k := by
  have ht : Tendsto (fun k : ℕ => 2020 * Real.log k ^ 7 / k) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_one, Real.rpow_natCast,
      ← mul_div_assoc, mul_zero] using
      (((isLittleO_log_rpow_rpow_atTop ((7 : ℕ) : ℝ) zero_lt_one).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul 2020)
  have hp : 0 < -Real.log (2 / 3) := neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
  filter_upwards [ht.eventually_le_const hp, eventually_gt_atTop 0] with k h hk
  exact (div_le_iff₀ (by positivity)).mp h

private theorem log_cost {x : ℝ} (hx : 1 ≤ x) :
    Real.log 16 + 3 * x + 1000 * (⌈x ^ 6⌉₊ : ℝ) * x ≤ 2020 * x ^ 7 := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hx7 : x ≤ x ^ 7 := le_self_pow₀ hx (by decide)
  have hceil := mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (show 0 ≤ x ^ 6 by positivity)).le hx0
  linarith only [Real.log_le_self (show (0 : ℝ) ≤ 16 by norm_num), hceil, hx7, hx]

private theorem eventual_domination :
    ∀ᶠ k : ℕ in atTop, 16 * (k : ℝ) ^ 3 * (2 / 3) ^ k ≤
      (((k : ℝ) ^ (100 * ⌈Real.log k ^ 6⌉₊))⁻¹) ^ 10 := by
  have ht := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [eventual_log_seventh, ht, eventually_gt_atTop 0] with k h hl hk
  change 1 ≤ Real.log k at hl
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_inv, Real.log_pow,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat]
  linarith only [log_cost hl, h]

/-- For sufficiently large widths the exponential costs after both changes of law
are uniformly smaller than the exponential gain from repair. -/
theorem eventual_rate :
    ∀ᶠ k : ℕ in atTop,
      (4 + 2 * (k : ℝ) ^ 3) * ((2 : ℝ) ^ k)⁻¹ + 2 * (2 / 3) ^ k ≤
        (((k : ℝ) ^ (100 * ⌈Real.log k ^ 6⌉₊))⁻¹) ^ 10 / 2 := by
  filter_upwards [eventual_domination, eventually_ge_atTop 1] with k h hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : ((2 : ℝ) ^ k)⁻¹ ≤ (2 / 3) ^ k := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have h₁ := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ 4 + 2 * (k : ℝ) ^ 3 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (one_le_pow₀ hk' (n := 3))
    (show 0 ≤ (2 / 3 : ℝ) ^ k by positivity)
  linarith only [h, h₁, h₂]

end

end Papers.arxiv_2611_05981.ConnectAsymptotic
