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

public import Papers.arxiv_2611_05981.ObstructionTilt
public import Papers.arxiv_2611_05981.ForcingDriftScale
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Absorption of the counting factors for large clause width
-/

namespace Papers.arxiv_2611_05981.Obstruction

public section

noncomputable section

open Finset Real

open ForcingDrift Filter
open scoped Topology

variable {k : ℕ} {μ : ℝ}

/-- Width conditions for Lemma 3.5. -/
structure Scale (k : ℕ) : Prop extends Large k where
  size : 32 ≤ k
  roots : 1024 * log k ^ 6 ≤ (k : ℝ) / 32
  gap : 64 * log k ≤ sqrt k

theorem eventual_scale : ∀ᶠ k : ℕ in atTop, Scale k := by
  have hs : Tendsto (fun k : ℕ ↦ log k ^ 6 / k) atTop (𝓝 0) := by
    simpa only [Function.comp_def, rpow_one, rpow_natCast] using
      ((isLittleO_log_rpow_rpow_atTop ((6 : ℕ) : ℝ) zero_lt_one).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop)
  have ht : Tendsto (fun k : ℕ ↦ log k / sqrt k) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ← sqrt_eq_rpow] using
      ((isLittleO_log_rpow_atTop one_half_pos).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_large, eventually_ge_atTop 32,
    hs.eventually_le_const (show (0 : ℝ) < 1 / 32768 by norm_num),
    ht.eventually_le_const (show (0 : ℝ) < 1 / 64 by norm_num)] with k h hk hs' ht'
  exact ⟨h, hk, by linarith only [(div_le_iff₀ h.kpos).mp hs'],
    by linarith only [(div_le_iff₀ (sqrt_pos.mpr h.kpos)).mp ht']⟩

theorem Scale.tilt_bounds (h : Scale k) : 1 ≤ tilt k ∧ tilt k ≤ k := by
  have h3 : exp 1 ≤ 3 := by linarith only [exp_one_lt_d9]
  have hl : 3 ≤ sqrt k := by linarith only [h.gap, h.hl]
  have he : 1 ≤ exp 1 := one_le_exp_iff.mpr zero_le_one
  unfold tilt
  refine ⟨one_le_mul_of_one_le_of_one_le he (by linarith), ?_⟩
  exact (mul_le_mul_of_nonneg_right (h3.trans hl)
    (sqrt_nonneg _)).trans_eq (mul_self_sqrt h.kpos.le)

theorem Scale.norm (h : Scale k) (hm : μ ≤ mean k) :
    2 * exp 2 * exp (tilt k * μ) ≤ exp (2 * tilt k * log k) := by
  have hn : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
  have hc : μ ≤ 3 / 2 * log k := by
    have hg := hm.trans h.mean_bounds.2
    unfold base at hg
    linarith only [hg, h.hbl, h.hl]
  have ht := h.tilt_bounds.1
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn
    (exp_pos _).le) (exp_pos _).le) ?_
  rw [← exp_add, ← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hc (zero_le_one.trans ht),
    mul_le_mul_of_nonneg_right ht h.lpos.le, h.hl]

theorem Scale.decay (h : Scale k) :
    exp (2 * tilt k * log k) * (k : ℝ) ^ 3 * exp (-(k : ℝ) / 4) ≤ 1 / 2 := by
  have h3 : exp 1 ≤ 3 := by linarith only [exp_one_lt_d9]
  have hs : 64 * log k * sqrt k ≤ k := by
    exact (mul_le_mul_of_nonneg_right h.gap (sqrt_nonneg _)).trans_eq (mul_self_sqrt h.kpos.le)
  have ht : tilt k * log k ≤ 3 * sqrt k * log k :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3
      (sqrt_nonneg _)) h.lpos.le
  have hl : log k ≤ log k * sqrt k :=
    le_mul_of_one_le_right h.lpos.le (by linarith only [h.gap, h.hl])
  rw [← exp_log (pow_pos h.kpos 3), log_pow, Nat.cast_ofNat, ← exp_add, ← exp_add]
  apply le_trans (b := exp (-1))
  · rw [exp_le_exp]
    linarith only [ht, hl, hs, h.hl]
  · rw [exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp 1])

theorem Scale.ratio (h : Scale k) (hm : μ ≤ mean k) (hp : 0 ≤ μ) :
    2 * exp 2 * exp (tilt k * μ) * (tilt k * k * μ * exp (-(k : ℝ) / 4)) ≤ 1 / 2 := by
  have ht : 0 ≤ tilt k := zero_le_one.trans h.tilt_bounds.1
  have hu : μ ≤ k := (hm.trans h.mean_le).trans (by nlinarith only [h.hlk, h.hl])
  have he : tilt k * k * μ ≤ (k : ℝ) ^ 3 := by
    rw [pow_succ, sq]
    exact mul_le_mul (mul_le_mul_of_nonneg_right h.tilt_bounds.2 (by positivity))
      hu hp (by positivity)
  rw [← mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul (h.norm hm) he
    (by positivity) (exp_pos _).le) (exp_pos _).le) h.decay

end

end

end Papers.arxiv_2611_05981.Obstruction
