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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential losses for the local connectivity transfer

The diagonal comparison incurs a factor of order the square root of the
clause count, and two small exponential losses. Both fit in the margin
left after reserving the rate of Lemma 7.13.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Connectivity Filter
open scoped Topology

variable {n k m : ℕ} {ρ : ℝ}

private theorem rate_loss (hm : m ≤ 2 ^ k * n) (hp : 0 < ρ) (hr : ρ < 1)
    (ht : (4 + 2 * (k : ℝ) ^ 3) * ((2 : ℝ) ^ k)⁻¹ + 2 * (2 / 3) ^ k ≤ ρ ^ 10 / 2) :
    4 * m * ((2 : ℝ) ^ k)⁻¹ ^ 2 + m * (k : ℝ) ^ 3 * ((2 : ℝ) ^ k)⁻¹ ^ 2 ≤ ρ ^ 8 * n := by
  have hm' : (m : ℝ) ≤ 2 ^ k * n := by exact_mod_cast hm
  calc
    _ = (m : ℝ) * ((4 + (k : ℝ) ^ 3) * ((2 : ℝ) ^ k)⁻¹ ^ 2) := by ring
    _ ≤ 2 ^ k * n * ((4 + (k : ℝ) ^ 3) * ((2 : ℝ) ^ k)⁻¹ ^ 2) :=
      mul_le_mul_of_nonneg_right hm' (by positivity)
    _ = (4 + (k : ℝ) ^ 3) * ((2 : ℝ) ^ k)⁻¹ * n := by field_simp
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n)
      linarith only [ht, pow_le_pow_of_le_one hp.le hr.le (show 8 ≤ 10 by decide),
        show 0 ≤ (k : ℝ) ^ 3 * ((2 : ℝ) ^ k)⁻¹ by positivity,
        show 0 ≤ (2 / 3 : ℝ) ^ k by positivity, show 0 ≤ ρ ^ 8 by positivity]

private theorem eventually_factor (C : ℝ) (p : ℕ) (hr : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ p * Real.exp (-ρ * n) ≤ 1 := by
  have ht : Tendsto (fun n : ℕ => C * ((n : ℝ) ^ p * Real.exp (-ρ * n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast, mul_zero] using
      (((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p : ℝ) ρ hr).comp
        tendsto_natCast_atTop_atTop).const_mul C)
  simpa only [mul_assoc] using ht.eventually_le_const zero_lt_one

/-- Expected failure fraction on the count cutoff, before the final Markov step. -/
theorem eventual_distance_rate :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≤ 2 ^ k * n →
      15 * Real.sqrt m * Real.exp (4 * m * ((2 : ℝ) ^ k)⁻¹ ^ 2) *
        (4 * Real.exp (-10 * repairScale k ^ 8 * n)) * cutoffFactor n k m ≤
        Real.exp (-(repairScale k ^ 8 / 2) * n) := by
  filter_upwards [ConnectAsymptotic.eventual_rate, eventually_ge_atTop 2] with k ht hk
  obtain ⟨hp, _, hr⟩ := repairScale_bounds hk
  filter_upwards [eventually_factor (2400 * 2 ^ k) 2 (pow_pos hp 8)] with n hh
  intro m hm
  have hl := rate_loss hm hp hr (by rw [repairScale, ite_eq_left hk]; exact ht)
  have hs : Real.sqrt m ≤ (2 : ℝ) ^ k * n := by
    refine le_trans (b := (m : ℝ)) ?_ (by exact_mod_cast hm)
    rw [Real.sqrt_le_self_iff]
    exact_mod_cast Nat.eq_zero_or_pos m
  rw [cutoffFactor]
  calc
    _ = 2400 * Real.sqrt m * n *
        Real.exp (4 * m * ((2 : ℝ) ^ k)⁻¹ ^ 2 + m * (k : ℝ) ^ 3 * ((2 : ℝ) ^ k)⁻¹ ^ 2 -
          10 * repairScale k ^ 8 * n) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, neg_mul, neg_mul]
      ring
    _ ≤ 2400 * (2 ^ k * n) * n * Real.exp
        (-(repairScale k ^ 8) * n + -(repairScale k ^ 8 / 2) * n) := by
      refine mul_le_mul (by gcongr) (Real.exp_monotone ?_) (by positivity) (by positivity)
      linarith only [hl, show 0 ≤ repairScale k ^ 8 * n by positivity]
    _ = 2400 * 2 ^ k * n ^ 2 * Real.exp (-(repairScale k ^ 8) * n) *
        Real.exp (-(repairScale k ^ 8 / 2) * n) := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hh

/-- The two failure probabilities in Lemma 7.13 fit in half the inverse
number of variables for all sufficiently large sizes. -/
theorem eventual_distance_errors (hp : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) ^ 4 + Real.exp (-(ρ ^ 8 / 4) * n) ≤ 1 / (2 * (n : ℝ)) := by
  filter_upwards [eventually_factor 4 1 (show 0 < ρ ^ 8 / 4 by positivity),
    eventually_ge_atTop 2] with n hh hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 1 / (n : ℝ) ^ 4 ≤ 1 / (4 * n) := by
    field_simp
    linarith only [pow_le_pow_left₀ (by norm_num) hn' 3]
  have he : Real.exp (-(ρ ^ 8 / 4) * n) ≤ 1 / (4 * n) := by
    rw [le_div_iff₀' (by positivity)]
    simpa only [pow_one] using hh
  exact (add_le_add hs he).trans_eq (by field_simp; ring)

end

end Papers.arxiv_2611_05981.LocalRepair
