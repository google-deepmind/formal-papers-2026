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
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Error rates for the escape estimate

In Lemma 7.9 the square-root term combines the Hamming ball size with two
exponentially decaying terms. At sufficiently large time per variable both
terms decay at rate at least `η / 4`. This leaves enough room for the linear
prefactor in the probability of leaving the good set.
-/

namespace Papers.arxiv_2611_05981.Escape

public section

open Filter
open scoped Topology

variable {η ρ c : ℝ} {T n : ℕ}

private theorem walk_decay (hη : 0 < η) (hT : η / 4 ≤ c ^ 2 / 2 * T) (n : ℕ) :
    2 / Real.exp (η * Real.log 2 / 2 * n) + Real.exp (-(c ^ 2 / 2) * (↑(T * n) : ℝ)) ≤
      3 * Real.exp (-(η / 4) * n) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h₁ : -(η * Real.log 2 / 2 * n) ≤ -(η / 4) * n := by
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hη.le) hn]
  have h₂ : -(c ^ 2 / 2) * (↑(T * n) : ℝ) ≤ -(η / 4) * n := by
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right hT hn]
  rw [div_eq_mul_inv, ← Real.exp_neg]
  linarith only [Real.exp_monotone h₁, Real.exp_monotone h₂]

private theorem ball_decay (hη : 0 < η) (hsmall : 128 * ρ ^ 10 ≤ η)
    (hT : η / 4 ≤ c ^ 2 / 2 * T) (n : ℕ) :
    Real.sqrt (Real.exp (η / 8 * n) * (2 / Real.exp (η * Real.log 2 / 2 * n) +
      Real.exp (-(c ^ 2 / 2) * (↑(T * n) : ℝ)))) ≤ 2 * Real.exp (-8 * ρ ^ 10 * n) := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  refine (mul_le_mul_of_nonneg_left (walk_decay hη hT n) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add, mul_pow, sq (Real.exp _), ← Real.exp_add]
  refine mul_le_mul (by norm_num) (Real.exp_monotone ?_) (Real.exp_pos _).le (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private theorem eventual_linear (T : ℕ) (hρ : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop,
      ((↑(T * n) : ℝ) + 3) * Real.exp (-4 * ρ ^ 10 * n) ≤ 1 := by
  have ht : Tendsto (fun n : ℕ =>
      ((T : ℝ) + 3) * ((n : ℝ) * Real.exp (-(4 * ρ ^ 10) * n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_one, mul_zero] using
      (((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (4 * ρ ^ 10) (by positivity)).comp
        tendsto_natCast_atTop_atTop).const_mul ((T : ℝ) + 3))
  filter_upwards [ht.eventually_le_const zero_lt_one, eventually_ge_atTop 1] with n h hn
  refine le_trans ?_ h
  rw [← mul_assoc, Nat.cast_mul, neg_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])
    (Real.exp_pos _).le

/-- Decouple the exponent for the initial mass from the escape exponent. -/
theorem rates_at {B : ℝ} (hη : 0 < η) (hρ : 0 < ρ) (hpow : ρ ^ 10 ≤ B)
    (hsmall : 128 * ρ ^ 10 ≤ η) (hc : 0 < c) :
    ∀ᶠ T : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ((↑(T * n) : ℝ) + 1) * Real.exp (-10 * B * n) +
        Real.sqrt (Real.exp (η / 8 * n) * (2 / Real.exp (η * Real.log 2 / 2 * n) +
          Real.exp (-(c ^ 2 / 2) * (↑(T * n) : ℝ)))) ≤ Real.exp (-4 * ρ ^ 10 * n) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (η / 4 / (c ^ 2 / 2))]
    with T h
  have hT : η / 4 ≤ c ^ 2 / 2 * T := (div_le_iff₀' (by positivity)).mp h
  filter_upwards [eventual_linear T hρ] with n hn
  have hrate : -10 * B * n ≤ -8 * ρ ^ 10 * n :=
    mul_le_mul_of_nonneg_right (by linarith [pow_pos hρ 10]) (Nat.cast_nonneg _)
  refine (add_le_add (mul_le_mul_of_nonneg_left (Real.exp_monotone hrate) (by positivity))
    (ball_decay hη hsmall hT n)).trans ?_
  refine le_trans ?_ (mul_le_of_le_one_left (Real.exp_pos _).le hn)
  rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add,
    show -4 * ρ ^ 10 * n + -4 * ρ ^ 10 * n = -8 * ρ ^ 10 * n by ring]
  exact le_of_eq (by ring)

/-- The two error terms at time `T * n` together meet the escape target for
every sufficiently large `T` and then every sufficiently large `n`. -/
theorem eventual_rates (hη : 0 < η) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hsmall : 128 * ρ ^ 10 ≤ η) (hc : 0 < c) :
    ∀ᶠ T : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ((↑(T * n) : ℝ) + 1) * Real.exp (-10 * ρ ^ 8 * n) +
        Real.sqrt (Real.exp (η / 8 * n) * (2 / Real.exp (η * Real.log 2 / 2 * n) +
          Real.exp (-(c ^ 2 / 2) * (↑(T * n) : ℝ)))) ≤ Real.exp (-4 * ρ ^ 10 * n) :=
  rates_at hη hρ (pow_le_pow_of_le_one hρ.le hρ' (by decide : 8 ≤ 10)) hsmall hc

/-- The prescribed repair scale is small relative to the tree tolerance. -/
theorem scale_small {k : ℕ} (hk : 16 ≤ k) :
    128 * Connectivity.repairScale k ^ 10 ≤ Connectivity.treeTolerance k := by
  have hk' : (16 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hl : 1 ≤ Real.log k :=
    (Real.le_log_iff_exp_le hk0).mpr (by linarith [Real.exp_one_lt_three])
  obtain ⟨hr, hr', _⟩ := Connectivity.repairScale_bounds (k := k) (by omega)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hr' 10)
    (show (0 : ℝ) ≤ 128 by positivity)).trans ?_
  rw [Connectivity.treeTolerance, ite_eq_left (by omega), div_pow, one_pow]
  field_simp
  have hk9 : (8192 : ℝ) ≤ (k : ℝ) ^ 9 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hk' 9)
  linarith only [hk9, le_mul_of_one_le_left (show 0 ≤ (k : ℝ) ^ 9 by positivity)
    (one_le_pow₀ hl (n := 10))]

end

end Papers.arxiv_2611_05981.Escape
