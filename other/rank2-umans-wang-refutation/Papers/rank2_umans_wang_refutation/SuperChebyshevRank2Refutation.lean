module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.rank2_umans_wang_refutation.Rank2UmansWangRefutation

import Papers.rank2_umans_wang_refutation.PrimeBandRosser
import Papers.rank2_umans_wang_refutation.Rank2LatticeGeometry
import Papers.rank2_umans_wang_refutation.SuperChebyshevRank2Classification
import Papers.rank2_umans_wang_refutation.TriplePrimeRank2Potential
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Super-Chebyshev Refutation of Unrestricted Rank-2 Umans-Wang

This module proves the first unconditional super-Chebyshev refutations of Umans and Wang's
unrestricted `BoundedRankStrongDivisorConjecture 2 α β` across all `0 < α < 1 / 3`, combining
three separated Rosser (1941) prime bands, the finite 1D line pair-capacity bound, finite
potential-drop iteration, a four-way pair classification (`M_2`, `M_{1d}`, `M_{1b}`, `M_{1a}`),
and forward/reverse Kovari-Sos-Turan incidence bounds on shrunken primitive-direction boxes.

## Main results

* `Papers.rank2_umans_wang_refutation.not_boundedRankStrongDivisorConjecture_two_superChebyshev`:
  refutes `BoundedRankStrongDivisorConjecture 2 α β` for all `0 < α < 1 / 3` and
  `2 * β < 1 - 5 * α / 6` (strictly breaking the Chebyshev barrier `2 * β < 1 - α`).
* `Papers.rank2_umans_wang_refutation.not_boundedRankStrongDivisorConjecture_two_reverseKST`:
  upgrades the bound to `2 * β < 3 / 2 - 7 * α / 3` for all `3 / 10 < α < 1 / 3`.
* `Papers.rank2_umans_wang_refutation.not_boundedRankStrongDivisorConjecture_two_smallAlpha`:
  upgrades the bound to `2 * β < 1 - 2 * α / 3` for all `0 < α ≤ 3 / 19`.
* `not_boundedRankStrongDivisorConjecture_two_thirteen_thirty_six` and
  `not_boundedRankStrongDivisorConjecture_two_one_third_subcritical`: crisp corollaries at
  `β = 13 / 36` and `β = 1 / 3` across all `0 < α < 1 / 3`.
-/

public section

namespace Papers.rank2_umans_wang_refutation

open PaperLib.Nat
open scoped BigOperators

/-! ### Monotonicity and Modular Asymptotic Helpers -/

private theorem boundedRankStrongDivisorConjecture_mono_beta {r : ℕ} {α β β' : ℝ}
    (hβ : β ≤ β') (h : BoundedRankStrongDivisorConjecture r α β) :
    BoundedRankStrongDivisorConjecture r α β' := by
  rcases h with ⟨o, ho0, hotend, hconj⟩
  refine ⟨o, ho0, hotend, fun N ↦ ?_⟩
  obtain ⟨n, hn, S, T, hrank, h1, h2, h3, h4, h5, h6, h7, h8, hpS, hpT, hdiv⟩ :=
    hconj (max N 1)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right N 1) hn
  have hpow : (n : ℝ) ^ β ≤ (n : ℝ) ^ β' := Real.rpow_le_rpow_of_exponent_le hn1 hβ
  exact ⟨n, le_trans (le_max_left N 1) hn, S, T, hrank, h1, h2, h3, h4, h5, h6, h7, h8,
    hpS.trans hpow, hpT.trans hpow, hdiv⟩

private theorem line_cap_real_bound
    {n L₁ L₂ D₁ D₂ p₂_min r₁ : ℕ} {P₁ P₂ : Finset ℕ} {α β θ₁ θ₂ C_log : ℝ}
    (hn : 4 ≤ n) (hlog1 : 1 ≤ Real.log (n : ℝ)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hP₁_le : (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁) (hP₂_le : (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂)
    (hD₁_le : (D₁ : ℝ) ≤ (2 / θ₁) * (n : ℝ) ^ α) (hD₂_le : (D₂ : ℝ) ≤ (2 / θ₂) * (n : ℝ) ^ α)
    (hmaxL : ((max L₁ L₂ : ℕ) : ℝ) ≤ (n : ℝ) ^ β)
    (hp₂_gt : (1 / 2 : ℝ) * (n : ℝ) ^ θ₂ < (p₂_min : ℝ))
    (hl1 : ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ)) :
    let γ_cap := max (max (2 * α) (max (α + θ₂) (θ₁ + α))) (max (θ₁ / 2 + θ₂) (θ₁ / 2 + β))
    let C_cap := (2 / θ₁) * (2 / θ₂) + (2 / θ₁) + (2 / θ₂) +
      C_log * (4 * (2 / θ₂) + 6 * Real.sqrt (2 * (r₁ : ℝ)))
    (D₁ : ℝ) * (D₂ : ℝ) + (D₁ : ℝ) * (P₂.card : ℝ) + (P₁.card : ℝ) * (D₂ : ℝ) +
      ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) *
        (4 * (P₁.card : ℝ) * (D₂ : ℝ) +
          2 * Real.sqrt (2 * (r₁ : ℝ) * (P₁.card : ℝ)) *
            ((P₂.card : ℝ) * (1 + ((max L₁ L₂ : ℕ) : ℝ) / (p₂_min : ℝ)))) ≤
      C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap := by
  dsimp only
  set γ_cap := max (max (2 * α) (max (α + θ₂) (θ₁ + α))) (max (θ₁ / 2 + θ₂) (θ₁ / 2 + β))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hClog_nn : 0 ≤ C_log := by
    have : (0 : ℝ) ≤ C_log * Real.log (n : ℝ) := le_trans (Nat.cast_nonneg _) hl1
    exact nonneg_of_mul_nonneg_left this (by linarith)
  have ht1 : (D₁ : ℝ) * (D₂ : ℝ) ≤ (2 / θ₁) * (2 / θ₂) * (n : ℝ) ^ γ_cap := by
    have hm := mul_le_mul hD₁_le hD₂_le (by positivity) (by positivity)
    rw [show (2 / θ₁) * (n : ℝ) ^ α * ((2 / θ₂) * (n : ℝ) ^ α) =
      (2 / θ₁) * (2 / θ₂) * (n : ℝ) ^ (2 * α) by rw [two_mul, Real.rpow_add hn_pos]; ring] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le h1n (le_trans (le_max_left _ _) (le_max_left _ _)))
      (by positivity))
  have ht2 : (D₁ : ℝ) * (P₂.card : ℝ) ≤ (2 / θ₁) * (n : ℝ) ^ γ_cap := by
    have hm := mul_le_mul hD₁_le hP₂_le (by positivity) (by positivity)
    rw [show (2 / θ₁) * (n : ℝ) ^ α * (n : ℝ) ^ θ₂ =
      (2 / θ₁) * (n : ℝ) ^ (α + θ₂) by rw [Real.rpow_add hn_pos]; ring] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le h1n
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))
      (by positivity))
  have ht3 : (P₁.card : ℝ) * (D₂ : ℝ) ≤ (2 / θ₂) * (n : ℝ) ^ γ_cap := by
    have hm := mul_le_mul hP₁_le hD₂_le (by positivity) (by positivity)
    rw [show (n : ℝ) ^ θ₁ * ((2 / θ₂) * (n : ℝ) ^ α) =
      (2 / θ₂) * (n : ℝ) ^ (θ₁ + α) by rw [Real.rpow_add hn_pos]; ring] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le h1n
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))
      (by positivity))
  have hsqP1 : Real.sqrt (2 * (r₁ : ℝ) * (P₁.card : ℝ)) ≤
      Real.sqrt (2 * (r₁ : ℝ)) * (n : ℝ) ^ (θ₁ / 2) := by
    have h1 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hP₁_le (by positivity :
      (0 : ℝ) ≤ 2 * (r₁ : ℝ)))
    have h2 : Real.sqrt (2 * (r₁ : ℝ) * (n : ℝ) ^ θ₁) =
        Real.sqrt (2 * (r₁ : ℝ)) * (n : ℝ) ^ (θ₁ / 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((n : ℝ) ^ θ₁),
        ← Real.rpow_mul hn_pos.le, show θ₁ * (1 / 2) = θ₁ / 2 by ring]
    exact h1.trans_eq h2
  have hP2_div : (P₂.card : ℝ) * (1 + ((max L₁ L₂ : ℕ) : ℝ) / (p₂_min : ℝ)) ≤
      (n : ℝ) ^ θ₂ + 2 * (n : ℝ) ^ β := by
    have hp2_pos : (0 : ℝ) < (p₂_min : ℝ) := lt_trans (by positivity) hp₂_gt
    have hq : (P₂.card : ℝ) / (p₂_min : ℝ) ≤ 2 := (div_le_iff₀ hp2_pos).mpr (by linarith)
    have hdiv2 : (P₂.card : ℝ) * (((max L₁ L₂ : ℕ) : ℝ) / (p₂_min : ℝ)) ≤ 2 * (n : ℝ) ^ β := by
      rw [show (P₂.card : ℝ) * (((max L₁ L₂ : ℕ) : ℝ) / (p₂_min : ℝ)) =
        ((P₂.card : ℝ) / (p₂_min : ℝ)) * ((max L₁ L₂ : ℕ) : ℝ) by ring]
      exact mul_le_mul hq hmaxL (by positivity) (by norm_num)
    linarith [show (P₂.card : ℝ) * (1 + ((max L₁ L₂ : ℕ) : ℝ) / (p₂_min : ℝ)) =
      (P₂.card : ℝ) + (P₂.card : ℝ) * (((max L₁ L₂ : ℕ) : ℝ) / (p₂_min : ℝ)) by ring]
  have ht4 : 2 * Real.sqrt (2 * (r₁ : ℝ) * (P₁.card : ℝ)) *
      ((P₂.card : ℝ) * (1 + ((max L₁ L₂ : ℕ) : ℝ) / (p₂_min : ℝ))) ≤
      6 * Real.sqrt (2 * (r₁ : ℝ)) * (n : ℝ) ^ γ_cap := by
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left hsqP1 (by norm_num : (0 : ℝ) ≤ 2)) hP2_div
      (by positivity) (by positivity)
    have ha : (n : ℝ) ^ (θ₁ / 2) * (n : ℝ) ^ θ₂ ≤ (n : ℝ) ^ γ_cap := by
      rw [← Real.rpow_add hn_pos]
      exact Real.rpow_le_rpow_of_exponent_le h1n (le_trans (le_max_left _ _) (le_max_right _ _))
    have hb : (n : ℝ) ^ (θ₁ / 2) * (n : ℝ) ^ β ≤ (n : ℝ) ^ γ_cap := by
      rw [← Real.rpow_add hn_pos]
      exact Real.rpow_le_rpow_of_exponent_le h1n (le_trans (le_max_right _ _) (le_max_right _ _))
    have hsq_nn : 0 ≤ Real.sqrt (2 * (r₁ : ℝ)) := Real.sqrt_nonneg _
    have hrew : 2 * (Real.sqrt (2 * (r₁ : ℝ)) * (n : ℝ) ^ (θ₁ / 2)) *
        ((n : ℝ) ^ θ₂ + 2 * (n : ℝ) ^ β) =
        Real.sqrt (2 * (r₁ : ℝ)) * (2 * ((n : ℝ) ^ (θ₁ / 2) * (n : ℝ) ^ θ₂) +
          4 * ((n : ℝ) ^ (θ₁ / 2) * (n : ℝ) ^ β)) := by ring
    nlinarith
  have hlog_mul : ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) *
      (4 * (P₁.card : ℝ) * (D₂ : ℝ) +
        2 * Real.sqrt (2 * (r₁ : ℝ) * (P₁.card : ℝ)) *
          ((P₂.card : ℝ) * (1 + ((max L₁ L₂ : ℕ) : ℝ) / (p₂_min : ℝ)))) ≤
      C_log * (4 * (2 / θ₂) + 6 * Real.sqrt (2 * (r₁ : ℝ))) *
        Real.log (n : ℝ) * (n : ℝ) ^ γ_cap := by
    have hm := mul_le_mul hl1 (show 4 * (P₁.card : ℝ) * (D₂ : ℝ) +
        2 * Real.sqrt (2 * (r₁ : ℝ) * (P₁.card : ℝ)) *
          ((P₂.card : ℝ) * (1 + ((max L₁ L₂ : ℕ) : ℝ) / (p₂_min : ℝ))) ≤
        (4 * (2 / θ₂) + 6 * Real.sqrt (2 * (r₁ : ℝ))) * (n : ℝ) ^ γ_cap by linarith)
      (by positivity) (by positivity)
    linarith
  have hmul_log : ((2 / θ₁) * (2 / θ₂) + (2 / θ₁) + (2 / θ₂)) * (n : ℝ) ^ γ_cap ≤
      ((2 / θ₁) * (2 / θ₂) + (2 / θ₁) + (2 / θ₂)) * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap := by
    nlinarith [show (0 : ℝ) ≤ ((2 / θ₁) * (2 / θ₂) + (2 / θ₁) + (2 / θ₂)) * (n : ℝ) ^ γ_cap by
      positivity]
  linarith

private theorem eventually_err_polylog_bounds
    {α β θ₁ θ₂ θ₃ η δ C_log : ℝ} {T_max : ℕ}
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hClog : 0 < C_log)
    (hθ₁α : α < θ₁) (hθ₂α : α < θ₂) (hδ₀ : 0 < δ)
    (hM1b1 : 2 * β < 2 * θ₁ + θ₂ + 2 * θ₃ / 3 - α - 2 * η)
    (hM1b2 : 2 * β < θ₁ + 2 * θ₂ + 2 * θ₃ / 3 - α - 2 * η)
    (hAx : 2 * α < θ₁ + θ₂) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((2 + 8 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 + 2 * η - 2 * θ₁)) *
          ((n : ℝ) ^ θ₁ * ((2 / θ₂) * (n : ℝ) ^ α)) +
        (2 + 8 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 + 2 * η - 2 * θ₂)) *
          (((2 / θ₁) * (n : ℝ) ^ α) * (n : ℝ) ^ θ₂) +
        2 * (((2 / θ₁) * (n : ℝ) ^ α) * ((2 / θ₂) * (n : ℝ) ^ α))) *
        (8 * (C_log * Real.log (n : ℝ)) ^ (T_max + 1)) <
        ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
          ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)) ∧
      (n : ℝ) ^ (θ₁ + θ₂ - δ) * (32 * (C_log * Real.log (n : ℝ)) ^ (T_max + 3)) <
        ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
          ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)) := by
  set γ_err := max (max (θ₁ + α) (2 * β - 2 * θ₃ / 3 + 2 * η - θ₁ + α))
    (max (max (θ₂ + α) (2 * β - 2 * θ₃ / 3 + 2 * η - θ₂ + α)) (2 * α))
  have hγ_err_lt : γ_err < θ₁ + θ₂ := by
    simp only [γ_err, max_lt_iff]
    exact ⟨⟨by linarith, by linarith⟩, ⟨⟨by linarith, by linarith⟩, hAx⟩⟩
  set C_err : ℝ := 20 * (2 / θ₂) + 20 * (2 / θ₁) + 2 * (2 / θ₁) * (2 / θ₂)
  have hCerr_pos : 0 < C_err := by positivity
  have hk4 := eventually_polylog_rpow_lt (T_max + 3)
    (c := 1 / (64 * (C_err * 8 * C_log ^ (T_max + 1)))) (by positivity) hγ_err_lt
  have hk5 := eventually_polylog_rpow_lt (T_max + 5)
    (c := 1 / (64 * (32 * C_log ^ (T_max + 3)))) (by positivity)
    (show θ₁ + θ₂ - δ < θ₁ + θ₂ by linarith)
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hk4, hk5] with n hn h4 h5
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hsum_err :
      (2 + 8 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 + 2 * η - 2 * θ₁)) *
          ((n : ℝ) ^ θ₁ * ((2 / θ₂) * (n : ℝ) ^ α)) +
        (2 + 8 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 + 2 * η - 2 * θ₂)) *
          (((2 / θ₁) * (n : ℝ) ^ α) * (n : ℝ) ^ θ₂) +
        2 * (((2 / θ₁) * (n : ℝ) ^ α) * ((2 / θ₂) * (n : ℝ) ^ α)) ≤
      C_err * (n : ℝ) ^ γ_err := by
    have ha : (n : ℝ) ^ (θ₁ + α) ≤ (n : ℝ) ^ γ_err :=
      Real.rpow_le_rpow_of_exponent_le h1n (le_trans (le_max_left _ _) (le_max_left _ _))
    have hb : (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 + 2 * η - θ₁ + α) ≤ (n : ℝ) ^ γ_err :=
      Real.rpow_le_rpow_of_exponent_le h1n (le_trans (le_max_right _ _) (le_max_left _ _))
    have hc : (n : ℝ) ^ (θ₂ + α) ≤ (n : ℝ) ^ γ_err :=
      Real.rpow_le_rpow_of_exponent_le h1n
        (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
    have hd : (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 + 2 * η - θ₂ + α) ≤ (n : ℝ) ^ γ_err :=
      Real.rpow_le_rpow_of_exponent_le h1n
        (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
    have he : (n : ℝ) ^ (2 * α) ≤ (n : ℝ) ^ γ_err :=
      Real.rpow_le_rpow_of_exponent_le h1n (le_trans (le_max_right _ _) (le_max_right _ _))
    have hr1 : (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 + 2 * η - 2 * θ₁) * (n : ℝ) ^ θ₁ * (n : ℝ) ^ α =
        (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 + 2 * η - θ₁ + α) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
    have hr2 : (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 + 2 * η - 2 * θ₂) * (n : ℝ) ^ α * (n : ℝ) ^ θ₂ =
        (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 + 2 * η - θ₂ + α) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
    have hr3 : (n : ℝ) ^ θ₁ * (n : ℝ) ^ α = (n : ℝ) ^ (θ₁ + α) := (Real.rpow_add hn_pos _ _).symm
    have hr4 : (n : ℝ) ^ α * (n : ℝ) ^ θ₂ = (n : ℝ) ^ (θ₂ + α) := by
      rw [← Real.rpow_add hn_pos, add_comm]
    have hr5 : (n : ℝ) ^ α * (n : ℝ) ^ α = (n : ℝ) ^ (2 * α) := by
      rw [← Real.rpow_add hn_pos, two_mul]
    have h4a : (0 : ℝ) < 2 / θ₂ := by positivity
    have h4b : (0 : ℝ) < 2 / θ₁ := by positivity
    have hstep1 : (2 + 8 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 + 2 * η - 2 * θ₁)) *
        ((n : ℝ) ^ θ₁ * ((2 / θ₂) * (n : ℝ) ^ α)) ≤ 20 * (2 / θ₂) * (n : ℝ) ^ γ_err := by
      have hrew : (2 + 8 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 + 2 * η - 2 * θ₁)) *
          ((n : ℝ) ^ θ₁ * ((2 / θ₂) * (n : ℝ) ^ α)) =
          (2 / θ₂) * (2 * ((n : ℝ) ^ θ₁ * (n : ℝ) ^ α) +
            8 * ((n : ℝ) ^ (2 * β - 2 * θ₃ / 3 + 2 * η - 2 * θ₁) *
              (n : ℝ) ^ θ₁ * (n : ℝ) ^ α)) := by ring
      rw [hrew, hr3, hr1]; nlinarith
    have hstep2 : (2 + 8 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 + 2 * η - 2 * θ₂)) *
        (((2 / θ₁) * (n : ℝ) ^ α) * (n : ℝ) ^ θ₂) ≤ 20 * (2 / θ₁) * (n : ℝ) ^ γ_err := by
      have hrew : (2 + 8 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 + 2 * η - 2 * θ₂)) *
          (((2 / θ₁) * (n : ℝ) ^ α) * (n : ℝ) ^ θ₂) =
          (2 / θ₁) * (2 * ((n : ℝ) ^ α * (n : ℝ) ^ θ₂) +
            8 * ((n : ℝ) ^ (2 * β - 2 * θ₃ / 3 + 2 * η - 2 * θ₂) *
              (n : ℝ) ^ α * (n : ℝ) ^ θ₂)) := by ring
      rw [hrew, hr4, hr2]; nlinarith
    have hstep3 : 2 * (((2 / θ₁) * (n : ℝ) ^ α) * ((2 / θ₂) * (n : ℝ) ^ α)) ≤
        2 * (2 / θ₁) * (2 / θ₂) * (n : ℝ) ^ γ_err := by
      have hrew : 2 * (((2 / θ₁) * (n : ℝ) ^ α) * ((2 / θ₂) * (n : ℝ) ^ α)) =
          2 * (2 / θ₁) * (2 / θ₂) * ((n : ℝ) ^ α * (n : ℝ) ^ α) := by ring
      rw [hrew, hr5]; nlinarith [mul_pos h4a h4b]
    dsimp only [C_err]; linarith
  have hRHS_eq : ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
      ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)) =
      (1 / 64) * (n : ℝ) ^ (θ₁ + θ₂) / (Real.log (n : ℝ)) ^ 2 := by
    rw [Real.rpow_add hn_pos]; ring
  constructor
  · rw [hRHS_eq]
    refine (lt_div_iff₀ (by positivity : (0 : ℝ) < (Real.log (n : ℝ)) ^ 2)).mpr ?_
    have hmul := mul_le_mul_of_nonneg_right hsum_err (by positivity :
      (0 : ℝ) ≤ 8 * (C_log * Real.log (n : ℝ)) ^ (T_max + 1) * (Real.log (n : ℝ)) ^ 2)
    have hlt' := mul_lt_mul_of_pos_left h4
      (show (0 : ℝ) < C_err * 8 * C_log ^ (T_max + 1) by positivity)
    rw [show C_err * 8 * C_log ^ (T_max + 1) *
        (1 / (64 * (C_err * 8 * C_log ^ (T_max + 1))) * (n : ℝ) ^ (θ₁ + θ₂)) =
        (1 / 64) * (n : ℝ) ^ (θ₁ + θ₂) by field_simp] at hlt'
    have hrew : C_err * (n : ℝ) ^ γ_err * (8 * (C_log * Real.log (n : ℝ)) ^ (T_max + 1) *
        (Real.log (n : ℝ)) ^ 2) =
        C_err * 8 * C_log ^ (T_max + 1) * ((Real.log (n : ℝ)) ^ (T_max + 3) * (n : ℝ) ^ γ_err) := by
      rw [mul_pow]; ring
    linarith
  · rw [hRHS_eq]
    refine (lt_div_iff₀ (by positivity : (0 : ℝ) < (Real.log (n : ℝ)) ^ 2)).mpr ?_
    have hlt' := mul_lt_mul_of_pos_left h5 (show (0 : ℝ) < 32 * C_log ^ (T_max + 3) by positivity)
    rw [show 32 * C_log ^ (T_max + 3) *
        (1 / (64 * (32 * C_log ^ (T_max + 3))) * (n : ℝ) ^ (θ₁ + θ₂)) =
        (1 / 64) * (n : ℝ) ^ (θ₁ + θ₂) by field_simp] at hlt'
    have hrew : (n : ℝ) ^ (θ₁ + θ₂ - δ) * (32 * (C_log * Real.log (n : ℝ)) ^ (T_max + 3)) *
        (Real.log (n : ℝ)) ^ 2 =
        32 * C_log ^ (T_max + 3) *
          ((Real.log (n : ℝ)) ^ (T_max + 5) * (n : ℝ) ^ (θ₁ + θ₂ - δ)) := by
      rw [mul_pow]; ring
    linarith

private theorem eventually_surv_and_V_bounds
    {θ₁ θ₂ θ₃ η C_cap γ_cap C_log : ℝ} {T_max s₃ : ℕ}
    (hη₀ : 0 < η) (hCcap : 0 < C_cap) (hClog : 0 < C_log)
    (hγ_nn : 0 ≤ γ_cap) (hγ_lt : γ_cap < θ₁ + θ₂) (hη_lt : η < 2 * θ₃ / 3) :
    let η₀ := η / 2
    ∀ᶠ n : ℕ in Filter.atTop,
      2 * (C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap + 1) * (T_max : ℝ) *
          (C_log * Real.log (n : ℝ)) ^ T_max <
        ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
          ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)) ∧
      ((n : ℝ) ^ (θ₃ / 3 - η) + 2) *
          (8 * ((s₃ : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (2 * θ₃ / 3 + η₀)) *
            (C_log * Real.log (n : ℝ)) ^ (T_max + 1)) <
        (1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ) := by
  dsimp only
  set η₀ := η / 2
  have hmax_lt : max (θ₃ / 3 - η) 0 + (2 * θ₃ / 3 + η₀) < θ₃ := by
    rcases max_cases (θ₃ / 3 - η) 0 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> dsimp only [η₀] <;> linarith
  have hlog1 := tendsto_natCast_atTop_atTop.eventually
    (Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ))
  have hs1 := eventually_polylog_rpow_lt (T_max + 3)
    (c := 1 / (64 * (2 * (C_cap + 1) * ((T_max : ℝ) + 1) * C_log ^ T_max))) (by positivity) hγ_lt
  have hs2 := eventually_polylog_rpow_lt (T_max + 2)
    (c := 1 / (8 * (24 * ((s₃ : ℝ) ^ ((1 : ℝ) / 3) + 1) * C_log ^ (T_max + 1))))
    (by positivity) hmax_lt
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hlog1, hs1, hs2] with n hn hlog_ge1 h1 h2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  constructor
  · have hn_γ : (1 : ℝ) ≤ (n : ℝ) ^ γ_cap := Real.one_le_rpow h1n hγ_nn
    have ha : C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap + 1 ≤
        (C_cap + 1) * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap := by nlinarith
    have hLHS : 2 * (C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap + 1) * (T_max : ℝ) *
          (C_log * Real.log (n : ℝ)) ^ T_max * (Real.log (n : ℝ)) ^ 2 ≤
        (2 * (C_cap + 1) * ((T_max : ℝ) + 1) * C_log ^ T_max) *
          ((Real.log (n : ℝ)) ^ (T_max + 3) * (n : ℝ) ^ γ_cap) := by
      rw [mul_pow, show (Real.log (n : ℝ)) ^ (T_max + 3) =
        Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ T_max * (Real.log (n : ℝ)) ^ 2 by ring]
      have hmul := mul_le_mul ha (show (T_max : ℝ) ≤ (T_max : ℝ) + 1 by linarith)
        (by positivity) (by positivity)
      have hmul2 := mul_le_mul_of_nonneg_right hmul (by positivity :
        (0 : ℝ) ≤ 2 * (C_log ^ T_max * (Real.log (n : ℝ)) ^ T_max * (Real.log (n : ℝ)) ^ 2))
      linarith
    have hRHS_lt := mul_lt_mul_of_pos_left h1
      (show (0 : ℝ) < 2 * (C_cap + 1) * ((T_max : ℝ) + 1) * C_log ^ T_max by positivity)
    rw [show 2 * (C_cap + 1) * ((T_max : ℝ) + 1) * C_log ^ T_max *
        (1 / (64 * (2 * (C_cap + 1) * ((T_max : ℝ) + 1) * C_log ^ T_max)) * (n : ℝ) ^ (θ₁ + θ₂)) =
        (1 / 64) * (n : ℝ) ^ (θ₁ + θ₂) by field_simp] at hRHS_lt
    rw [show ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
        ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)) =
      (1 / 64) * (n : ℝ) ^ (θ₁ + θ₂) / (Real.log (n : ℝ)) ^ 2 by
        rw [Real.rpow_add hn_pos]; ring]
    exact (lt_div_iff₀ (by positivity : (0 : ℝ) < (Real.log (n : ℝ)) ^ 2)).mpr
      (hLHS.trans_lt hRHS_lt)
  · have hb : (n : ℝ) ^ (θ₃ / 3 - η) + 2 ≤ 3 * (n : ℝ) ^ max (θ₃ / 3 - η) 0 := by
      have ha' := Real.rpow_le_rpow_of_exponent_le h1n (le_max_left (θ₃ / 3 - η) 0)
      have hb' := Real.one_le_rpow h1n (le_max_right (θ₃ / 3 - η) 0)
      linarith
    have hLHS : ((n : ℝ) ^ (θ₃ / 3 - η) + 2) *
          (8 * ((s₃ : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (2 * θ₃ / 3 + η₀)) *
            (C_log * Real.log (n : ℝ)) ^ (T_max + 1)) * Real.log (n : ℝ) ≤
        (24 * ((s₃ : ℝ) ^ ((1 : ℝ) / 3) + 1) * C_log ^ (T_max + 1)) *
          ((Real.log (n : ℝ)) ^ (T_max + 2) *
            (n : ℝ) ^ (max (θ₃ / 3 - η) 0 + (2 * θ₃ / 3 + η₀))) := by
      have hrp : (n : ℝ) ^ (max (θ₃ / 3 - η) 0 + (2 * θ₃ / 3 + η₀)) =
          (n : ℝ) ^ max (θ₃ / 3 - η) 0 * (n : ℝ) ^ (2 * θ₃ / 3 + η₀) := Real.rpow_add hn_pos _ _
      rw [mul_pow, hrp,
        show (Real.log (n : ℝ)) ^ (T_max + 2) = (Real.log (n : ℝ)) ^ (T_max + 1) * Real.log (n : ℝ)
          by ring]
      have hmul := mul_le_mul hb
        (show (s₃ : ℝ) ^ ((1 : ℝ) / 3) ≤ (s₃ : ℝ) ^ ((1 : ℝ) / 3) + 1 by linarith)
        (by positivity) (by positivity)
      have hmul2 := mul_le_mul_of_nonneg_right hmul (by positivity :
        (0 : ℝ) ≤ 8 * (n : ℝ) ^ (2 * θ₃ / 3 + η₀) *
          (C_log ^ (T_max + 1) * ((Real.log (n : ℝ)) ^ (T_max + 1) * Real.log (n : ℝ))))
      linarith
    have hRHS_lt := mul_lt_mul_of_pos_left h2
      (show (0 : ℝ) < 24 * ((s₃ : ℝ) ^ ((1 : ℝ) / 3) + 1) * C_log ^ (T_max + 1) by positivity)
    rw [show 24 * ((s₃ : ℝ) ^ ((1 : ℝ) / 3) + 1) * C_log ^ (T_max + 1) *
        (1 / (8 * (24 * ((s₃ : ℝ) ^ ((1 : ℝ) / 3) + 1) * C_log ^ (T_max + 1))) * (n : ℝ) ^ θ₃) =
        (1 / 8) * (n : ℝ) ^ θ₃ by field_simp] at hRHS_lt
    exact (lt_div_iff₀ hlog_pos).mpr (hLHS.trans_lt hRHS_lt)

/-! ### Master Asymptotic Reduction to a Dense Shrunken Primitive-Direction Box -/

private theorem extract_shrunken_box_witness
    {α β θ₁ θ₂ θ₃ η δ : ℝ}
    (hα₀ : 0 < α) (hη₀ : 0 < η) (hδ₀ : 0 < δ)
    (hθ₁ : α < θ₁) (hθ₂ : α < θ₂) (hθ₃ : α < θ₃)
    (hsum : θ₁ + θ₂ + θ₃ = 1)
    (hord : (θ₁ < θ₃ ∧ θ₃ < θ₂) ∨ (θ₃ < θ₁ ∧ θ₁ < θ₂))
    (hη_lt : η < 2 * θ₃ / 3)
    (hM2 : 2 * β < 1 - 2 * θ₃ / 3 - η)
    (hM1b0 : β < 1 - 2 * θ₃ / 3 - η)
    (hM1b1 : 2 * β < 2 * θ₁ + θ₂ + 2 * θ₃ / 3 - α - 2 * η)
    (hM1b2 : 2 * β < θ₁ + 2 * θ₂ + 2 * θ₃ / 3 - α - 2 * η)
    (hAx : 2 * α < θ₁ + θ₂)
    (hLine : β < θ₁ / 2 + θ₂)
    (hconj : BoundedRankStrongDivisorConjecture 2 α β) (N : ℕ) :
    ∃ n ≥ N, ∃ (P₁ P₂ : Finset ℕ) (Dstar : Finset (ℤ × ℤ)) (A B_y W₁ W₂ D₁ D₂ : ℕ) (a₁ a₂ : ℤ),
      P₁ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁) ∧
      P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂) ∧
      (∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁) ∧ (∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁) ∧
      (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁ ∧ (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂ ∧
      (D₁ : ℝ) ≤ (2 / θ₁) * (n : ℝ) ^ α ∧ (D₂ : ℝ) ≤ (2 / θ₂) * (n : ℝ) ^ α ∧
      1 ≤ A ∧ 1 ≤ B_y ∧ ((A * B_y : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 + 2 * η) ∧
      1 ≤ Dstar.card ∧ 1 ≤ W₁ ∧ W₁ ≤ D₁ ∧ 1 ≤ W₂ ∧ W₂ ≤ D₂ ∧
      (n : ℝ) ^ (θ₁ + θ₂ - δ) ≤ ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) ∧
      (∀ d ∈ Dstar, IsPrimDir d ∧ 1 ≤ d.1 ∧ d.1 ≤ (A : ℤ) ∧
        1 ≤ d.2.natAbs ∧ d.2.natAbs ≤ B_y) ∧
      (∀ d ∈ Dstar, W₁ ≤ (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card) ∧
      (∀ d ∈ Dstar, W₂ ≤ (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card) := by
  classical
  have hθ₁_pos : 0 < θ₁ := lt_trans hα₀ hθ₁
  have hθ₂_pos : 0 < θ₂ := lt_trans hα₀ hθ₂
  have hθ₃_pos : 0 < θ₃ := lt_trans hα₀ hθ₃
  have hα_lt1 : α < 1 := by linarith
  set C_log : ℝ := 1 / Real.log 2 + 1
  have hClog_pos : 0 < C_log := by
    have : 0 < Real.log 2 := Real.log_pos one_lt_two; positivity
  set η₀ := η / 2; have hη₀_pos : 0 < η₀ := by dsimp only [η₀]; linarith
  set T_max : ℕ := ⌊(2 * β + α + 1) / η₀⌋₊ + 1
  set s₃ : ℕ := ⌊2 * β / θ₃⌋₊ + 1
  set r₁ : ℕ := ⌊β / θ₁⌋₊ + 1
  have hs₃_gt : 2 * β < ((s₃ + 1 : ℕ) : ℝ) * θ₃ := by
    have h1 := (div_lt_iff₀ hθ₃_pos).mp (Nat.lt_floor_add_one (2 * β / θ₃))
    push_cast [s₃]; linarith
  have hr₁_gt : β < ((r₁ + 1 : ℕ) : ℝ) * θ₁ := by
    have h1 := (div_lt_iff₀ hθ₁_pos).mp (Nat.lt_floor_add_one (β / θ₁))
    push_cast [r₁]; linarith
  set C_cap : ℝ := (2 / θ₁) * (2 / θ₂) + (2 / θ₁) + (2 / θ₂) +
    C_log * (4 * (2 / θ₂) + 6 * Real.sqrt (2 * (r₁ : ℝ)))
  set γ_cap : ℝ := max (max (2 * α) (max (α + θ₂) (θ₁ + α))) (max (θ₁ / 2 + θ₂) (θ₁ / 2 + β))
  have hγ_cap_lt : γ_cap < θ₁ + θ₂ := by
    simp only [γ_cap, max_lt_iff]
    exact ⟨⟨hAx, ⟨by linarith, by linarith⟩⟩, ⟨by linarith, by linarith⟩⟩
  have hγ_cap_nn : 0 ≤ γ_cap := le_trans (by linarith : (0 : ℝ) ≤ 2 * α)
    (le_trans (le_max_left _ _) (le_max_left _ _))
  have hhalt_ev : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ (2 * β) * ((2 / θ₃) * (n : ℝ) ^ α) * ((n : ℝ) ^ (-η₀)) ^ T_max < 1 := by
    have hexp : 2 * β + α - η₀ * (T_max : ℝ) < 0 := by
      have h1 : (2 * β + α + 1) / η₀ < (T_max : ℝ) := by
        push_cast [T_max]; exact Nat.lt_floor_add_one _
      have h2 := (div_lt_iff₀ hη₀_pos).mp h1; linarith
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ),
      eventually_rpow_lt_const_mul_rpow (γ₁ := 2 * β + α - η₀ * (T_max : ℝ)) (γ₂ := 0)
        (c := θ₃ / 2) (by positivity) hexp] with n hn hlt
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-η₀)), ← Real.rpow_mul hn_pos.le,
      show (n : ℝ) ^ (2 * β) * ((2 / θ₃) * (n : ℝ) ^ α) * (n : ℝ) ^ (-η₀ * (T_max : ℝ)) =
        (2 / θ₃) * ((n : ℝ) ^ (2 * β) * (n : ℝ) ^ α * (n : ℝ) ^ (-η₀ * (T_max : ℝ))) by ring,
      ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
      show 2 * β + α + -η₀ * (T_max : ℝ) = 2 * β + α - η₀ * (T_max : ℝ) by ring]
    rw [Real.rpow_zero, mul_one] at hlt
    have := mul_lt_mul_of_pos_left hlt (show (0 : ℝ) < 2 / θ₃ by positivity)
    rwa [show 2 / θ₃ * (θ₃ / 2) = 1 by field_simp] at this
  have hdisj12 := eventually_bands_disjoint
    (by rcases hord with ⟨h1, h2⟩ | ⟨_, h2⟩ <;> linarith : θ₁ < θ₂)
  have hFullBand := tendsto_natCast_atTop_atTop.eventually
    (eventually_card_scaledPrimeBand_ge (lam := 1 / 2) (c := 1 / 4) (by norm_num) (by norm_num)
      (by norm_num))
  have hFullDiv := eventually_card_scaledPrimeBand_divisors_le (lam := 1 / 2) (θ := 1) (α := α)
    (C := 2) (by norm_num) (by norm_num) (by norm_num)
  have hlog_ge1_ev := tendsto_natCast_atTop_atTop.eventually
    (Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ))
  have hK123 : ∀ᶠ n : ℕ in Filter.atTop,
      25 * (n : ℝ) ^ (2 * β) < (1 / 4) * (n : ℝ) ^ (1 - 2 * θ₃ / 3 - η) ∧
      2 * (n : ℝ) ^ (2 * β) * (2 * (n : ℝ) ^ α) < (1 / 4) * (n : ℝ) ^ (1 + θ₃ / 3 - η) ∧
      (n : ℝ) ^ β < (1 / 4) * (n : ℝ) ^ (1 - 2 * θ₃ / 3 - η) := by
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ),
      eventually_rpow_lt_const_mul_rpow (c := 1 / 100) (by norm_num) hM2,
      eventually_rpow_lt_const_mul_rpow (γ₁ := 2 * β + α) (γ₂ := 1 + θ₃ / 3 - η)
        (c := 1 / 16) (by norm_num) (by linarith),
      eventually_rpow_lt_const_mul_rpow (c := 1 / 4) (by norm_num) hM1b0] with n hn h1 h2 h3
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    refine ⟨by linarith, ?_, h3⟩
    rw [show 2 * (n : ℝ) ^ (2 * β) * (2 * (n : ℝ) ^ α) =
      4 * ((n : ℝ) ^ (2 * β) * (n : ℝ) ^ α) by ring, ← Real.rpow_add hn_pos]; linarith
  have hev := (Filter.eventually_ge_atTop (4 : ℕ)).and <| hlog_ge1_ev.and <|
    (eventually_filtered_band_card_bounds hα₀ hθ₁ (by linarith)).and <|
    (eventually_filtered_band_card_bounds hα₀ hθ₂ (by linarith)).and <|
    (eventually_filtered_band_card_bounds hα₀ hθ₃ (by linarith)).and <|
    hdisj12.and <|
    (eventually_band_divisors_const_le (θ := θ₃) (by norm_num : (0 : ℝ) < 2) hs₃_gt).and <|
    (eventually_band_divisors_const_le (θ := θ₁) (by norm_num : (0 : ℝ) < 1) hr₁_gt).and <|
    hFullBand.and <| hFullDiv.and <|
    (eventually_log_divisor_cap_le hα_lt1 hθ₁_pos).and <|
    (eventually_log_divisor_cap_le hα_lt1 hθ₂_pos).and <|
    (eventually_log_divisor_cap_le hα_lt1 hθ₃_pos).and <|
    hhalt_ev.and <|
    (eventually_surv_and_V_bounds (C_cap := C_cap) hη₀ (by positivity) hClog_pos hγ_cap_nn
      hγ_cap_lt hη_lt (T_max := T_max) (s₃ := s₃)).and <|
    hK123.and <|
    (eventually_err_polylog_bounds hθ₁_pos hθ₂_pos hClog_pos hθ₁ hθ₂ hδ₀ hM1b1 hM1b2 hAx
      (T_max := T_max))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  rcases hconj with ⟨_, _, _, hconj⟩
  obtain ⟨n, hn, S, T, hrank, hSne, hTne, _, _, hSc, hTc, hvS, _, hpS, hpT, hdiv⟩ :=
    hconj (max N N₀)
  have hnN : N ≤ n := le_trans (le_max_left N N₀) hn
  obtain ⟨hn4, hlog_ge1, ⟨hd1, hb1⟩, ⟨hd2, hb2⟩, ⟨hd3, hb3⟩, hdj12, hs3_b, hr1_b, hfb, hfd,
    hl1, hl2, hl3, hht, ⟨hsv, hve⟩, ⟨hkl1, hkl2, hkl3⟩, ⟨hkl4, hkl5⟩⟩ :=
    hN₀ n (le_trans (le_max_right N N₀) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rcases S with ⟨_ | ⟨p₁, cs₁⟩⟩; · exact (hSne rfl).elim
  rcases T with ⟨_ | ⟨p₂, cs₂⟩⟩; · exact (hTne rfl).elim
  have hcs₁ : cs₁ = [] := List.eq_nil_of_length_eq_zero (by
    simp only [GeneralizedAP.dim_eq_length, List.length_cons] at hrank; omega)
  have hcs₂ : cs₂ = [] := List.eq_nil_of_length_eq_zero (by
    simp only [GeneralizedAP.dim_eq_length, List.length_cons] at hrank; omega)
  subst hcs₁ hcs₂
  set L₁ := p₁.bound + 1; set L₂ := p₂.bound + 1
  have hL₁_le : (L₁ : ℝ) ≤ (n : ℝ) ^ β := by
    simpa only [GeneralizedAP.prodSize_cons, GeneralizedAP.prodSize_nil, mul_one] using hpS
  have hL₂_le : (L₂ : ℝ) ≤ (n : ℝ) ^ β := by
    simpa only [GeneralizedAP.prodSize_cons, GeneralizedAP.prodSize_nil, mul_one] using hpT
  have hL_le : ((L₁ * L₂ : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β) := by
    rw [Nat.cast_mul]
    exact (mul_le_mul hL₁_le hL₂_le (Nat.cast_nonneg _) (by positivity)).trans_eq
      (by rw [← Real.rpow_add hn_pos, ← two_mul])
  have hmaxL_le : ((max L₁ L₂ : ℕ) : ℝ) ≤ (n : ℝ) ^ β := by push_cast; exact max_le hL₁_le hL₂_le
  set c : ℤ := (p₁.start : ℤ) - (p₂.start : ℤ)
  set a₁ : ℤ := (p₁.step : ℤ); set a₂ : ℤ := -(p₂.step : ℤ)
  have hp1_spec := hSc p₁ (List.mem_singleton.mpr rfl)
  have hp2_spec := hTc p₂ (List.mem_singleton.mpr rfl)
  have ha₁_pos : 0 < a₁ := Int.natCast_pos.mpr hp1_spec.1
  have ha₂_neg : a₂ < 0 := by dsimp only [a₂]; have : 0 < p₂.step := hp2_spec.1; omega
  have ha₁_abs : a₁.natAbs = p₁.step := Int.natAbs_natCast _
  have ha₂_abs : a₂.natAbs = p₂.step := by dsimp only [a₂]; rw [Int.natAbs_neg, Int.natAbs_natCast]
  set H : ℕ := ⌊Real.exp ((n : ℝ) ^ α)⌋₊
  set B := Finset.range L₁ ×ˢ Finset.range L₂
  let f : ℕ × ℕ → ℤ := fun u ↦ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)
  have hB_val : ∀ u ∈ B, 0 < f u ∧ f u ≤ H := fun u hu ↦ by
    rcases Finset.mem_product.mp hu with ⟨hu1, hu2⟩
    set s := p₁.start + u.1 * p₁.step; set t := p₂.start + u.2 * p₂.step
    have hs : s ∈ (GeneralizedAP.mk [p₁]).toFinset := GeneralizedAP.toFinset_singleton p₁ ▸
      ArithProg.mem_toFinset.mpr ⟨u.1, Nat.lt_succ_iff.mp (Finset.mem_range.mp hu1), rfl⟩
    have ht : t ∈ (GeneralizedAP.mk [p₂]).toFinset := GeneralizedAP.toFinset_singleton p₂ ▸
      ArithProg.mem_toFinset.mpr ⟨u.2, Nat.lt_succ_iff.mp (Finset.mem_range.mp hu2), rfl⟩
    have hval_eq : f u = (s : ℤ) - (t : ℤ) := by dsimp only [f, c, a₁, a₂, s, t]; push_cast; ring
    have hpos : (0 : ℤ) < (s : ℤ) - (t : ℤ) := hdiv.1 _ ⟨s, hs, t, ht, rfl⟩
    have hle_H : s - t ≤ H := Nat.le_floor ((Nat.cast_le.mpr (Nat.sub_le s t)).trans (hvS s hs).2)
    rw [hval_eq]; exact ⟨hpos, by omega⟩
  set P₁ := (scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁)).filter
    fun (p : ℕ) ↦ ¬ (p : ℤ) ∣ a₁ ∧ ¬ (p : ℤ) ∣ a₂
  set P₂ := (scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂)).filter
    fun (p : ℕ) ↦ ¬ (p : ℤ) ∣ a₁ ∧ ¬ (p : ℤ) ∣ a₂
  set P₃ := (scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₃)).filter
    fun (p : ℕ) ↦ ¬ (p : ℤ) ∣ a₁ ∧ ¬ (p : ℤ) ∣ a₂
  obtain ⟨hP₁_ge, hP₁_le⟩ := hb1 a₁ a₂ (ha₁_abs ▸ hp1_spec.1) (ha₁_abs ▸ hp1_spec.2.2)
    (ha₂_abs ▸ hp2_spec.1) (ha₂_abs ▸ hp2_spec.2.2)
  obtain ⟨hP₂_ge, hP₂_le⟩ := hb2 a₁ a₂ (ha₁_abs ▸ hp1_spec.1) (ha₁_abs ▸ hp1_spec.2.2)
    (ha₂_abs ▸ hp2_spec.1) (ha₂_abs ▸ hp2_spec.2.2)
  obtain ⟨hP₃_ge, hP₃_le⟩ := hb3 a₁ a₂ (ha₁_abs ▸ hp1_spec.1) (ha₁_abs ▸ hp1_spec.2.2)
    (ha₂_abs ▸ hp2_spec.1) (ha₂_abs ▸ hp2_spec.2.2)
  set D₁ := ⌊(2 / θ₁) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊
  set D₂ := ⌊(2 / θ₂) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊
  set D₃ := ⌊(2 / θ₃) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊
  have hD₁_real : (D₁ : ℝ) ≤ (2 / θ₁) * (n : ℝ) ^ α :=
    (Nat.floor_le (by positivity)).trans (div_le_self (by positivity) hlog_ge1)
  have hD₂_real : (D₂ : ℝ) ≤ (2 / θ₂) * (n : ℝ) ^ α :=
    (Nat.floor_le (by positivity)).trans (div_le_self (by positivity) hlog_ge1)
  have hD₃_real : (D₃ : ℝ) ≤ (2 / θ₃) * (n : ℝ) ^ α :=
    (Nat.floor_le (by positivity)).trans (div_le_self (by positivity) hlog_ge1)
  have hcap₁ : ∀ m : ℕ, 0 < m → m ≤ H → (P₁.filter fun p ↦ p ∣ m).card ≤ D₁ := fun m hm0 hmH ↦
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
      (hd1 m hm0 ((Nat.cast_le.mpr hmH).trans (Nat.floor_le (Real.exp_nonneg _))))
  have hcap₂ : ∀ m : ℕ, 0 < m → m ≤ H → (P₂.filter fun p ↦ p ∣ m).card ≤ D₂ := fun m hm0 hmH ↦
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
      (hd2 m hm0 ((Nat.cast_le.mpr hmH).trans (Nat.floor_le (Real.exp_nonneg _))))
  have hcap₃_u : ∀ u ∈ B, (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card ≤ D₃ := fun u hu ↦ by
    have hv := hB_val u hu
    have heq : (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u) = P₃.filter fun p ↦ p ∣ (f u).natAbs := by
      ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
    rw [heq]
    exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
      (hd3 (f u).natAbs (by omega)
        ((Nat.cast_le.mpr (by omega : (f u).natAbs ≤ H)).trans (Nat.floor_le (Real.exp_nonneg _))))
  have hcov₀ : ∀ t ∈ P₁ ×ˢ (P₂ ×ˢ P₃),
      ∃ u ∈ B, (t.1 : ℤ) ∣ f u ∧ (t.2.1 : ℤ) ∣ f u ∧ (t.2.2 : ℤ) ∣ f u := by
    intro t ht
    rcases Finset.mem_product.mp ht with ⟨hp1, h23⟩
    rcases Finset.mem_product.mp h23 with ⟨hp2, hp3⟩
    have h1r := (Finset.mem_filter.mp hp1).1
    have h2r := (Finset.mem_filter.mp hp2).1
    have h3r := (Finset.mem_filter.mp hp3).1
    have hprod_le : t.1 * t.2.1 * t.2.2 ≤ n := by
      have hreal : ((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) ≤ (n : ℝ) := by
        push_cast
        calc (t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)
            ≤ (n : ℝ) ^ θ₁ * (n : ℝ) ^ θ₂ * (n : ℝ) ^ θ₃ :=
              mul_le_mul (mul_le_mul (mem_scaledPrimeBand_le (by positivity) h1r)
                (mem_scaledPrimeBand_le (by positivity) h2r) (by positivity) (by positivity))
                (mem_scaledPrimeBand_le (by positivity) h3r) (by positivity) (by positivity)
          _ = (n : ℝ) ^ (θ₁ + θ₂ + θ₃) := by rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
          _ = (n : ℝ) := by rw [hsum, Real.rpow_one]
      exact_mod_cast hreal
    obtain ⟨_, ⟨s, hs, w, hw, rfl⟩, hdvd⟩ := hdiv.2 (t.1 * t.2.1 * t.2.2)
      (Nat.mul_pos (Nat.mul_pos (mem_scaledPrimeBand_prime h1r).pos
        (mem_scaledPrimeBand_prime h2r).pos) (mem_scaledPrimeBand_prime h3r).pos) hprod_le
    rw [GeneralizedAP.toFinset_singleton] at hs hw
    obtain ⟨j₁, hj₁, rfl⟩ := ArithProg.mem_toFinset.mp hs
    obtain ⟨j₂, hj₂, rfl⟩ := ArithProg.mem_toFinset.mp hw
    have hid : f (j₁, j₂) = ((p₁.start + j₁ * p₁.step : ℕ) : ℤ) -
        ((p₂.start + j₂ * p₂.step : ℕ) : ℤ) := by dsimp only [f, c, a₁, a₂]; push_cast; ring
    refine ⟨(j₁, j₂), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj₁),
      Finset.mem_range.mpr (Nat.lt_succ_of_le hj₂)⟩, ?_, ?_, ?_⟩
    · rw [hid]
      exact dvd_trans (by exact_mod_cast dvd_mul_of_dvd_left (dvd_mul_right t.1 t.2.1) _) hdvd
    · rw [hid]
      exact dvd_trans (by exact_mod_cast dvd_mul_of_dvd_left (dvd_mul_left t.2.1 t.1) _) hdvd
    · rw [hid]; exact dvd_trans (by exact_mod_cast dvd_mul_left t.2.2 _) hdvd
  have htriple : ∀ u ∈ B, ∀ v ∈ B, ∀ w ∈ B, det2 u v w ≠ 0 →
      (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u ∧ (p : ℤ) ∣ f v ∧ (p : ℤ) ∣ f w).card ≤ s₃ := by
    intro u hu v hv w hw hdet
    have hu1 := Finset.mem_range.mp (Finset.mem_product.mp hu).1
    have hu2 := Finset.mem_range.mp (Finset.mem_product.mp hu).2
    have hv1 := Finset.mem_range.mp (Finset.mem_product.mp hv).1
    have hv2 := Finset.mem_range.mp (Finset.mem_product.mp hv).2
    have hw1 := Finset.mem_range.mp (Finset.mem_product.mp hw).1
    have hw2 := Finset.mem_range.mp (Finset.mem_product.mp hw).2
    have hdet_bd : (det2 u v w).natAbs ≤ 2 * (L₁ * L₂) := by
      have ha : (((v.1 : ℤ) - u.1) * ((w.2 : ℤ) - u.2)).natAbs ≤ L₁ * L₂ := by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) (by omega)
      have hb : (((v.2 : ℤ) - u.2) * ((w.1 : ℤ) - u.1)).natAbs ≤ L₁ * L₂ := by
        rw [Int.natAbs_mul, mul_comm L₁ L₂]; exact Nat.mul_le_mul (by omega) (by omega)
      have htri := Int.natAbs_sub_le (((v.1 : ℤ) - u.1) * ((w.2 : ℤ) - u.2))
        (((v.2 : ℤ) - u.2) * ((w.1 : ℤ) - u.1))
      unfold det2; omega
    have hdet_real : ((det2 u v w).natAbs : ℝ) ≤ 2 * (n : ℝ) ^ (2 * β) :=
      (Nat.cast_le.mpr hdet_bd).trans (by rw [Nat.cast_mul, Nat.cast_ofNat]; linarith)
    refine (Finset.card_le_card (t := (scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₃)).filter
        fun p ↦ p ∣ (det2 u v w).natAbs) fun p hp ↦ ?_).trans
      (hs3_b (det2 u v w).natAbs (Int.natAbs_pos.mpr hdet) hdet_real)
    rcases Finset.mem_filter.mp hp with ⟨hpP3, hfu, hfv, hfw⟩
    rcases Finset.mem_filter.mp hpP3 with ⟨hpR, hnd1, _⟩
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (mem_scaledPrimeBand_prime hpR)
    have hmul_dvd : (p : ℤ) ∣ a₁ * det2 u v w := by
      rw [show a₁ * det2 u v w = (f v - f u) * ((w.2 : ℤ) - u.2) -
        (f w - f u) * ((v.2 : ℤ) - u.2) by unfold det2; dsimp only [f]; ring]
      exact dvd_sub (dvd_mul_of_dvd_left (dvd_sub hfv hfu) _)
        (dvd_mul_of_dvd_left (dvd_sub hfw hfu) _)
    exact Finset.mem_filter.mpr
      ⟨hpR, Int.ofNat_dvd_left.mp ((hpZ.dvd_or_dvd hmul_dvd).resolve_left hnd1)⟩
  set p₁_min := ⌊(1 / 2 : ℝ) * (n : ℝ) ^ θ₁⌋₊ + 1
  set p₂_min := ⌊(1 / 2 : ℝ) * (n : ℝ) ^ θ₂⌋₊ + 1
  have hp₁_min_gt : (1 / 2 : ℝ) * (n : ℝ) ^ θ₁ < (p₁_min : ℝ) := by
    dsimp only [p₁_min]; exact_mod_cast Nat.lt_floor_add_one _
  have hp₂_min_gt : (1 / 2 : ℝ) * (n : ℝ) ^ θ₂ < (p₂_min : ℝ) := by
    dsimp only [p₂_min]; exact_mod_cast Nat.lt_floor_add_one _
  set C_line : ℕ := ⌊C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap⌋₊ + 1
  have hline : ∀ ℓ : (ℤ × ℤ) × ℤ, IsPrimDir ℓ.1 →
      ((P₁ ×ˢ P₂).filter fun pq ↦
        ∃ u ∈ B.filter (onLine ℓ), (pq.1 : ℤ) ∣ f u ∧ (pq.2 : ℤ) ∣ f u).card ≤ C_line := by
    intro ℓ hprim
    have hbd := line_pair_capacity_bound (L₁ := L₁) (L₂ := L₂) (H := H) (D₁ := D₁) (D₂ := D₂)
      (p₂_min := p₂_min) (r₁ := r₁) (c := c) (a₁ := a₁) (a₂ := a₂) (P₁ := P₁) (P₂ := P₂)
      (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) hprim
      (fun p hp ↦ mem_scaledPrimeBand_prime (Finset.mem_filter.mp hp).1)
      (fun p hp ↦ mem_scaledPrimeBand_prime (Finset.mem_filter.mp hp).1)
      (fun p hp ↦ Nat.succ_le_of_lt
        (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1)
      hB_val hcap₁ hcap₂
      (fun t ht0 htL ↦ (Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.filter_subset _ _))).trans
        (hr1_b t ht0 (by rw [one_mul]; exact (Nat.cast_le.mpr htL.le).trans hmaxL_le)))
    have hreal := hbd.trans (line_cap_real_bound hn4 hlog_ge1 hθ₁_pos hθ₂_pos hP₁_le hP₂_le
      hD₁_real hD₂_real hmaxL_le hp₂_min_gt hl1)
    have hCline_gt : C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap < (C_line : ℝ) := by
      dsimp only [C_line]; exact_mod_cast Nat.lt_floor_add_one _
    exact_mod_cast (hreal.trans_lt hCline_gt).le
  have hhalt_cond : ((B.card * D₃ : ℕ) : ℝ) * ((n : ℝ) ^ (-η₀)) ^ T_max < 1 := by
    have hBD : ((B.card * D₃ : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β) * ((2 / θ₃) * (n : ℝ) ^ α) := by
      rw [Nat.cast_mul, Finset.card_product, Finset.card_range, Finset.card_range]
      exact mul_le_mul hL_le hD₃_real (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_right hBD (by positivity)).trans_lt hht
  have hCline_le : (C_line : ℝ) ≤ C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap + 1 := by
    dsimp only [C_line]; push_cast
    linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap)]
  obtain ⟨M, hM_sub, hM_ge, hM_sol_B⟩ := extract_heavy_pairs_from_potential_drop
    (L₁ := L₁) (L₂ := L₂) (D₃ := D₃) (s₃ := s₃) (C_line := C_line) (T_max := T_max)
    (P₁ := P₁) (P₂ := P₂) (P₃ := P₃) (f := f)
    hn4 (by positivity) hP₁_ge hP₂_ge hP₃_ge hP₃_le hl3 hCline_le
    hcap₃_u htriple hline hcov₀ hhalt_cond hsv hve
  set V : ℕ := ⌊(n : ℝ) ^ (θ₃ / 3 - η)⌋₊ + 2
  have hV_ge2 : 2 ≤ V := by omega
  have hV1_gt : (n : ℝ) ^ (θ₃ / 3 - η) < ((V - 1 : ℕ) : ℝ) := by
    have : V - 1 = ⌊(n : ℝ) ^ (θ₃ / 3 - η)⌋₊ + 1 := by omega
    rw [this]; exact_mod_cast Nat.lt_floor_add_one _
  have h4way := four_way_pair_classification (Nat.succ_pos _) (Nat.succ_pos _) hV_ge2
    (Nat.succ_pos _) (Nat.succ_pos _) ha₁_pos ha₂_neg
    (hdj12.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    (fun p hp ↦ mem_scaledPrimeBand_prime (Finset.mem_filter.mp hp).1)
    (fun p hp ↦ mem_scaledPrimeBand_prime (Finset.mem_filter.mp hp).1)
    (fun p hp ↦ Nat.succ_le_of_lt
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1)
    (fun p hp ↦ Nat.succ_le_of_lt
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1)
    (fun p hp ↦ (Finset.mem_filter.mp hp).2.1) (fun p hp ↦ (Finset.mem_filter.mp hp).2.1)
    hB_val hcap₁ hcap₂ hM_sub hM_sol_B
  dsimp only at h4way
  have hV1p_gt : (1 / 4) * (n : ℝ) ^ (1 - 2 * θ₃ / 3 - η) <
      ((V - 1 : ℕ) : ℝ) * ((p₁_min : ℝ) * (p₂_min : ℝ)) := by
    have hm := mul_lt_mul'' hV1_gt
      (mul_lt_mul'' hp₁_min_gt hp₂_min_gt (by positivity) (by positivity))
      (by positivity) (by positivity)
    rw [show (n : ℝ) ^ (θ₃ / 3 - η) * ((1 / 2) * (n : ℝ) ^ θ₁ * ((1 / 2) * (n : ℝ) ^ θ₂)) =
      (1 / 4) * ((n : ℝ) ^ (θ₃ / 3 - η) * (n : ℝ) ^ θ₁ * (n : ℝ) ^ θ₂) by ring,
      ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
      show θ₃ / 3 - η + θ₁ + θ₂ = 1 - 2 * θ₃ / 3 - η by linarith] at hm
    exact hm
  rcases h4way with hBr1 | hBr2 | hBr3 | hBr4
  · exfalso
    have h1 : (V : ℝ) * ((p₁_min : ℝ) * (p₂_min : ℝ)) ≤ 25 * ((L₁ * L₂ : ℕ) : ℝ) := by
      exact_mod_cast hBr1
    have hV_ge : ((V - 1 : ℕ) : ℝ) ≤ (V : ℝ) := by exact_mod_cast Nat.sub_le V 1
    have h2 : ((V - 1 : ℕ) : ℝ) * ((p₁_min : ℝ) * (p₂_min : ℝ)) ≤
        (V : ℝ) * ((p₁_min : ℝ) * (p₂_min : ℝ)) :=
      mul_le_mul_of_nonneg_right hV_ge (by positivity)
    linarith
  · exfalso
    set Full := scaledPrimeBand (1 / 2) (n : ℝ)
    set D_full := ⌊2 * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊
    have hfull_cov : Full.card ≤ (B.image f).card * D_full := by
      have hsub : Full ⊆ (B.image f).biUnion fun m ↦ Full.filter fun (p : ℕ) ↦ (p : ℤ) ∣ m := by
        intro p hp
        have hp_le : p ≤ n := by exact_mod_cast mem_scaledPrimeBand_le (by positivity) hp
        obtain ⟨_, ⟨s, hs, t, ht, rfl⟩, hdvd⟩ := hdiv.2 p (mem_scaledPrimeBand_prime hp).pos hp_le
        rw [GeneralizedAP.toFinset_singleton] at hs ht
        obtain ⟨j₁, hj₁, rfl⟩ := ArithProg.mem_toFinset.mp hs
        obtain ⟨j₂, hj₂, rfl⟩ := ArithProg.mem_toFinset.mp ht
        have huB : (j₁, j₂) ∈ B := Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj₁),
           Finset.mem_range.mpr (Nat.lt_succ_of_le hj₂)⟩
        have hid : f (j₁, j₂) = ((p₁.start + j₁ * p₁.step : ℕ) : ℤ) -
            ((p₂.start + j₂ * p₂.step : ℕ) : ℤ) := by dsimp only [f, c, a₁, a₂]; push_cast; ring
        exact Finset.mem_biUnion.mpr ⟨f (j₁, j₂), Finset.mem_image_of_mem f huB,
          Finset.mem_filter.mpr ⟨hp, hid ▸ hdvd⟩⟩
      calc Full.card ≤ ∑ m ∈ B.image f, (Full.filter fun (p : ℕ) ↦ (p : ℤ) ∣ m).card :=
            (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ ≤ ∑ _m ∈ B.image f, D_full := Finset.sum_le_sum fun m hm ↦ by
            rcases Finset.mem_image.mp hm with ⟨u, huB, rfl⟩
            have hv := hB_val u huB
            have heq : (Full.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u) =
                (scaledPrimeBand (1 / 2) ((n : ℝ) ^ (1 : ℝ))).filter fun p ↦ p ∣ (f u).natAbs := by
              rw [Real.rpow_one]; ext p; simp only [Full, Finset.mem_filter, Int.ofNat_dvd_left]
            rw [heq]
            exact hfd (f u).natAbs (by omega)
              ((Nat.cast_le.mpr (by omega : (f u).natAbs ≤ H)).trans
                (Nat.floor_le (Real.exp_nonneg _)))
        _ = (B.image f).card * D_full := by rw [Finset.sum_const, smul_eq_mul]
    have hmul_nat : Full.card * (V - 1) ≤ 2 * (L₁ * L₂) * D_full :=
      (Nat.mul_le_mul_right (V - 1) hfull_cov).trans
        (by rw [show (B.image f).card * D_full * (V - 1) =
              ((B.image f).card * (V - 1)) * D_full by ring]
            exact Nat.mul_le_mul_right D_full hBr2)
    have hmul_real : (Full.card : ℝ) * ((V - 1 : ℕ) : ℝ) ≤
        2 * ((L₁ * L₂ : ℕ) : ℝ) * (D_full : ℝ) := by exact_mod_cast hmul_nat
    have hLHS : (1 / 4) * (n : ℝ) ^ (1 + θ₃ / 3 - η) / Real.log (n : ℝ) <
        (Full.card : ℝ) * ((V - 1 : ℕ) : ℝ) := by
      have hm : (1 / 4) * (n : ℝ) / Real.log (n : ℝ) * (n : ℝ) ^ (θ₃ / 3 - η) <
          (Full.card : ℝ) * ((V - 1 : ℕ) : ℝ) :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_left hV1_gt (by positivity))
          (mul_le_mul_of_nonneg_right hfb (by positivity))
      rw [show (1 / 4) * (n : ℝ) / Real.log (n : ℝ) * (n : ℝ) ^ (θ₃ / 3 - η) =
        (1 / 4) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (θ₃ / 3 - η)) / Real.log (n : ℝ) by
          rw [Real.rpow_one]; ring, ← Real.rpow_add hn_pos,
        show (1 : ℝ) + (θ₃ / 3 - η) = 1 + θ₃ / 3 - η by ring] at hm
      exact hm
    have hRHS : 2 * ((L₁ * L₂ : ℕ) : ℝ) * (D_full : ℝ) ≤
        2 * (n : ℝ) ^ (2 * β) * (2 * (n : ℝ) ^ α) / Real.log (n : ℝ) := by
      have hDf : (D_full : ℝ) ≤ 2 * (n : ℝ) ^ α / Real.log (n : ℝ) := Nat.floor_le (by positivity)
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hL_le (by norm_num : (0 : ℝ) ≤ 2)) hDf
        (by positivity) (by positivity)
      linarith [show 2 * (n : ℝ) ^ (2 * β) * (2 * (n : ℝ) ^ α / Real.log (n : ℝ)) =
        2 * (n : ℝ) ^ (2 * β) * (2 * (n : ℝ) ^ α) / Real.log (n : ℝ) by ring]
    have hlt_nodiv := (div_lt_div_iff_of_pos_right (by linarith : 0 < Real.log (n : ℝ))).mp
      (hLHS.trans_le (hmul_real.trans hRHS))
    linarith
  · exfalso
    have h1 : ((V - 1 : ℕ) : ℝ) * ((p₁_min : ℝ) * (p₂_min : ℝ)) < ((max L₁ L₂ : ℕ) : ℝ) := by
      exact_mod_cast hBr3
    linarith
  · obtain ⟨Dstar, W₁, W₂, hA1, hB1, hAB_le, hDstar_pos, hW₁_pos, hW₁_le, hW₂_pos, hW₂_le,
        hDWW_ge, hDstar_spec, hdeg₁, hdeg₂⟩ := extract_shrunken_box_from_M1a
      (L₁ := L₁) (L₂ := L₂) (H := H) (V := V) (D₁ := D₁) (D₂ := D₂) (D₃ := D₃)
      (p₁_min := p₁_min) (p₂_min := p₂_min) (T_max := T_max) (a₁ := a₁) (a₂ := a₂)
      hn4 hV_ge2 (Nat.succ_pos _) (Nat.succ_pos _) hθ₁_pos hθ₂_pos hClog_pos
      hL_le hV1_gt hp₁_min_gt hp₂_min_gt hP₁_ge hP₁_le hP₂_ge hP₂_le hD₁_real hD₂_real
      hl1 hl2 hl3 hM_ge hcap₁ hcap₂ hBr4 hkl4 hkl5
    exact ⟨n, hnN, P₁, P₂, Dstar, L₁ / (V - 1), L₂ / (V - 1), W₁, W₂, D₁, D₂, a₁, a₂,
      Finset.filter_subset _ _, Finset.filter_subset _ _,
      fun p hp ↦ (Finset.mem_filter.mp hp).2.1, fun p hp ↦ (Finset.mem_filter.mp hp).2.1,
      hP₁_le, hP₂_le, hD₁_real, hD₂_real, hA1, hB1, hAB_le, hDstar_pos, hW₁_pos, hW₁_le,
      hW₂_pos, hW₂_le, hDWW_ge, hDstar_spec, hdeg₁, hdeg₂⟩

/-! ### Headline Unconditional Super-Chebyshev Refutation Theorems -/

/-- **Headline Theorem 1 (Super-Chebyshev Refutation of Unrestricted Rank-2 Umans-Wang):**
For every `0 < α < 1 / 3` and every `β` with `2 * β < 1 - 5 * α / 6`, the unrestricted rank-2
strong divisor conjecture `BoundedRankStrongDivisorConjecture 2 α β` is FALSE. This unconditionally
breaks the Chebyshev barrier `2 * β < 1 - α` across the entire subcritical range `0 < α < 1 / 3`. -/
theorem not_boundedRankStrongDivisorConjecture_two_superChebyshev
    (α β : ℝ) (hα₀ : 0 < α) (hα : α < 1 / 3) (hβ : 2 * β < 1 - 5 * α / 6) :
    ¬ BoundedRankStrongDivisorConjecture 2 α β := by
  intro hconj0
  set β' := max β ((1 - 5 * α / 6) / 4)
  have hβ' : 2 * β' < 1 - 5 * α / 6 := by
    dsimp only [β']; simp only [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), max_lt_iff]
    exact ⟨hβ, by linarith⟩
  have hconj : BoundedRankStrongDivisorConjecture 2 α β' :=
    boundedRankStrongDivisorConjecture_mono_beta (le_max_left β _) hconj0
  set γ := (1 - 5 * α / 6) - 2 * β'
  have hγ_eq : γ = (1 - 5 * α / 6) - 2 * β' := rfl
  have hγ : 0 < γ := by linarith
  set ε := min ((1 - 3 * α) / 10) (min (γ / 10) (1 / 40))
  have hε₀ : 0 < ε := by
    have : 0 < 1 - 3 * α := by linarith
    positivity
  have hε1 : ε ≤ (1 - 3 * α) / 10 := min_le_left _ _
  have hε2 : ε ≤ γ / 10 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε3 : ε ≤ 1 / 40 := le_trans (min_le_right _ _) (min_le_right _ _)
  set η := min (γ / 10) (min (α / 2) (1 / 40))
  have hη₀ : 0 < η := by positivity
  have hη1 : η ≤ γ / 10 := min_le_left _ _
  have hη2 : η ≤ α / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hη3 : η ≤ 1 / 40 := le_trans (min_le_right _ _) (min_le_right _ _)
  set θ₁ := α + ε; set θ₃ := α + 2 * ε; set θ₂ := 1 - 2 * α - 3 * ε
  set X := 2 * β' - 2 * θ₃ / 3 + 2 * η
  set δ := min (γ / 20) (min ((θ₂ - α) / 2) (θ₁ / 4))
  have hδ₀ : 0 < δ := by
    have : 0 < θ₂ - α := by dsimp only [θ₂]; linarith
    have : 0 < θ₁ := by dsimp only [θ₁]; linarith
    positivity
  have hδ1 : δ ≤ γ / 20 := min_le_left _ _
  have hδ2 : δ ≤ (θ₂ - α) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ3 : δ ≤ θ₁ / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  set s₁ : ℕ := ⌊max X 0 / θ₁⌋₊ + 1
  have hs₁_gt : X < ((s₁ + 1 : ℕ) : ℝ) * θ₁ := by
    have hθ₁p : 0 < θ₁ := by dsimp only [θ₁]; linarith
    have h1 := (div_lt_iff₀ hθ₁p).mp (Nat.lt_floor_add_one (max X 0 / θ₁))
    have h2 : X ≤ max X 0 := le_max_left _ _
    push_cast [s₁]; linarith
  have hev_fin : ∀ᶠ n : ℕ in Filter.atTop,
      1 ≤ n ∧
      (∀ m : ℕ, 0 < m → (m : ℝ) ≤ 2 * (n : ℝ) ^ X →
        ((scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁)).filter fun p ↦ p ∣ m).card ≤ s₁) ∧
      (2 * (2 / θ₂)) * (n : ℝ) ^ (θ₁ + α) < (n : ℝ) ^ (θ₁ + θ₂ - δ) ∧
      Real.sqrt (2 * (s₁ : ℝ)) * (n : ℝ) ^ (θ₂ + θ₁ / 2) < (1 / 2) * (n : ℝ) ^ (θ₁ + θ₂ - δ) ∧
      400 * Real.sqrt (2 * (s₁ : ℝ)) * (n : ℝ) ^ (X + θ₁ / 2) <
        (1 / 2) * (n : ℝ) ^ (θ₁ + θ₂ - δ) := by
    have hθ₂p : 0 < θ₂ := by dsimp only [θ₂]; linarith
    have hs₁p : (0 : ℝ) < Real.sqrt (2 * (s₁ : ℝ)) := by positivity
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ),
      eventually_band_divisors_const_le (θ := θ₁) (by norm_num : (0 : ℝ) < 2) hs₁_gt,
      eventually_rpow_lt_const_mul_rpow (γ₁ := θ₁ + α) (γ₂ := θ₁ + θ₂ - δ)
        (c := 1 / (2 * (2 / θ₂))) (by positivity) (by dsimp only [θ₁, θ₂]; linarith),
      eventually_rpow_lt_const_mul_rpow (γ₁ := θ₂ + θ₁ / 2) (γ₂ := θ₁ + θ₂ - δ)
        (c := 1 / (2 * Real.sqrt (2 * (s₁ : ℝ)))) (by positivity) (by dsimp only [θ₁]; linarith),
      eventually_rpow_lt_const_mul_rpow (γ₁ := X + θ₁ / 2) (γ₂ := θ₁ + θ₂ - δ)
        (c := 1 / (800 * Real.sqrt (2 * (s₁ : ℝ)))) (by positivity)
        (by dsimp only [X, θ₁, θ₂, θ₃, γ]; linarith)] with n hn1 hdiv h1 h2 h3
    refine ⟨hn1, hdiv, ?_, ?_, ?_⟩
    · have hm := mul_lt_mul_of_pos_left h1 (show (0 : ℝ) < 2 * (2 / θ₂) by positivity)
      rwa [show 2 * (2 / θ₂) * (1 / (2 * (2 / θ₂)) * (n : ℝ) ^ (θ₁ + θ₂ - δ)) =
        (n : ℝ) ^ (θ₁ + θ₂ - δ) by field_simp] at hm
    · have hm := mul_lt_mul_of_pos_left h2 hs₁p
      rwa [show Real.sqrt (2 * (s₁ : ℝ)) *
        (1 / (2 * Real.sqrt (2 * (s₁ : ℝ))) * (n : ℝ) ^ (θ₁ + θ₂ - δ)) =
        (1 / 2) * (n : ℝ) ^ (θ₁ + θ₂ - δ) by field_simp] at hm
    · have hm := mul_lt_mul_of_pos_left h3
        (show (0 : ℝ) < 400 * Real.sqrt (2 * (s₁ : ℝ)) by positivity)
      rwa [show 400 * Real.sqrt (2 * (s₁ : ℝ)) *
        (1 / (800 * Real.sqrt (2 * (s₁ : ℝ))) * (n : ℝ) ^ (θ₁ + θ₂ - δ)) =
        (1 / 2) * (n : ℝ) ^ (θ₁ + θ₂ - δ) by field_simp; ring] at hm
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev_fin
  obtain ⟨n, hnN, P₁, P₂, Dstar, A, B_y, W₁, W₂, _, D₂, a₁, a₂,
    hP₁_sub, hP₂_sub, hP₁_nd, hP₂_nd, hP₁_le, hP₂_le, _, hD₂_le,
    hA1, hB1, hAB_le, hDstar_pos, _, _, _, hW₂_le, hDWW_ge, hDstar_spec, hdeg₁, hdeg₂⟩ :=
    extract_shrunken_box_witness (θ₁ := θ₁) (θ₂ := θ₂) (θ₃ := θ₃) (η := η) (δ := δ)
      hα₀ hη₀ hδ₀ (by dsimp only [θ₁]; linarith) (by dsimp only [θ₂]; linarith)
      (by dsimp only [θ₃]; linarith) (by dsimp only [θ₁, θ₂, θ₃]; ring)
      (Or.inl ⟨by dsimp only [θ₁, θ₃]; linarith, by dsimp only [θ₂, θ₃]; linarith⟩)
      (by dsimp only [θ₃]; linarith) (by dsimp only [θ₃, γ]; linarith)
      (by dsimp only [θ₃, γ]; linarith)
      (by dsimp only [θ₁, θ₂, θ₃, γ]; linarith) (by dsimp only [θ₁, θ₂, θ₃, γ]; linarith)
      (by dsimp only [θ₁, θ₂]; linarith) (by dsimp only [θ₁, θ₂, γ]; linarith) hconj N
  obtain ⟨hn1, hdiv₁, hlt1, hlt2, hlt3⟩ := hN n hnN
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hcodeg₁ := shrunken_box_codeg_le (a₂ := a₂) hP₁_sub hP₁_nd hAB_le hDstar_spec hdiv₁
  have hsum₂ := shrunken_box_sum_deg_le hn1 hA1 hB1 hP₂_sub hP₂_nd hP₂_le hAB_le hDstar_spec hdeg₂
  rcases forward_kst_bound Dstar P₁ (fun d (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) hdeg₁ hcodeg₁
    with hsmall | hbig
  · have hnat : Dstar.card * W₁ * W₂ ≤ 2 * P₁.card * D₂ := Nat.mul_le_mul hsmall hW₂_le
    have hreal : ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) ≤ (2 * (2 / θ₂)) * (n : ℝ) ^ (θ₁ + α) := by
      have hc : ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) ≤ 2 * (P₁.card : ℝ) * (D₂ : ℝ) := by
        exact_mod_cast hnat
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hP₁_le (by norm_num : (0 : ℝ) ≤ 2)) hD₂_le
        (by positivity) (by positivity)
      rw [show 2 * (n : ℝ) ^ θ₁ * ((2 / θ₂) * (n : ℝ) ^ α) =
        (2 * (2 / θ₂)) * ((n : ℝ) ^ θ₁ * (n : ℝ) ^ α) by ring, ← Real.rpow_add hn_pos] at hm
      exact hc.trans hm
    linarith
  · have hW1_sq : W₁ ^ 2 ≤ 2 * s₁ * P₁.card := by
      have h1 : Dstar.card ^ 2 * W₁ ^ 2 ≤ Dstar.card ^ 2 * (2 * s₁ * P₁.card) := by
        linarith [show (Dstar.card * W₁) ^ 2 = Dstar.card ^ 2 * W₁ ^ 2 by ring,
          show 2 * s₁ * P₁.card * Dstar.card ^ 2 = Dstar.card ^ 2 * (2 * s₁ * P₁.card) by ring]
      exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos hDstar_pos)
    have hW1_real : (W₁ : ℝ) ≤ Real.sqrt (2 * (s₁ : ℝ)) * (n : ℝ) ^ (θ₁ / 2) := by
      have h1 : (W₁ : ℝ) ≤ Real.sqrt (2 * (s₁ : ℝ) * (n : ℝ) ^ θ₁) := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg W₁)]
        exact Real.sqrt_le_sqrt
          ((by exact_mod_cast hW1_sq : (W₁ : ℝ) ^ 2 ≤ 2 * (s₁ : ℝ) * (P₁.card : ℝ)).trans
            (mul_le_mul_of_nonneg_left hP₁_le (by positivity)))
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((n : ℝ) ^ θ₁),
        ← Real.rpow_mul hn_pos.le, show θ₁ * (1 / 2) = θ₁ / 2 by ring] at h1
      exact h1
    have hprod : ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) ≤
        Real.sqrt (2 * (s₁ : ℝ)) * (n : ℝ) ^ (θ₂ + θ₁ / 2) +
          400 * Real.sqrt (2 * (s₁ : ℝ)) * (n : ℝ) ^ (X + θ₁ / 2) := by
      have hrew : ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) = ((Dstar.card * W₂ : ℕ) : ℝ) * (W₁ : ℝ) := by
        push_cast; ring
      rw [hrew]
      have hm := mul_le_mul hsum₂ hW1_real (by positivity) (by positivity)
      rw [show ((n : ℝ) ^ θ₂ + 400 * (n : ℝ) ^ X) *
          (Real.sqrt (2 * (s₁ : ℝ)) * (n : ℝ) ^ (θ₁ / 2)) =
        Real.sqrt (2 * (s₁ : ℝ)) * ((n : ℝ) ^ θ₂ * (n : ℝ) ^ (θ₁ / 2)) +
          400 * Real.sqrt (2 * (s₁ : ℝ)) * ((n : ℝ) ^ X * (n : ℝ) ^ (θ₁ / 2)) by ring,
        ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos] at hm
      exact hm
    linarith

private theorem reverseKST_finite_contradiction
    {n A B_y W₁ W₂ D₂ s₂ : ℕ} {α θ₁ θ₂ X δ : ℝ} {a₁ a₂ : ℤ}
    {P₁ P₂ : Finset ℕ} {Dstar : Finset (ℤ × ℤ)}
    (hn1 : 1 ≤ n) (hA1 : 1 ≤ A) (hB1 : 1 ≤ B_y)
    (hDstar_pos : 1 ≤ Dstar.card) (hW₂_le : W₂ ≤ D₂)
    (hP₁_sub : P₁ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁))
    (hP₂_sub : P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂))
    (hP₁_nd : ∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁) (hP₂_nd : ∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁)
    (hP₁_le : (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁) (hP₂_le : (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂)
    (hD₂_le : (D₂ : ℝ) ≤ (2 / θ₂) * (n : ℝ) ^ α)
    (hAB_le : ((A * B_y : ℕ) : ℝ) ≤ (n : ℝ) ^ X)
    (hDWW_ge : (n : ℝ) ^ (θ₁ + θ₂ - δ) ≤ ((Dstar.card * W₁ * W₂ : ℕ) : ℝ))
    (hDstar_spec : ∀ d ∈ Dstar, IsPrimDir d ∧ 1 ≤ d.1 ∧ d.1 ≤ (A : ℤ) ∧
      1 ≤ d.2.natAbs ∧ d.2.natAbs ≤ B_y)
    (hdeg₁ : ∀ d ∈ Dstar, W₁ ≤ (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card)
    (hdeg₂ : ∀ d ∈ Dstar, W₂ ≤ (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card)
    (hdiv₁ : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ 2 * (n : ℝ) ^ X →
      ((scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁)).filter fun p ↦ p ∣ m).card ≤ 1)
    (hdiv₂ : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ 2 * (n : ℝ) ^ X →
      ((scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂)).filter fun p ↦ p ∣ m).card ≤ s₂)
    (hlt1 : (n : ℝ) ^ θ₂ + 400 * (n : ℝ) ^ X < (n : ℝ) ^ (θ₁ + θ₂ - δ))
    (hlt2 : (8 / θ₂) * (n : ℝ) ^ (2 * θ₁ + θ₂ + α) < (n : ℝ) ^ (2 * θ₁ + 2 * θ₂ - 2 * δ))
    (hlt3 : 2 * Real.sqrt (2 * (s₂ : ℝ)) * (n : ℝ) ^ (2 * θ₁ + 3 * θ₂ / 2) +
      800 * Real.sqrt (2 * (s₂ : ℝ)) * (n : ℝ) ^ (2 * θ₁ + X + θ₂ / 2) <
      (n : ℝ) ^ (2 * θ₁ + 2 * θ₂ - 2 * δ)) : False := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsum₂ := shrunken_box_sum_deg_le hn1 hA1 hB1 hP₂_sub hP₂_nd hP₂_le hAB_le hDstar_spec hdeg₂
  by_cases hW1_le1 : W₁ ≤ 1
  · have hle : ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) ≤ ((Dstar.card * W₂ : ℕ) : ℝ) := by
      have hnat : Dstar.card * W₁ * W₂ ≤ Dstar.card * W₂ := by
        calc Dstar.card * W₁ * W₂ ≤ Dstar.card * 1 * W₂ :=
              Nat.mul_le_mul_right W₂ (Nat.mul_le_mul_left _ hW1_le1)
          _ = Dstar.card * W₂ := by ring
      exact_mod_cast hnat
    linarith
  have hcodeg₁ := shrunken_box_codeg_le (a₂ := a₂) hP₁_sub hP₁_nd hAB_le hDstar_spec hdiv₁
  have hcodeg₂ := shrunken_box_codeg_le (a₂ := a₂) hP₂_sub hP₂_nd hAB_le hDstar_spec hdiv₂
  have hrev := reverse_kst_s1_bound Dstar P₁ (fun d (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2)
    hdeg₁ hcodeg₁
  have hDW1_sq : ((Dstar.card * W₁ ^ 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (2 * θ₁) := by
    have hnat : Dstar.card * W₁ ^ 2 ≤ 2 * P₁.card ^ 2 := by
      have h1 : W₁ ^ 2 ≤ 2 * (W₁ * (W₁ - 1)) := by
        obtain ⟨m, rfl⟩ : ∃ m, W₁ = m + 2 := ⟨W₁ - 2, by omega⟩
        have : m + 2 - 1 = m + 1 := by omega
        rw [this, pow_two]; nlinarith
      have h2 : P₁.card * (P₁.card - 1) ≤ P₁.card ^ 2 := by
        rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      calc Dstar.card * W₁ ^ 2 ≤ Dstar.card * (2 * (W₁ * (W₁ - 1))) := Nat.mul_le_mul_left _ h1
        _ = 2 * (Dstar.card * (W₁ * (W₁ - 1))) := by ring
        _ ≤ 2 * (P₁.card * (P₁.card - 1)) := Nat.mul_le_mul_left 2 hrev
        _ ≤ 2 * P₁.card ^ 2 := Nat.mul_le_mul_left 2 h2
    have hcast : ((Dstar.card * W₁ ^ 2 : ℕ) : ℝ) ≤ 2 * (P₁.card : ℝ) ^ 2 := by exact_mod_cast hnat
    have hsq : (P₁.card : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * θ₁) := by
      calc (P₁.card : ℝ) ^ 2 ≤ ((n : ℝ) ^ θ₁) ^ 2 := pow_le_pow_left₀ (by positivity) hP₁_le 2
        _ = (n : ℝ) ^ (2 * θ₁) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ θ₁), ← Real.rpow_mul hn_pos.le]; congr 1; ring
    linarith
  have hsq_lb : (n : ℝ) ^ (2 * θ₁ + 2 * θ₂ - 2 * δ) ≤ ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hDWW_ge 2
    rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le] at h1
    convert h1 using 2; push_cast; ring
  have hid : ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) ^ 2 =
      ((Dstar.card * W₁ ^ 2 : ℕ) : ℝ) * ((Dstar.card * W₂ : ℕ) : ℝ) * (W₂ : ℝ) := by
    push_cast; ring
  rcases forward_kst_bound Dstar P₂ (fun d (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) hdeg₂ hcodeg₂
    with hsmall₂ | hbig₂
  · have hDW2_le : ((Dstar.card * W₂ : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ θ₂ :=
      (by exact_mod_cast hsmall₂ : ((Dstar.card * W₂ : ℕ) : ℝ) ≤ 2 * (P₂.card : ℝ)).trans
        (by linarith)
    have hW2_real : (W₂ : ℝ) ≤ (2 / θ₂) * (n : ℝ) ^ α := (Nat.cast_le.mpr hW₂_le).trans hD₂_le
    have hprod : ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) ^ 2 ≤ (8 / θ₂) * (n : ℝ) ^ (2 * θ₁ + θ₂ + α) := by
      rw [hid]
      have hm := mul_le_mul (mul_le_mul hDW1_sq hDW2_le (by positivity) (by positivity)) hW2_real
        (by positivity) (by positivity)
      rw [show 2 * (n : ℝ) ^ (2 * θ₁) * (2 * (n : ℝ) ^ θ₂) * ((2 / θ₂) * (n : ℝ) ^ α) =
        (8 / θ₂) * ((n : ℝ) ^ (2 * θ₁) * (n : ℝ) ^ θ₂ * (n : ℝ) ^ α) by ring,
        ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos] at hm
      exact hm
    linarith
  · have hW2_sq : W₂ ^ 2 ≤ 2 * s₂ * P₂.card := by
      have h1 : Dstar.card ^ 2 * W₂ ^ 2 ≤ Dstar.card ^ 2 * (2 * s₂ * P₂.card) := by
        linarith [show (Dstar.card * W₂) ^ 2 = Dstar.card ^ 2 * W₂ ^ 2 by ring,
          show 2 * s₂ * P₂.card * Dstar.card ^ 2 = Dstar.card ^ 2 * (2 * s₂ * P₂.card) by ring]
      exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos hDstar_pos)
    have hW2_real : (W₂ : ℝ) ≤ Real.sqrt (2 * (s₂ : ℝ)) * (n : ℝ) ^ (θ₂ / 2) := by
      have h1 : (W₂ : ℝ) ≤ Real.sqrt (2 * (s₂ : ℝ) * (n : ℝ) ^ θ₂) := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg W₂)]
        exact Real.sqrt_le_sqrt
          ((by exact_mod_cast hW2_sq : (W₂ : ℝ) ^ 2 ≤ 2 * (s₂ : ℝ) * (P₂.card : ℝ)).trans
            (mul_le_mul_of_nonneg_left hP₂_le (by positivity)))
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((n : ℝ) ^ θ₂),
        ← Real.rpow_mul hn_pos.le, show θ₂ * (1 / 2) = θ₂ / 2 by ring] at h1
      exact h1
    have hprod : ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) ^ 2 ≤
        2 * Real.sqrt (2 * (s₂ : ℝ)) * (n : ℝ) ^ (2 * θ₁ + 3 * θ₂ / 2) +
          800 * Real.sqrt (2 * (s₂ : ℝ)) * (n : ℝ) ^ (2 * θ₁ + X + θ₂ / 2) := by
      rw [hid]
      have hm := mul_le_mul (mul_le_mul hDW1_sq hsum₂ (by positivity) (by positivity)) hW2_real
        (by positivity) (by positivity)
      rw [show 2 * (n : ℝ) ^ (2 * θ₁) * ((n : ℝ) ^ θ₂ + 400 * (n : ℝ) ^ X) *
          (Real.sqrt (2 * (s₂ : ℝ)) * (n : ℝ) ^ (θ₂ / 2)) =
        2 * Real.sqrt (2 * (s₂ : ℝ)) * ((n : ℝ) ^ (2 * θ₁) * (n : ℝ) ^ θ₂ * (n : ℝ) ^ (θ₂ / 2)) +
          800 * Real.sqrt (2 * (s₂ : ℝ)) * ((n : ℝ) ^ (2 * θ₁) * (n : ℝ) ^ X * (n : ℝ) ^ (θ₂ / 2))
          by ring,
        ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
        ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos] at hm
      convert hm using 4; ring
    linarith

/-- **Headline Theorem 2 (Reverse-KST Upgrade for `3 / 10 < α < 1 / 3`):**
For every `3 / 10 < α < 1 / 3` and every `β` with `2 * β < 3 / 2 - 7 * α / 3`, the unrestricted
rank-2 strong divisor conjecture `BoundedRankStrongDivisorConjecture 2 α β` is FALSE. -/
theorem not_boundedRankStrongDivisorConjecture_two_reverseKST
    (α β : ℝ) (hα₀ : 3 / 10 < α) (hα : α < 1 / 3) (hβ : 2 * β < 3 / 2 - 7 * α / 3) :
    ¬ BoundedRankStrongDivisorConjecture 2 α β := by
  intro hconj0
  set β' := max β ((3 / 2 - 7 * α / 3) / 4)
  have hβ' : 2 * β' < 3 / 2 - 7 * α / 3 := by
    dsimp only [β']; simp only [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), max_lt_iff]
    exact ⟨hβ, by linarith⟩
  have hconj : BoundedRankStrongDivisorConjecture 2 α β' :=
    boundedRankStrongDivisorConjecture_mono_beta (le_max_left β _) hconj0
  set γ := (3 / 2 - 7 * α / 3) - 2 * β'
  have hγ_eq : γ = (3 / 2 - 7 * α / 3) - 2 * β' := rfl
  have hγ : 0 < γ := by linarith
  set ε := min ((1 - 3 * α) / 10) (min (γ / 16) (1 / 40))
  have hε₀ : 0 < ε := by
    have : 0 < 1 - 3 * α := by linarith
    positivity
  have hε1 : ε ≤ (1 - 3 * α) / 10 := min_le_left _ _
  have hε2 : ε ≤ γ / 16 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε3 : ε ≤ 1 / 40 := le_trans (min_le_right _ _) (min_le_right _ _)
  set η := min (γ / 16) (1 / 40)
  have hη₀ : 0 < η := by positivity
  have hη1 : η ≤ γ / 16 := min_le_left _ _
  have hη2 : η ≤ 1 / 40 := min_le_right _ _
  set θ₁ := α + ε; set θ₃ := α + 2 * ε; set θ₂ := 1 - 2 * α - 3 * ε
  set X := 2 * β' - 2 * θ₃ / 3 + 2 * η
  have hX_lt_2θ₁ : X < ((1 + 1 : ℕ) : ℝ) * θ₁ := by
    push_cast; dsimp only [X, θ₁, θ₃, γ]; linarith
  have hX_lt_sum : X < θ₁ + θ₂ := by dsimp only [X, θ₁, θ₂, θ₃, γ]; linarith
  set δ := min (γ / 20) (min ((θ₂ - α) / 4) (min (θ₁ / 4) (min (θ₂ / 8) ((θ₁ + θ₂ - X) / 2))))
  have hδ₀ : 0 < δ := by
    have : 0 < θ₂ - α := by dsimp only [θ₂]; linarith
    have : 0 < θ₁ := by dsimp only [θ₁]; linarith
    have : 0 < θ₂ := by dsimp only [θ₂]; linarith
    have : 0 < θ₁ + θ₂ - X := by linarith
    positivity
  have hδ1 : δ ≤ γ / 20 := min_le_left _ _
  have hδ2 : δ ≤ (θ₂ - α) / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ3 : δ ≤ θ₁ / 4 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ4 : δ ≤ θ₂ / 8 := le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hδ5 : δ ≤ (θ₁ + θ₂ - X) / 2 := le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  set s₂ : ℕ := ⌊max X 0 / θ₂⌋₊ + 1
  have hs₂_gt : X < ((s₂ + 1 : ℕ) : ℝ) * θ₂ := by
    have hθ₂p : 0 < θ₂ := by dsimp only [θ₂]; linarith
    have h1 := (div_lt_iff₀ hθ₂p).mp (Nat.lt_floor_add_one (max X 0 / θ₂))
    have h2 : X ≤ max X 0 := le_max_left _ _
    push_cast [s₂]; linarith
  have hθ₂p : 0 < θ₂ := by dsimp only [θ₂]; linarith
  have hev_fin : ∀ᶠ n : ℕ in Filter.atTop,
      1 ≤ n ∧
      (∀ m : ℕ, 0 < m → (m : ℝ) ≤ 2 * (n : ℝ) ^ X →
        ((scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁)).filter fun p ↦ p ∣ m).card ≤ 1) ∧
      (∀ m : ℕ, 0 < m → (m : ℝ) ≤ 2 * (n : ℝ) ^ X →
        ((scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂)).filter fun p ↦ p ∣ m).card ≤ s₂) ∧
      (n : ℝ) ^ θ₂ + 400 * (n : ℝ) ^ X < (n : ℝ) ^ (θ₁ + θ₂ - δ) ∧
      (8 / θ₂) * (n : ℝ) ^ (2 * θ₁ + θ₂ + α) < (n : ℝ) ^ (2 * θ₁ + 2 * θ₂ - 2 * δ) ∧
      2 * Real.sqrt (2 * (s₂ : ℝ)) * (n : ℝ) ^ (2 * θ₁ + 3 * θ₂ / 2) +
        800 * Real.sqrt (2 * (s₂ : ℝ)) * (n : ℝ) ^ (2 * θ₁ + X + θ₂ / 2) <
        (n : ℝ) ^ (2 * θ₁ + 2 * θ₂ - 2 * δ) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ),
      eventually_band_divisors_const_le (θ := θ₁) (by norm_num : (0 : ℝ) < 2) hX_lt_2θ₁,
      eventually_band_divisors_const_le (θ := θ₂) (by norm_num : (0 : ℝ) < 2) hs₂_gt,
      eventually_rpow_lt_const_mul_rpow (γ₁ := θ₂) (γ₂ := θ₁ + θ₂ - δ) (c := 1 / 2)
        (by norm_num) (by linarith),
      eventually_rpow_lt_const_mul_rpow (γ₁ := X) (γ₂ := θ₁ + θ₂ - δ) (c := 1 / 800)
        (by norm_num) (by linarith),
      eventually_rpow_lt_const_mul_rpow (γ₁ := 2 * θ₁ + θ₂ + α) (γ₂ := 2 * θ₁ + 2 * θ₂ - 2 * δ)
        (c := θ₂ / 8) (by positivity) (by linarith),
      eventually_rpow_lt_const_mul_rpow (γ₁ := 2 * θ₁ + 3 * θ₂ / 2) (γ₂ := 2 * θ₁ + 2 * θ₂ - 2 * δ)
        (c := 1 / (4 * Real.sqrt (2 * (s₂ : ℝ)))) (by positivity) (by linarith),
      eventually_rpow_lt_const_mul_rpow (γ₁ := 2 * θ₁ + X + θ₂ / 2) (γ₂ := 2 * θ₁ + 2 * θ₂ - 2 * δ)
        (c := 1 / (1600 * Real.sqrt (2 * (s₂ : ℝ)))) (by positivity)
        (by dsimp only [X, θ₁, θ₂, θ₃, γ]; linarith)] with n hn1 hd1 hd2 h1 h2 h3 h4 h5
    refine ⟨hn1, hd1, hd2, by linarith, ?_, ?_⟩
    · have hm := mul_lt_mul_of_pos_left h3 (show (0 : ℝ) < 8 / θ₂ by positivity)
      rwa [show 8 / θ₂ * (θ₂ / 8 * (n : ℝ) ^ (2 * θ₁ + 2 * θ₂ - 2 * δ)) =
        (n : ℝ) ^ (2 * θ₁ + 2 * θ₂ - 2 * δ) by field_simp] at hm
    · have hs2_pos : (0 : ℝ) < Real.sqrt (2 * (s₂ : ℝ)) := by positivity
      have hs2_ne : Real.sqrt (2 * (s₂ : ℝ)) ≠ 0 := hs2_pos.ne'
      have hm4 := mul_lt_mul_of_pos_left h4
        (show (0 : ℝ) < 2 * Real.sqrt (2 * (s₂ : ℝ)) by positivity)
      have hm5 := mul_lt_mul_of_pos_left h5
        (show (0 : ℝ) < 800 * Real.sqrt (2 * (s₂ : ℝ)) by positivity)
      rw [show 2 * Real.sqrt (2 * (s₂ : ℝ)) *
        (1 / (4 * Real.sqrt (2 * (s₂ : ℝ))) * (n : ℝ) ^ (2 * θ₁ + 2 * θ₂ - 2 * δ)) =
        (1 / 2) * (n : ℝ) ^ (2 * θ₁ + 2 * θ₂ - 2 * δ) by field_simp [hs2_ne]; ring] at hm4
      rw [show 800 * Real.sqrt (2 * (s₂ : ℝ)) *
        (1 / (1600 * Real.sqrt (2 * (s₂ : ℝ))) * (n : ℝ) ^ (2 * θ₁ + 2 * θ₂ - 2 * δ)) =
        (1 / 2) * (n : ℝ) ^ (2 * θ₁ + 2 * θ₂ - 2 * δ) by field_simp [hs2_ne]; ring] at hm5
      linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev_fin
  obtain ⟨n, hnN, P₁, P₂, Dstar, A, B_y, W₁, W₂, _, D₂, a₁, a₂,
    hP₁_sub, hP₂_sub, hP₁_nd, hP₂_nd, hP₁_le, hP₂_le, _, hD₂_le,
    hA1, hB1, hAB_le, hDstar_pos, _, _, _, hW₂_le, hDWW_ge, hDstar_spec, hdeg₁, hdeg₂⟩ :=
    extract_shrunken_box_witness (θ₁ := θ₁) (θ₂ := θ₂) (θ₃ := θ₃) (η := η) (δ := δ)
      (by linarith) hη₀ hδ₀ (by dsimp only [θ₁]; linarith) (by dsimp only [θ₂]; linarith)
      (by dsimp only [θ₃]; linarith) (by dsimp only [θ₁, θ₂, θ₃]; ring)
      (Or.inl ⟨by dsimp only [θ₁, θ₃]; linarith, by dsimp only [θ₂, θ₃]; linarith⟩)
      (by dsimp only [θ₃]; linarith) (by dsimp only [θ₃, γ]; linarith)
      (by dsimp only [θ₃, γ]; linarith)
      (by dsimp only [θ₁, θ₂, θ₃, γ]; linarith) (by dsimp only [θ₁, θ₂, θ₃, γ]; linarith)
      (by dsimp only [θ₁, θ₂]; linarith) (by dsimp only [θ₁, θ₂, γ]; linarith) hconj N
  obtain ⟨hn1, hdiv₁, hdiv₂, hlt1, hlt2, hlt3⟩ := hN n hnN
  exact reverseKST_finite_contradiction hn1 hA1 hB1 hDstar_pos hW₂_le
    hP₁_sub hP₂_sub hP₁_nd hP₂_nd hP₁_le hP₂_le hD₂_le hAB_le hDWW_ge hDstar_spec hdeg₁ hdeg₂
    hdiv₁ hdiv₂ hlt1 hlt2 hlt3

private theorem smallAlpha_finite_contradiction
    {n A B_y W₁ W₂ D₂ : ℕ} {α θ₁ θ₂ X δ : ℝ} {a₁ a₂ : ℤ}
    {P₁ P₂ : Finset ℕ} {Dstar : Finset (ℤ × ℤ)}
    (hn1 : 1 ≤ n) (hA1 : 1 ≤ A) (hB1 : 1 ≤ B_y) (hW₂_le : W₂ ≤ D₂)
    (hP₁_sub : P₁ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁))
    (hP₂_sub : P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂))
    (hP₁_nd : ∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁) (hP₂_nd : ∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁)
    (hP₁_le : (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁) (hP₂_le : (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂)
    (hD₂_le : (D₂ : ℝ) ≤ (2 / θ₂) * (n : ℝ) ^ α)
    (hAB_le : ((A * B_y : ℕ) : ℝ) ≤ (n : ℝ) ^ X)
    (hDWW_ge : (n : ℝ) ^ (θ₁ + θ₂ - δ) ≤ ((Dstar.card * W₁ * W₂ : ℕ) : ℝ))
    (hDstar_spec : ∀ d ∈ Dstar, IsPrimDir d ∧ 1 ≤ d.1 ∧ d.1 ≤ (A : ℤ) ∧
      1 ≤ d.2.natAbs ∧ d.2.natAbs ≤ B_y)
    (hdeg₁ : ∀ d ∈ Dstar, W₁ ≤ (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card)
    (hdeg₂ : ∀ d ∈ Dstar, W₂ ≤ (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card)
    (hdiv₁ : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ 2 * (n : ℝ) ^ X →
      ((scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁)).filter fun p ↦ p ∣ m).card ≤ 2)
    (hlt1 : 2 * (n : ℝ) ^ θ₂ + 800 * (n : ℝ) ^ X < (n : ℝ) ^ (θ₁ + θ₂ - δ))
    (hlt2 : (108 / θ₂) * (n : ℝ) ^ (3 * θ₁ + 2 * θ₂ + α) +
      (17280000 / θ₂) * (n : ℝ) ^ (3 * θ₁ + 2 * X + α) <
      (n : ℝ) ^ (3 * θ₁ + 3 * θ₂ - 3 * δ)) : False := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsum₂ := shrunken_box_sum_deg_le hn1 hA1 hB1 hP₂_sub hP₂_nd hP₂_le hAB_le hDstar_spec hdeg₂
  by_cases hW1_le2 : W₁ ≤ 2
  · have hle : ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) ≤ 2 * ((Dstar.card * W₂ : ℕ) : ℝ) := by
      have hnat : Dstar.card * W₁ * W₂ ≤ 2 * (Dstar.card * W₂) := by
        calc Dstar.card * W₁ * W₂ ≤ Dstar.card * 2 * W₂ :=
              Nat.mul_le_mul_right W₂ (Nat.mul_le_mul_left _ hW1_le2)
          _ = 2 * (Dstar.card * W₂) := by ring
      exact_mod_cast hnat
    linarith
  have hcodeg₁ := shrunken_box_codeg_le (a₂ := a₂) hP₁_sub hP₁_nd hAB_le hDstar_spec hdiv₁
  have hrev := reverse_kst_s2_bound Dstar P₁ (fun d (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2)
    (by omega : 3 ≤ W₁) hdeg₁ hcodeg₁
  have hDW1_cube : ((Dstar.card * W₁ ^ 3 : ℕ) : ℝ) ≤ 27 * (n : ℝ) ^ (3 * θ₁) := by
    have hc : ((Dstar.card * W₁ ^ 3 : ℕ) : ℝ) ≤ 27 * (P₁.card : ℝ) ^ 3 := by exact_mod_cast hrev
    have hp : (P₁.card : ℝ) ^ 3 ≤ (n : ℝ) ^ (3 * θ₁) := by
      calc (P₁.card : ℝ) ^ 3 ≤ ((n : ℝ) ^ θ₁) ^ 3 := pow_le_pow_left₀ (by positivity) hP₁_le 3
        _ = (n : ℝ) ^ (3 * θ₁) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ θ₁), ← Real.rpow_mul hn_pos.le]; congr 1; ring
    linarith
  have hsum₂_sq : ((Dstar.card * W₂ : ℕ) : ℝ) ^ 2 ≤
      2 * (n : ℝ) ^ (2 * θ₂) + 320000 * (n : ℝ) ^ (2 * X) := by
    have h1 := pow_le_pow_left₀ (by positivity) hsum₂ 2
    have h2 : ((n : ℝ) ^ θ₂ + 400 * (n : ℝ) ^ X) ^ 2 ≤
        2 * ((n : ℝ) ^ θ₂) ^ 2 + 2 * (400 * (n : ℝ) ^ X) ^ 2 := by
      have hsq : 0 ≤ ((n : ℝ) ^ θ₂ - 400 * (n : ℝ) ^ X) ^ 2 := sq_nonneg _
      have hid2 : ((n : ℝ) ^ θ₂ + 400 * (n : ℝ) ^ X) ^ 2 +
          ((n : ℝ) ^ θ₂ - 400 * (n : ℝ) ^ X) ^ 2 =
          2 * ((n : ℝ) ^ θ₂) ^ 2 + 2 * (400 * (n : ℝ) ^ X) ^ 2 := by ring
      linarith
    have hp1 : ((n : ℝ) ^ θ₂) ^ 2 = (n : ℝ) ^ (2 * θ₂) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ θ₂), ← Real.rpow_mul hn_pos.le]; congr 1; ring
    have hp2 : ((n : ℝ) ^ X) ^ 2 = (n : ℝ) ^ (2 * X) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ X), ← Real.rpow_mul hn_pos.le]; congr 1; ring
    rw [hp1, mul_pow, hp2] at h2; linarith
  have hW2_real : (W₂ : ℝ) ≤ (2 / θ₂) * (n : ℝ) ^ α := (Nat.cast_le.mpr hW₂_le).trans hD₂_le
  have hcube_lb : (n : ℝ) ^ (3 * θ₁ + 3 * θ₂ - 3 * δ) ≤ ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) ^ 3 := by
    have h1 := pow_le_pow_left₀ (by positivity) hDWW_ge 3
    rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le] at h1
    convert h1 using 2; push_cast; ring
  have hid : ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) ^ 3 =
      ((Dstar.card * W₁ ^ 3 : ℕ) : ℝ) * ((Dstar.card * W₂ : ℕ) : ℝ) ^ 2 * (W₂ : ℝ) := by
    push_cast; ring
  have hprod : ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) ^ 3 ≤
      (108 / θ₂) * (n : ℝ) ^ (3 * θ₁ + 2 * θ₂ + α) +
        (17280000 / θ₂) * (n : ℝ) ^ (3 * θ₁ + 2 * X + α) := by
    rw [hid]
    have hm := mul_le_mul (mul_le_mul hDW1_cube hsum₂_sq (by positivity) (by positivity)) hW2_real
      (by positivity) (by positivity)
    rw [show 27 * (n : ℝ) ^ (3 * θ₁) * (2 * (n : ℝ) ^ (2 * θ₂) + 320000 * (n : ℝ) ^ (2 * X)) *
        ((2 / θ₂) * (n : ℝ) ^ α) =
      (108 / θ₂) * ((n : ℝ) ^ (3 * θ₁) * (n : ℝ) ^ (2 * θ₂) * (n : ℝ) ^ α) +
        (17280000 / θ₂) * ((n : ℝ) ^ (3 * θ₁) * (n : ℝ) ^ (2 * X) * (n : ℝ) ^ α) by ring,
      ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
      ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos] at hm
    exact hm
  linarith

/-- **Headline Theorem 3 (Small-`α` Reverse-KST Upgrade for `0 < α ≤ 3 / 19`):**
For every `0 < α ≤ 3 / 19` and every `β` with `2 * β < 1 - 2 * α / 3`, the unrestricted rank-2
strong divisor conjecture `BoundedRankStrongDivisorConjecture 2 α β` is FALSE. -/
theorem not_boundedRankStrongDivisorConjecture_two_smallAlpha
    (α β : ℝ) (hα₀ : 0 < α) (hα : α ≤ 3 / 19) (hβ : 2 * β < 1 - 2 * α / 3) :
    ¬ BoundedRankStrongDivisorConjecture 2 α β := by
  intro hconj0
  set β' := max β ((1 - 2 * α / 3) / 4)
  have hβ' : 2 * β' < 1 - 2 * α / 3 := by
    dsimp only [β']; simp only [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), max_lt_iff]
    exact ⟨hβ, by linarith⟩
  have hconj : BoundedRankStrongDivisorConjecture 2 α β' :=
    boundedRankStrongDivisorConjecture_mono_beta (le_max_left β _) hconj0
  set γ := (1 - 2 * α / 3) - 2 * β'
  have hγ_eq : γ = (1 - 2 * α / 3) - 2 * β' := rfl
  have hγ : 0 < γ := by linarith
  set ε := min (γ / 12) (min (α / 6) (1 / 40))
  have hε₀ : 0 < ε := by positivity
  have hε1 : ε ≤ γ / 12 := min_le_left _ _
  have hε2 : ε ≤ α / 6 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε3 : ε ≤ 1 / 40 := le_trans (min_le_right _ _) (min_le_right _ _)
  set η := min (γ / 12) (min (α / 2) (1 / 40))
  have hη₀ : 0 < η := by positivity
  have hη1 : η ≤ γ / 12 := min_le_left _ _
  have hη2 : η ≤ α / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hη3 : η ≤ 1 / 40 := le_trans (min_le_right _ _) (min_le_right _ _)
  set θ₃ := α + ε; set θ₁ := 1 / 3 - 4 * α / 9; set θ₂ := 2 / 3 - 5 * α / 9 - ε
  set X := 2 * β' - 2 * θ₃ / 3 + 2 * η
  have hX_lt_3θ₁ : X < ((2 + 1 : ℕ) : ℝ) * θ₁ := by
    push_cast; dsimp only [X, θ₁, θ₃, γ]; linarith
  have hX_lt_sum : X < θ₁ + θ₂ := by dsimp only [X, θ₁, θ₂, θ₃, γ]; linarith
  set δ := min (γ / 20) (min ((θ₂ - α) / 6) (min (θ₁ / 4) ((θ₁ + θ₂ - X) / 2)))
  have hδ₀ : 0 < δ := by
    have : 0 < θ₂ - α := by dsimp only [θ₂]; linarith
    have : 0 < θ₁ := by dsimp only [θ₁]; linarith
    have : 0 < θ₁ + θ₂ - X := by linarith
    positivity
  have hδ1 : δ ≤ γ / 20 := min_le_left _ _
  have hδ2 : δ ≤ (θ₂ - α) / 6 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ3 : δ ≤ θ₁ / 4 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ4 : δ ≤ (θ₁ + θ₂ - X) / 2 := le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (min_le_right _ _))
  have hθ₂p : 0 < θ₂ := by dsimp only [θ₂]; linarith
  have hev_fin : ∀ᶠ n : ℕ in Filter.atTop,
      1 ≤ n ∧
      (∀ m : ℕ, 0 < m → (m : ℝ) ≤ 2 * (n : ℝ) ^ X →
        ((scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁)).filter fun p ↦ p ∣ m).card ≤ 2) ∧
      2 * (n : ℝ) ^ θ₂ + 800 * (n : ℝ) ^ X < (n : ℝ) ^ (θ₁ + θ₂ - δ) ∧
      (108 / θ₂) * (n : ℝ) ^ (3 * θ₁ + 2 * θ₂ + α) +
        (17280000 / θ₂) * (n : ℝ) ^ (3 * θ₁ + 2 * X + α) <
        (n : ℝ) ^ (3 * θ₁ + 3 * θ₂ - 3 * δ) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ),
      eventually_band_divisors_const_le (θ := θ₁) (by norm_num : (0 : ℝ) < 2) hX_lt_3θ₁,
      eventually_rpow_lt_const_mul_rpow (γ₁ := θ₂) (γ₂ := θ₁ + θ₂ - δ) (c := 1 / 4)
        (by norm_num) (by linarith),
      eventually_rpow_lt_const_mul_rpow (γ₁ := X) (γ₂ := θ₁ + θ₂ - δ) (c := 1 / 1600)
        (by norm_num) (by linarith),
      eventually_rpow_lt_const_mul_rpow (γ₁ := 3 * θ₁ + 2 * θ₂ + α)
        (γ₂ := 3 * θ₁ + 3 * θ₂ - 3 * δ) (c := θ₂ / 216) (by positivity) (by linarith),
      eventually_rpow_lt_const_mul_rpow (γ₁ := 3 * θ₁ + 2 * X + α)
        (γ₂ := 3 * θ₁ + 3 * θ₂ - 3 * δ) (c := θ₂ / 34560000) (by positivity)
        (by dsimp only [X, θ₁, θ₂, θ₃, γ]; linarith)] with n hn1 hd1 h1 h2 h3 h4
    refine ⟨hn1, hd1, by linarith, ?_⟩
    have hm3 := mul_lt_mul_of_pos_left h3 (show (0 : ℝ) < 108 / θ₂ by positivity)
    have hm4 := mul_lt_mul_of_pos_left h4 (show (0 : ℝ) < 17280000 / θ₂ by positivity)
    rw [show 108 / θ₂ * (θ₂ / 216 * (n : ℝ) ^ (3 * θ₁ + 3 * θ₂ - 3 * δ)) =
      (1 / 2) * (n : ℝ) ^ (3 * θ₁ + 3 * θ₂ - 3 * δ) by field_simp; ring] at hm3
    rw [show 17280000 / θ₂ * (θ₂ / 34560000 * (n : ℝ) ^ (3 * θ₁ + 3 * θ₂ - 3 * δ)) =
      (1 / 2) * (n : ℝ) ^ (3 * θ₁ + 3 * θ₂ - 3 * δ) by field_simp; ring] at hm4
    linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev_fin
  obtain ⟨n, hnN, P₁, P₂, Dstar, A, B_y, W₁, W₂, _, D₂, a₁, a₂,
    hP₁_sub, hP₂_sub, hP₁_nd, hP₂_nd, hP₁_le, hP₂_le, _, hD₂_le,
    hA1, hB1, hAB_le, _, _, _, _, hW₂_le, hDWW_ge, hDstar_spec, hdeg₁, hdeg₂⟩ :=
    extract_shrunken_box_witness (θ₁ := θ₁) (θ₂ := θ₂) (θ₃ := θ₃) (η := η) (δ := δ)
      hα₀ hη₀ hδ₀ (by dsimp only [θ₁]; linarith) (by dsimp only [θ₂]; linarith)
      (by dsimp only [θ₃]; linarith) (by dsimp only [θ₁, θ₂, θ₃]; ring)
      (Or.inr ⟨by dsimp only [θ₁, θ₃]; linarith, by dsimp only [θ₁, θ₂]; linarith⟩)
      (by dsimp only [θ₃]; linarith) (by dsimp only [θ₃, γ]; linarith)
      (by dsimp only [θ₃, γ]; linarith)
      (by dsimp only [θ₁, θ₂, θ₃, γ]; linarith) (by dsimp only [θ₁, θ₂, θ₃, γ]; linarith)
      (by dsimp only [θ₁, θ₂]; linarith) (by dsimp only [θ₁, θ₂, γ]; linarith) hconj N
  obtain ⟨hn1, hdiv₁, hlt1, hlt2⟩ := hN n hnN
  exact smallAlpha_finite_contradiction hn1 hA1 hB1 hW₂_le
    hP₁_sub hP₂_sub hP₁_nd hP₂_nd hP₁_le hP₂_le hD₂_le hAB_le hDWW_ge hDstar_spec hdeg₁ hdeg₂
    hdiv₁ hlt1 hlt2

/-! ### Immediate Subcritical Corollaries -/

/-- Unconditional refutation of unrestricted rank-2 Umans-Wang at `β = 13 / 36` across all
`0 < α < 1 / 3` (since `2 * (13 / 36) = 13 / 18 < 1 - 5 * α / 6` for every `α < 1 / 3`). -/
theorem not_boundedRankStrongDivisorConjecture_two_thirteen_thirty_six
    (α : ℝ) (hα₀ : 0 < α) (hα : α < 1 / 3) :
    ¬ BoundedRankStrongDivisorConjecture 2 α (13 / 36) :=
  not_boundedRankStrongDivisorConjecture_two_superChebyshev α (13 / 36) hα₀ hα (by linarith)

/-- Unconditional refutation of unrestricted rank-2 Umans-Wang at `β = 1 / 3` across all
`0 < α < 1 / 3`. -/
theorem not_boundedRankStrongDivisorConjecture_two_one_third_subcritical
    (α : ℝ) (hα₀ : 0 < α) (hα : α < 1 / 3) :
    ¬ BoundedRankStrongDivisorConjecture 2 α (1 / 3) :=
  not_boundedRankStrongDivisorConjecture_two_superChebyshev α (1 / 3) hα₀ hα (by linarith)

end Papers.rank2_umans_wang_refutation

end
