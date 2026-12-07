module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import PaperLib.Combinatorics.Additive.GeneralizedArithmeticProgression
public import Papers.rank2_umans_wang_refutation.Rank2UmansWangRefutation
public import Papers.rank2_umans_wang_refutation.UnboundedRankSlicedPotential

import Papers.rank2_umans_wang_refutation.PrimeBandRosser
import Papers.rank2_umans_wang_refutation.Rank2LatticeGeometry
import Papers.rank2_umans_wang_refutation.SuperChebyshevRank2Classification
import Papers.rank2_umans_wang_refutation.TriplePrimeRank2Potential
import Papers.rank2_umans_wang_refutation.UnboundedRankSlicedExtraction
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Unbounded-Rank Super-Chebyshev Refutations of Umans-Wang (`Theorems S1, S2, S3`)

This module proves the first unconditional super-Chebyshev refutations of Umans and Wang's
Strong Divisor Conjecture for **arbitrary (unbounded) GAP rank**, allowing two arbitrarily long
axes of length up to `n ^ β` each plus arbitrary additional components of combined rank-2 fiber
count `gapRank2FiberCount S T ≤ n ^ τ`.

## Main results

* `Papers.rank2_umans_wang_refutation.Rank2FiberStrongDivisorConjecture`: asymptotic conjecture
  predicate for arbitrary-rank strong divisor pairs `(S, T)` with `gapRank2FiberCount S T ≤ n ^ τ`.
* `Papers.rank2_umans_wang_refutation.unboundedRank_superChebyshev_forwardKST` (**Theorem S1**):
  refutes `Rank2FiberStrongDivisorConjecture τ α β` for all `0 < α < 1 / 3`,
  `0 ≤ τ < min (α / 9) ((1 - 3 * α) / 2)`, and `2 * β < 1 - 5 * α / 6 - 3 * τ / 2`.
* `Papers.rank2_umans_wang_refutation.unboundedRank_superChebyshev_smallAlpha` (**Theorem S2**):
  refutes `Rank2FiberStrongDivisorConjecture τ α β` for all `0 < α ≤ 3 / 19`, `0 ≤ τ < α / 3`,
  and `2 * β < 1 - 2 * α / 3 - τ`.
* `Papers.rank2_umans_wang_refutation.unboundedRank_superChebyshev_largeAlpha` (**Theorem S3**):
  refutes `Rank2FiberStrongDivisorConjecture τ α β` for all `3 / 10 < α < 1 / 3`,
  `0 ≤ τ < min (1 / 5 - 8 * α / 15) ((1 - 3 * α) / 2)`, and `2 * β < 3 / 2 - 7 * α / 3 - 5 * τ / 2`.
* `unboundedRank_forwardKST_subsumes_rank2`, `unboundedRank_smallAlpha_subsumes_rank2`,
  `unboundedRank_largeAlpha_subsumes_rank2`: one-line `τ = 0` corollaries strictly subsuming all
  three unrestricted rank-2 super-Chebyshev refutation bounds.
-/

public section

namespace Papers.rank2_umans_wang_refutation

open PaperLib.Nat
open scoped BigOperators

/-! ### 1. Unbounded-Rank Fiber Conjecture and Rank-2 Embedding -/

/-- Arbitrary-rank specialization of Umans and Wang's `StrongDivisorConjecture` where `S` and `T`
have completely arbitrary (unbounded) GAP rank and their rank-2 fiber count satisfies
`gapRank2FiberCount S T ≤ n ^ τ`. At `τ = 0`, this includes every rank-2 strong divisor pair. -/
@[expose] def Rank2FiberStrongDivisorConjecture (τ α β : ℝ) : Prop :=
  ∃ o : ℕ → ℝ, (∀ n, 0 ≤ o n) ∧ Filter.Tendsto o Filter.atTop (nhds 0) ∧
    ∀ N : ℕ, ∃ n ≥ N, ∃ S T : GeneralizedAP,
      (gapRank2FiberCount S T : ℝ) ≤ (n : ℝ) ^ τ ∧
      IsStrongDivisorPair n α β (o n) S T

/-- Every unrestricted rank-2 strong divisor conjecture witness is a `τ = 0` (and hence arbitrary
`0 ≤ τ`) witness of `Rank2FiberStrongDivisorConjecture`. -/
theorem rank2FiberStrongDivisorConjecture_of_boundedRank_two {τ α β : ℝ} (hτ : 0 ≤ τ)
    (h : BoundedRankStrongDivisorConjecture 2 α β) :
    Rank2FiberStrongDivisorConjecture τ α β := by
  rcases h with ⟨o, ho0, hotend, hconj⟩
  refine ⟨o, ho0, hotend, fun N ↦ ?_⟩
  obtain ⟨n, hn, S, T, hrank, hpair⟩ := hconj (max N 1)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right N 1) hn
  have hfib : gapRank2FiberCount S T = 1 :=
    gapRank2FiberCount_eq_one_of_rank2 hpair.1 hpair.2.1 hrank
  exact ⟨n, le_trans (le_max_left N 1) hn, S, T,
    by rw [hfib, Nat.cast_one]; exact Real.one_le_rpow hn1 hτ, hpair⟩

private theorem rank2FiberStrongDivisorConjecture_mono_beta {τ α β β' : ℝ}
    (hβ : β ≤ β') (h : Rank2FiberStrongDivisorConjecture τ α β) :
    Rank2FiberStrongDivisorConjecture τ α β' := by
  rcases h with ⟨o, ho0, hotend, hconj⟩
  refine ⟨o, ho0, hotend, fun N ↦ ?_⟩
  obtain ⟨n, hn, S, T, hfib, h1, h2, h3, h4, h5, h6, h7, h8, hpS, hpT, hdiv⟩ := hconj (max N 1)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right N 1) hn
  have hpow : (n : ℝ) ^ β ≤ (n : ℝ) ^ β' := Real.rpow_le_rpow_of_exponent_le hn1 hβ
  exact ⟨n, le_trans (le_max_left N 1) hn, S, T, hfib, h1, h2, h3, h4, h5, h6, h7, h8,
    hpS.trans hpow, hpT.trans hpow, hdiv⟩

/-! ### 2. Master Unbounded-Rank Reduction to a Dense Shrunken Primitive-Direction Box -/

private theorem sliced_line_cap_real_bound
    {n L_a L_b D₁ D₂ p₂_min r₁ : ℕ} {P₁ P₂ : Finset ℕ} {α β θ₁ θ₂ C_log : ℝ}
    (hn : 4 ≤ n) (hlog1 : 1 ≤ Real.log (n : ℝ)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hP₁_le : (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁) (hP₂_le : (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂)
    (hD₁_le : (D₁ : ℝ) ≤ (2 / θ₁) * (n : ℝ) ^ α) (hD₂_le : (D₂ : ℝ) ≤ (2 / θ₂) * (n : ℝ) ^ α)
    (hmaxL : ((max L_a L_b : ℕ) : ℝ) ≤ (n : ℝ) ^ β)
    (hp₂_gt : (1 / 2 : ℝ) * (n : ℝ) ^ θ₂ < (p₂_min : ℝ))
    (hl1 : ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ)) :
    let γ_cap := max (max (2 * α) (max (α + θ₂) (θ₁ + α))) (max (θ₁ / 2 + θ₂) (θ₁ / 2 + β))
    let C_cap := (2 / θ₁) * (2 / θ₂) + (2 / θ₁) + (2 / θ₂) +
      C_log * (4 * (2 / θ₂) + 6 * Real.sqrt (2 * (r₁ : ℝ)))
    (D₁ : ℝ) * (D₂ : ℝ) + (D₁ : ℝ) * (P₂.card : ℝ) + (P₁.card : ℝ) * (D₂ : ℝ) +
      ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) *
        (4 * (P₁.card : ℝ) * (D₂ : ℝ) +
          2 * Real.sqrt (2 * (r₁ : ℝ) * (P₁.card : ℝ)) *
            ((P₂.card : ℝ) * (1 + ((max L_a L_b : ℕ) : ℝ) / (p₂_min : ℝ)))) ≤
      C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap := by
  dsimp only
  set γ_cap := max (max (2 * α) (max (α + θ₂) (θ₁ + α))) (max (θ₁ / 2 + θ₂) (θ₁ / 2 + β))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hClog_nn : 0 ≤ C_log :=
    nonneg_of_mul_nonneg_left (le_trans (Nat.cast_nonneg _) hl1) (by linarith)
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
    exact h1.trans_eq (by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((n : ℝ) ^ θ₁),
        ← Real.rpow_mul hn_pos.le, show θ₁ * (1 / 2) = θ₁ / 2 by ring])
  have hP2_div : (P₂.card : ℝ) * (1 + ((max L_a L_b : ℕ) : ℝ) / (p₂_min : ℝ)) ≤
      (n : ℝ) ^ θ₂ + 2 * (n : ℝ) ^ β := by
    have hp2_pos : (0 : ℝ) < (p₂_min : ℝ) := lt_trans (by positivity) hp₂_gt
    have hq : (P₂.card : ℝ) / (p₂_min : ℝ) ≤ 2 := (div_le_iff₀ hp2_pos).mpr (by linarith)
    have hdiv2 : (P₂.card : ℝ) * (((max L_a L_b : ℕ) : ℝ) / (p₂_min : ℝ)) ≤ 2 * (n : ℝ) ^ β := by
      rw [show (P₂.card : ℝ) * (((max L_a L_b : ℕ) : ℝ) / (p₂_min : ℝ)) =
        ((P₂.card : ℝ) / (p₂_min : ℝ)) * ((max L_a L_b : ℕ) : ℝ) by ring]
      exact mul_le_mul hq hmaxL (by positivity) (by norm_num)
    linarith [show (P₂.card : ℝ) * (1 + ((max L_a L_b : ℕ) : ℝ) / (p₂_min : ℝ)) =
      (P₂.card : ℝ) + (P₂.card : ℝ) * (((max L_a L_b : ℕ) : ℝ) / (p₂_min : ℝ)) by ring]
  have ht4 : 2 * Real.sqrt (2 * (r₁ : ℝ) * (P₁.card : ℝ)) *
      ((P₂.card : ℝ) * (1 + ((max L_a L_b : ℕ) : ℝ) / (p₂_min : ℝ))) ≤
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
          ((P₂.card : ℝ) * (1 + ((max L_a L_b : ℕ) : ℝ) / (p₂_min : ℝ)))) ≤
      C_log * (4 * (2 / θ₂) + 6 * Real.sqrt (2 * (r₁ : ℝ))) *
        Real.log (n : ℝ) * (n : ℝ) ^ γ_cap := by
    have hm := mul_le_mul hl1 (show 4 * (P₁.card : ℝ) * (D₂ : ℝ) +
        2 * Real.sqrt (2 * (r₁ : ℝ) * (P₁.card : ℝ)) *
          ((P₂.card : ℝ) * (1 + ((max L_a L_b : ℕ) : ℝ) / (p₂_min : ℝ))) ≤
        (4 * (2 / θ₂) + 6 * Real.sqrt (2 * (r₁ : ℝ))) * (n : ℝ) ^ γ_cap by linarith)
      (by positivity) (by positivity)
    linarith
  have hmul_log : ((2 / θ₁) * (2 / θ₂) + (2 / θ₁) + (2 / θ₂)) * (n : ℝ) ^ γ_cap ≤
      ((2 / θ₁) * (2 / θ₂) + (2 / θ₁) + (2 / θ₂)) * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap := by
    nlinarith [show (0 : ℝ) ≤ ((2 / θ₁) * (2 / θ₂) + (2 / θ₁) + (2 / θ₂)) * (n : ℝ) ^ γ_cap by
      positivity]
  linarith

private theorem eventually_sliced_err_polylog_bounds
    {α β τ θ₁ θ₂ θ₃ η δ C_log : ℝ} {T_max : ℕ}
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hClog : 0 < C_log)
    (hθ₁α : α < θ₁) (hθ₂α : α < θ₂) (hδ₀ : 0 < δ)
    (hM1b1 : 2 * β < 2 * θ₁ + θ₂ + 2 * θ₃ / 3 - α - τ - 2 * η)
    (hM1b2 : 2 * β < θ₁ + 2 * θ₂ + 2 * θ₃ / 3 - α - τ - 2 * η)
    (hAx : 2 * α < θ₁ + θ₂) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((2 + 8 * (n : ℝ) ^ (2 * β + τ - 2 * θ₃ / 3 + 2 * η - 2 * θ₁)) *
          ((n : ℝ) ^ θ₁ * ((2 / θ₂) * (n : ℝ) ^ α)) +
        (2 + 8 * (n : ℝ) ^ (2 * β + τ - 2 * θ₃ / 3 + 2 * η - 2 * θ₂)) *
          (((2 / θ₁) * (n : ℝ) ^ α) * (n : ℝ) ^ θ₂) +
        2 * (((2 / θ₁) * (n : ℝ) ^ α) * ((2 / θ₂) * (n : ℝ) ^ α))) *
        (8 * (C_log * Real.log (n : ℝ)) ^ (T_max + 1)) <
        ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
          ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)) ∧
      (n : ℝ) ^ (θ₁ + θ₂ - δ) * (32 * (C_log * Real.log (n : ℝ)) ^ (T_max + 3)) <
        ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
          ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)) := by
  set γ_err := max (max (θ₁ + α) (2 * β + τ - 2 * θ₃ / 3 + 2 * η - θ₁ + α))
    (max (max (θ₂ + α) (2 * β + τ - 2 * θ₃ / 3 + 2 * η - θ₂ + α)) (2 * α))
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
      (2 + 8 * (n : ℝ) ^ (2 * β + τ - 2 * θ₃ / 3 + 2 * η - 2 * θ₁)) *
          ((n : ℝ) ^ θ₁ * ((2 / θ₂) * (n : ℝ) ^ α)) +
        (2 + 8 * (n : ℝ) ^ (2 * β + τ - 2 * θ₃ / 3 + 2 * η - 2 * θ₂)) *
          (((2 / θ₁) * (n : ℝ) ^ α) * (n : ℝ) ^ θ₂) +
        2 * (((2 / θ₁) * (n : ℝ) ^ α) * ((2 / θ₂) * (n : ℝ) ^ α)) ≤
      C_err * (n : ℝ) ^ γ_err := by
    have ha : (n : ℝ) ^ (θ₁ + α) ≤ (n : ℝ) ^ γ_err :=
      Real.rpow_le_rpow_of_exponent_le h1n (le_trans (le_max_left _ _) (le_max_left _ _))
    have hb : (n : ℝ) ^ (2 * β + τ - 2 * θ₃ / 3 + 2 * η - θ₁ + α) ≤ (n : ℝ) ^ γ_err :=
      Real.rpow_le_rpow_of_exponent_le h1n (le_trans (le_max_right _ _) (le_max_left _ _))
    have hc : (n : ℝ) ^ (θ₂ + α) ≤ (n : ℝ) ^ γ_err :=
      Real.rpow_le_rpow_of_exponent_le h1n
        (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
    have hd : (n : ℝ) ^ (2 * β + τ - 2 * θ₃ / 3 + 2 * η - θ₂ + α) ≤ (n : ℝ) ^ γ_err :=
      Real.rpow_le_rpow_of_exponent_le h1n
        (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
    have he : (n : ℝ) ^ (2 * α) ≤ (n : ℝ) ^ γ_err :=
      Real.rpow_le_rpow_of_exponent_le h1n (le_trans (le_max_right _ _) (le_max_right _ _))
    have hr1 : (n : ℝ) ^ (2 * β + τ - 2 * θ₃ / 3 + 2 * η - 2 * θ₁) * (n : ℝ) ^ θ₁ * (n : ℝ) ^ α =
        (n : ℝ) ^ (2 * β + τ - 2 * θ₃ / 3 + 2 * η - θ₁ + α) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
    have hr2 : (n : ℝ) ^ (2 * β + τ - 2 * θ₃ / 3 + 2 * η - 2 * θ₂) * (n : ℝ) ^ α * (n : ℝ) ^ θ₂ =
        (n : ℝ) ^ (2 * β + τ - 2 * θ₃ / 3 + 2 * η - θ₂ + α) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
    have hr3 : (n : ℝ) ^ θ₁ * (n : ℝ) ^ α = (n : ℝ) ^ (θ₁ + α) := (Real.rpow_add hn_pos _ _).symm
    have hr4 : (n : ℝ) ^ α * (n : ℝ) ^ θ₂ = (n : ℝ) ^ (θ₂ + α) := by
      rw [← Real.rpow_add hn_pos, add_comm]
    have hr5 : (n : ℝ) ^ α * (n : ℝ) ^ α = (n : ℝ) ^ (2 * α) := by
      rw [← Real.rpow_add hn_pos, two_mul]
    have h4a : (0 : ℝ) < 2 / θ₂ := by positivity
    have h4b : (0 : ℝ) < 2 / θ₁ := by positivity
    have hstep1 : (2 + 8 * (n : ℝ) ^ (2 * β + τ - 2 * θ₃ / 3 + 2 * η - 2 * θ₁)) *
        ((n : ℝ) ^ θ₁ * ((2 / θ₂) * (n : ℝ) ^ α)) ≤ 20 * (2 / θ₂) * (n : ℝ) ^ γ_err := by
      have hrew : (2 + 8 * (n : ℝ) ^ (2 * β + τ - 2 * θ₃ / 3 + 2 * η - 2 * θ₁)) *
          ((n : ℝ) ^ θ₁ * ((2 / θ₂) * (n : ℝ) ^ α)) =
          (2 / θ₂) * (2 * ((n : ℝ) ^ θ₁ * (n : ℝ) ^ α) +
            8 * ((n : ℝ) ^ (2 * β + τ - 2 * θ₃ / 3 + 2 * η - 2 * θ₁) *
              (n : ℝ) ^ θ₁ * (n : ℝ) ^ α)) := by ring
      rw [hrew, hr3, hr1]; nlinarith
    have hstep2 : (2 + 8 * (n : ℝ) ^ (2 * β + τ - 2 * θ₃ / 3 + 2 * η - 2 * θ₂)) *
        (((2 / θ₁) * (n : ℝ) ^ α) * (n : ℝ) ^ θ₂) ≤ 20 * (2 / θ₁) * (n : ℝ) ^ γ_err := by
      have hrew : (2 + 8 * (n : ℝ) ^ (2 * β + τ - 2 * θ₃ / 3 + 2 * η - 2 * θ₂)) *
          (((2 / θ₁) * (n : ℝ) ^ α) * (n : ℝ) ^ θ₂) =
          (2 / θ₁) * (2 * ((n : ℝ) ^ α * (n : ℝ) ^ θ₂) +
            8 * ((n : ℝ) ^ (2 * β + τ - 2 * θ₃ / 3 + 2 * η - 2 * θ₂) *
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

private theorem eventually_sliced_surv_and_V_bounds
    {τ θ₁ θ₂ θ₃ η C_cap γ_cap C_log : ℝ} {T_max s₃ : ℕ}
    (hη₀ : 0 < η) (hCcap : 0 < C_cap) (hClog : 0 < C_log)
    (hγ_nn : 0 ≤ γ_cap) (hγ_lt : τ + γ_cap < θ₁ + θ₂) :
    let η₀ := η / 2
    ∀ᶠ n : ℕ in Filter.atTop,
      2 * ((n : ℝ) ^ τ * (C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap + 1)) * (T_max : ℝ) *
          (C_log * Real.log (n : ℝ)) ^ T_max <
        ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
          ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)) ∧
      (3 * (n : ℝ) ^ (θ₃ / 3 - η)) *
          (8 * ((s₃ : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (2 * θ₃ / 3 + η₀)) *
            (C_log * Real.log (n : ℝ)) ^ (T_max + 1)) <
        (1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ) := by
  dsimp only
  set η₀ := η / 2
  have hve_lt : (θ₃ / 3 - η) + (2 * θ₃ / 3 + η₀) < θ₃ := by dsimp only [η₀]; linarith
  have hlog1 := tendsto_natCast_atTop_atTop.eventually
    (Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ))
  have hs1 := eventually_polylog_rpow_lt (T_max + 3)
    (c := 1 / (64 * (2 * (C_cap + 1) * ((T_max : ℝ) + 1) * C_log ^ T_max))) (by positivity) hγ_lt
  have hs2 := eventually_polylog_rpow_lt (T_max + 2)
    (c := 1 / (8 * (24 * ((s₃ : ℝ) ^ ((1 : ℝ) / 3) + 1) * C_log ^ (T_max + 1))))
    (by positivity) hve_lt
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hlog1, hs1, hs2] with n hn hlog_ge1 h1 h2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  constructor
  · have hn_γ : (1 : ℝ) ≤ (n : ℝ) ^ γ_cap := Real.one_le_rpow h1n hγ_nn
    have ha : (n : ℝ) ^ τ * (C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap + 1) ≤
        (C_cap + 1) * Real.log (n : ℝ) * (n : ℝ) ^ (τ + γ_cap) := by
      have ha0 : C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap + 1 ≤
          (C_cap + 1) * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap := by nlinarith
      have hm := mul_le_mul_of_nonneg_left ha0 (Real.rpow_nonneg hn_pos.le τ)
      rw [Real.rpow_add hn_pos]; linarith
    have hLHS : 2 * ((n : ℝ) ^ τ * (C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap + 1)) *
          (T_max : ℝ) * (C_log * Real.log (n : ℝ)) ^ T_max * (Real.log (n : ℝ)) ^ 2 ≤
        (2 * (C_cap + 1) * ((T_max : ℝ) + 1) * C_log ^ T_max) *
          ((Real.log (n : ℝ)) ^ (T_max + 3) * (n : ℝ) ^ (τ + γ_cap)) := by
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
  · have hLHS : (3 * (n : ℝ) ^ (θ₃ / 3 - η)) *
          (8 * ((s₃ : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (2 * θ₃ / 3 + η₀)) *
            (C_log * Real.log (n : ℝ)) ^ (T_max + 1)) * Real.log (n : ℝ) ≤
        (24 * ((s₃ : ℝ) ^ ((1 : ℝ) / 3) + 1) * C_log ^ (T_max + 1)) *
          ((Real.log (n : ℝ)) ^ (T_max + 2) *
            (n : ℝ) ^ ((θ₃ / 3 - η) + (2 * θ₃ / 3 + η₀))) := by
      have hrp : (n : ℝ) ^ ((θ₃ / 3 - η) + (2 * θ₃ / 3 + η₀)) =
          (n : ℝ) ^ (θ₃ / 3 - η) * (n : ℝ) ^ (2 * θ₃ / 3 + η₀) := Real.rpow_add hn_pos _ _
      rw [mul_pow, hrp,
        show (Real.log (n : ℝ)) ^ (T_max + 2) = (Real.log (n : ℝ)) ^ (T_max + 1) * Real.log (n : ℝ)
          by ring]
      have hmul := mul_le_mul_of_nonneg_left
        (show (s₃ : ℝ) ^ ((1 : ℝ) / 3) ≤ (s₃ : ℝ) ^ ((1 : ℝ) / 3) + 1 by linarith)
        (by positivity : (0 : ℝ) ≤ 24 * (n : ℝ) ^ (θ₃ / 3 - η) * (n : ℝ) ^ (2 * θ₃ / 3 + η₀) *
          (C_log ^ (T_max + 1) * ((Real.log (n : ℝ)) ^ (T_max + 1) * Real.log (n : ℝ))))
      linarith
    have hRHS_lt := mul_lt_mul_of_pos_left h2
      (show (0 : ℝ) < 24 * ((s₃ : ℝ) ^ ((1 : ℝ) / 3) + 1) * C_log ^ (T_max + 1) by positivity)
    rw [show 24 * ((s₃ : ℝ) ^ ((1 : ℝ) / 3) + 1) * C_log ^ (T_max + 1) *
        (1 / (8 * (24 * ((s₃ : ℝ) ^ ((1 : ℝ) / 3) + 1) * C_log ^ (T_max + 1))) * (n : ℝ) ^ θ₃) =
        (1 / 8) * (n : ℝ) ^ θ₃ by field_simp] at hRHS_lt
    exact (lt_div_iff₀ hlog_pos).mpr (hLHS.trans_lt hRHS_lt)

private theorem extract_sliced_shrunken_box_witness
    {α β τ θ₁ θ₂ θ₃ η δ : ℝ}
    (hα₀ : 0 < α) (hτ₀ : 0 ≤ τ) (hη₀ : 0 < η) (hδ₀ : 0 < δ)
    (hθ₁ : α < θ₁) (hθ₂ : α < θ₂) (hθ₃ : α < θ₃)
    (hsum : θ₁ + θ₂ + θ₃ = 1) (h12 : θ₁ < θ₂)
    (hτ_V : τ ≤ θ₃ / 3 - η)
    (_hSurv1 : τ + 2 * α < θ₁ + θ₂)
    (hSurv2 : τ + α < θ₁)
    (_hSurv3 : τ + α < θ₂)
    (hSurv4 : τ < θ₁ / 2)
    (hSurv5 : τ + θ₁ / 2 + β < θ₁ + θ₂)
    (hM2 : 2 * β < 1 - 2 * θ₃ / 3 - η)
    (hM1d : 2 * β < 1 - α + θ₃ / 3 - τ - η)
    (_hM1b0 : β < 1 - 2 * θ₃ / 3 - τ - η)
    (hM1b1 : 2 * β < 2 * θ₁ + θ₂ + 2 * θ₃ / 3 - α - τ - 2 * η)
    (hM1b2 : 2 * β < θ₁ + 2 * θ₂ + 2 * θ₃ / 3 - α - τ - 2 * η)
    (hconj : Rank2FiberStrongDivisorConjecture τ α β) (N : ℕ) :
    ∃ n ≥ N, ∃ (P₁ P₂ : Finset ℕ) (Dstar : Finset (ℤ × ℤ)) (A B_y W₁ W₂ D₁ D₂ : ℕ) (a₁ a₂ : ℤ),
      P₁ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁) ∧
      P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂) ∧
      (∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁) ∧ (∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁) ∧
      (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁ ∧ (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂ ∧
      (D₁ : ℝ) ≤ (2 / θ₁) * (n : ℝ) ^ α ∧ (D₂ : ℝ) ≤ (2 / θ₂) * (n : ℝ) ^ α ∧
      1 ≤ A ∧ 1 ≤ B_y ∧ ((A * B_y : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β + τ - 2 * θ₃ / 3 + 2 * η) ∧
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
  have hγ_cap_lt : τ + γ_cap < θ₁ + θ₂ := by
    have hle : γ_cap < θ₁ + θ₂ - τ := by
      simp only [γ_cap, max_lt_iff]
      exact ⟨⟨by linarith, ⟨by linarith, by linarith⟩⟩, ⟨by linarith, by linarith⟩⟩
    linarith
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
  have hK123 : ∀ᶠ n : ℕ in Filter.atTop,
      25 * (n : ℝ) ^ (2 * β) < (1 / 4) * (n : ℝ) ^ (1 - 2 * θ₃ / 3 - η) ∧
      4 * (n : ℝ) ^ (2 * β + τ + α) < (1 / 4) * (n : ℝ) ^ (1 + θ₃ / 3 - η) ∧
      (n : ℝ) ^ (β + τ) < (1 / 4) * (n : ℝ) ^ (1 - 2 * θ₃ / 3 - η) := by
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ),
      eventually_rpow_lt_const_mul_rpow (c := 1 / 100) (by norm_num) hM2,
      eventually_rpow_lt_const_mul_rpow (γ₁ := 2 * β + τ + α) (γ₂ := 1 + θ₃ / 3 - η)
        (c := 1 / 16) (by norm_num) (by linarith),
      eventually_rpow_lt_const_mul_rpow (γ₁ := β + τ) (γ₂ := 1 - 2 * θ₃ / 3 - η)
        (c := 1 / 4) (by norm_num) (by linarith)] with n hn h1 h2 h3
    exact ⟨by linarith, by linarith, h3⟩
  have hev := (Filter.eventually_ge_atTop (4 : ℕ)).and <|
    (tendsto_natCast_atTop_atTop.eventually
      (Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ))).and <|
    (eventually_filtered_band_card_bounds hα₀ hθ₁ (by linarith)).and <|
    (eventually_filtered_band_card_bounds hα₀ hθ₂ (by linarith)).and <|
    (eventually_filtered_band_card_bounds hα₀ hθ₃ (by linarith)).and <|
    (eventually_bands_disjoint h12).and <|
    (eventually_band_divisors_const_le (θ := θ₃) (by norm_num : (0 : ℝ) < 2) hs₃_gt).and <|
    (eventually_band_divisors_const_le (θ := θ₁) (by norm_num : (0 : ℝ) < 1) hr₁_gt).and <|
    (tendsto_natCast_atTop_atTop.eventually
      (eventually_card_scaledPrimeBand_ge (lam := 1 / 2) (c := 1 / 4) (by norm_num) (by norm_num)
        (by norm_num))).and <|
    (eventually_card_scaledPrimeBand_divisors_le (lam := 1 / 2) (θ := 1) (α := α) (C := 2)
      (by norm_num) (by norm_num) (by norm_num)).and <|
    (eventually_log_divisor_cap_le hα_lt1 hθ₁_pos).and <|
    (eventually_log_divisor_cap_le hα_lt1 hθ₂_pos).and <|
    (eventually_log_divisor_cap_le hα_lt1 hθ₃_pos).and <|
    hhalt_ev.and <|
    (eventually_sliced_surv_and_V_bounds (θ₃ := θ₃) (C_cap := C_cap) hη₀ (by positivity) hClog_pos
      hγ_cap_nn hγ_cap_lt (T_max := T_max) (s₃ := s₃)).and <|
    hK123.and <|
    (eventually_sliced_err_polylog_bounds hθ₁_pos hθ₂_pos hClog_pos hθ₁ hθ₂ hδ₀ hM1b1 hM1b2
      (by linarith : 2 * α < θ₁ + θ₂) (T_max := T_max))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  rcases hconj with ⟨_, _, _, hconj⟩
  obtain ⟨n, hn, S, T, hfib, hpair⟩ := hconj (max N N₀)
  have hnN : N ≤ n := le_trans (le_max_left N N₀) hn
  obtain ⟨hn4, hlog_ge1, ⟨hd1, hb1⟩, ⟨hd2, hb2⟩, ⟨hd3, hb3⟩, hdj12, hs3_b, hr1_b, hfb, hfd,
    hl1, hl2, hl3, hht, ⟨hsv, hve⟩, ⟨hkl1, hkl2, hkl3⟩, ⟨hkl4, hkl5⟩⟩ :=
    hN₀ n (le_trans (le_max_right N N₀) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set H : ℕ := ⌊Real.exp ((n : ℝ) ^ α)⌋₊
  have hH_S : ∀ s ∈ S.toFinset, s ≤ H := fun s hs ↦
    Nat.le_floor (hpair.2.2.2.2.2.2.1 s hs).2
  have hH_stepS : ∀ p ∈ S.components, p.step ≤ H := fun p hp ↦
    Nat.le_floor (hpair.2.2.2.2.1 p hp).2.2
  have hH_stepT : ∀ p ∈ T.components, p.step ≤ H := fun p hp ↦
    Nat.le_floor (hpair.2.2.2.2.2.1 p hp).2.2
  obtain ⟨Z, a₁, a₂, hZ_pos, hZ_le_fib, hmul_tot, hLa_pos, hLa_le_S, hLb_pos, hLb_le_T,
    ha₁_pos, ha₁_H, ha₂_neg, ha₂_H, hB_val, hST_rep⟩ :=
    gap_rank2_slice_decomposition hpair hH_S hH_stepS hH_stepT
  set L_a := gapMaxSide S; set L_b := gapMaxSide T
  have hZ_le_n : (Z.card : ℝ) ≤ (n : ℝ) ^ τ :=
    (Nat.cast_le.mpr hZ_le_fib).trans hfib
  have hST_le : ((S.prodSize * T.prodSize : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β) := by
    rw [Nat.cast_mul]
    exact (mul_le_mul hpair.2.2.2.2.2.2.2.2.1 hpair.2.2.2.2.2.2.2.2.2.1 (Nat.cast_nonneg _)
      (by positivity)).trans_eq (by rw [← Real.rpow_add hn_pos, ← two_mul])
  have hFL_le_ST : Z.card * (L_a * L_b) ≤ S.prodSize * T.prodSize :=
    (Nat.mul_le_mul_right _ hZ_le_fib).trans_eq hmul_tot
  have hFL_le : ((Z.card * (L_a * L_b) : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β) :=
    (Nat.cast_le.mpr hFL_le_ST).trans hST_le
  have hLa_le : (L_a : ℝ) ≤ (n : ℝ) ^ β :=
    (Nat.cast_le.mpr hLa_le_S).trans hpair.2.2.2.2.2.2.2.2.1
  have hLb_le : (L_b : ℝ) ≤ (n : ℝ) ^ β :=
    (Nat.cast_le.mpr hLb_le_T).trans hpair.2.2.2.2.2.2.2.2.2.1
  have hmaxL_le : ((max L_a L_b : ℕ) : ℝ) ≤ (n : ℝ) ^ β := by push_cast; exact max_le hLa_le hLb_le
  set B₂ := Finset.range L_a ×ˢ Finset.range L_b
  let f : ℤ × (ℕ × ℕ) → ℤ := fun zu ↦ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ)
  set P₁ := (scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁)).filter
    fun (p : ℕ) ↦ ¬ (p : ℤ) ∣ a₁ ∧ ¬ (p : ℤ) ∣ a₂
  set P₂ := (scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂)).filter
    fun (p : ℕ) ↦ ¬ (p : ℤ) ∣ a₁ ∧ ¬ (p : ℤ) ∣ a₂
  set P₃ := (scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₃)).filter
    fun (p : ℕ) ↦ ¬ (p : ℤ) ∣ a₁ ∧ ¬ (p : ℤ) ∣ a₂
  have ha₁_pos' : 0 < a₁.natAbs := Int.natAbs_pos.mpr (by omega)
  have ha₂_pos' : 0 < a₂.natAbs := Int.natAbs_pos.mpr (by omega)
  have ha₁_exp : (a₁.natAbs : ℝ) ≤ Real.exp ((n : ℝ) ^ α) :=
    (Nat.cast_le.mpr ha₁_H).trans (Nat.floor_le (Real.exp_nonneg _))
  have ha₂_exp : (a₂.natAbs : ℝ) ≤ Real.exp ((n : ℝ) ^ α) :=
    (Nat.cast_le.mpr ha₂_H).trans (Nat.floor_le (Real.exp_nonneg _))
  obtain ⟨hP₁_ge, hP₁_le⟩ := hb1 a₁ a₂ ha₁_pos' ha₁_exp ha₂_pos' ha₂_exp
  obtain ⟨hP₂_ge, hP₂_le⟩ := hb2 a₁ a₂ ha₁_pos' ha₁_exp ha₂_pos' ha₂_exp
  obtain ⟨hP₃_ge, hP₃_le⟩ := hb3 a₁ a₂ ha₁_pos' ha₁_exp ha₂_pos' ha₂_exp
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
  have hcap₃ : ∀ z ∈ Z, ∀ u ∈ B₂, (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f (z, u)).card ≤ D₃ := by
    intro z hz u hu
    have hv := hB_val z hz u hu
    have heq : (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f (z, u)) =
        P₃.filter fun p ↦ p ∣ (f (z, u)).natAbs := by
      ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
    rw [heq]
    exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
      (hd3 (f (z, u)).natAbs (by dsimp only [f]; omega)
        ((Nat.cast_le.mpr (by dsimp only [f]; omega : (f (z, u)).natAbs ≤ H)).trans
          (Nat.floor_le (Real.exp_nonneg _))))
  have hcov₀ : ∀ t ∈ P₁ ×ˢ (P₂ ×ˢ P₃),
      ∃ zu ∈ Z ×ˢ B₂, (t.1 : ℤ) ∣ f zu ∧ (t.2.1 : ℤ) ∣ f zu ∧ (t.2.2 : ℤ) ∣ f zu := by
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
    obtain ⟨_, ⟨s, hs, w, hw, rfl⟩, hdvd⟩ := hpair.2.2.2.2.2.2.2.2.2.2.2 (t.1 * t.2.1 * t.2.2)
      (Nat.mul_pos (Nat.mul_pos (mem_scaledPrimeBand_prime h1r).pos
        (mem_scaledPrimeBand_prime h2r).pos) (mem_scaledPrimeBand_prime h3r).pos) hprod_le
    obtain ⟨z, hz, u, hu, heq⟩ := hST_rep s hs w hw
    refine ⟨(z, u), Finset.mem_product.mpr ⟨hz, hu⟩, ?_, ?_, ?_⟩
    · rw [show f (z, u) = (s : ℤ) - (w : ℤ) from heq.symm]
      exact dvd_trans (by exact_mod_cast dvd_mul_of_dvd_left (dvd_mul_right t.1 t.2.1) _) hdvd
    · rw [show f (z, u) = (s : ℤ) - (w : ℤ) from heq.symm]
      exact dvd_trans (by exact_mod_cast dvd_mul_of_dvd_left (dvd_mul_left t.2.1 t.1) _) hdvd
    · rw [show f (z, u) = (s : ℤ) - (w : ℤ) from heq.symm]
      exact dvd_trans (by exact_mod_cast dvd_mul_left t.2.2 _) hdvd
  have htriple : ∀ z ∈ Z, ∀ u ∈ B₂, ∀ v ∈ B₂, ∀ w ∈ B₂, det2 u v w ≠ 0 →
      (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f (z, u) ∧ (p : ℤ) ∣ f (z, v) ∧
        (p : ℤ) ∣ f (z, w)).card ≤ s₃ := by
    intro z _ u hu v hv w hw hdet
    have hu1 := Finset.mem_range.mp (Finset.mem_product.mp hu).1
    have hu2 := Finset.mem_range.mp (Finset.mem_product.mp hu).2
    have hv1 := Finset.mem_range.mp (Finset.mem_product.mp hv).1
    have hv2 := Finset.mem_range.mp (Finset.mem_product.mp hv).2
    have hw1 := Finset.mem_range.mp (Finset.mem_product.mp hw).1
    have hw2 := Finset.mem_range.mp (Finset.mem_product.mp hw).2
    have hdet_bd : (det2 u v w).natAbs ≤ 2 * (L_a * L_b) := by
      have ha : (((v.1 : ℤ) - u.1) * ((w.2 : ℤ) - u.2)).natAbs ≤ L_a * L_b := by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) (by omega)
      have hb : (((v.2 : ℤ) - u.2) * ((w.1 : ℤ) - u.1)).natAbs ≤ L_a * L_b := by
        rw [Int.natAbs_mul, mul_comm L_a L_b]; exact Nat.mul_le_mul (by omega) (by omega)
      have htri := Int.natAbs_sub_le (((v.1 : ℤ) - u.1) * ((w.2 : ℤ) - u.2))
        (((v.2 : ℤ) - u.2) * ((w.1 : ℤ) - u.1))
      unfold det2; omega
    have hLab_le : ((L_a * L_b : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β) :=
      (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ hZ_pos)).trans hFL_le
    have hdet_real : ((det2 u v w).natAbs : ℝ) ≤ 2 * (n : ℝ) ^ (2 * β) :=
      (Nat.cast_le.mpr hdet_bd).trans (by rw [Nat.cast_mul, Nat.cast_ofNat]; linarith)
    refine (Finset.card_le_card (t := (scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₃)).filter
        fun p ↦ p ∣ (det2 u v w).natAbs) fun p hp ↦ ?_).trans
      (hs3_b (det2 u v w).natAbs (Int.natAbs_pos.mpr hdet) hdet_real)
    rcases Finset.mem_filter.mp hp with ⟨hpP3, hfu, hfv, hfw⟩
    rcases Finset.mem_filter.mp hpP3 with ⟨hpR, hnd1, _⟩
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (mem_scaledPrimeBand_prime hpR)
    have hmul_dvd : (p : ℤ) ∣ a₁ * det2 u v w := by
      rw [show a₁ * det2 u v w = (f (z, v) - f (z, u)) * ((w.2 : ℤ) - u.2) -
        (f (z, w) - f (z, u)) * ((v.2 : ℤ) - u.2) by unfold det2; dsimp only [f]; ring]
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
  have hline : ∀ z ∈ Z, ∀ ℓ : (ℤ × ℤ) × ℤ, IsPrimDir ℓ.1 →
      ((P₁ ×ˢ P₂).filter fun pq ↦
        ∃ u ∈ B₂.filter (onLine ℓ), (pq.1 : ℤ) ∣ f (z, u) ∧ (pq.2 : ℤ) ∣ f (z, u)).card ≤
        C_line := by
    intro z hz ℓ hprim
    have hbd := line_pair_capacity_bound (L₁ := L_a) (L₂ := L_b) (H := H) (D₁ := D₁) (D₂ := D₂)
      (p₂_min := p₂_min) (r₁ := r₁) (c := z) (a₁ := a₁) (a₂ := a₂) (P₁ := P₁) (P₂ := P₂)
      hLa_pos hLb_pos (Nat.succ_pos _) hprim
      (fun p hp ↦ mem_scaledPrimeBand_prime (Finset.mem_filter.mp hp).1)
      (fun p hp ↦ mem_scaledPrimeBand_prime (Finset.mem_filter.mp hp).1)
      (fun p hp ↦ Nat.succ_le_of_lt (Nat.floor_lt' (mem_scaledPrimeBand_prime
        (Finset.mem_filter.mp hp).1).pos.ne' |>.mpr (mem_scaledPrimeBand_gt
        (Finset.mem_filter.mp hp).1)))
      (hB_val z hz) hcap₁ hcap₂
      (fun t ht0 htmax ↦ (Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.filter_subset _ _))).trans (hr1_b t ht0 (by
          have : (t : ℝ) ≤ ((max L_a L_b : ℕ) : ℝ) := by exact_mod_cast htmax.le
          linarith)))
    have hreal := hbd.trans (sliced_line_cap_real_bound hn4 hlog_ge1 hθ₁_pos hθ₂_pos
      hP₁_le hP₂_le hD₁_real hD₂_real hmaxL_le hp₂_min_gt hl1)
    have hCl : C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap < (C_line : ℝ) := by
      dsimp only [C_line]; push_cast; exact Nat.lt_floor_add_one _
    exact_mod_cast (hreal.trans_lt hCl).le
  have hhalt_cond : (((Z ×ˢ B₂).card * D₃ : ℕ) : ℝ) * ((n : ℝ) ^ (-η₀)) ^ T_max < 1 := by
    have hcard_le : (((Z ×ˢ B₂).card * D₃ : ℕ) : ℝ) ≤
        (n : ℝ) ^ (2 * β) * ((2 / θ₃) * (n : ℝ) ^ α) := by
      rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range,
        Nat.cast_mul]
      exact mul_le_mul hFL_le hD₃_real (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_right hcard_le (by positivity)).trans_lt hht
  have hCline_le : (C_line : ℝ) ≤ C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap + 1 := by
    dsimp only [C_line]; push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap)]
  obtain ⟨M, hM_sub, hM_ge, hM_sol⟩ := extract_sliced_heavy_pairs (L_a := L_a) (L_b := L_b)
    (D₃ := D₃) (s₃ := s₃) (C_line := C_line) (T_max := T_max) (f := f)
    hn4 (by positivity) hZ_le_n hτ_V hP₁_ge hP₂_ge hP₃_ge hP₃_le hl3 hCline_le
    hcap₃ htriple hline hcov₀ hhalt_cond hsv hve
  obtain ⟨Dstar, A, B_y, W₁, W₂, hA1, hB1, hAB_le, hDstar_pos, hW₁_pos, hW₁_le, hW₂_pos, hW₂_le,
      hDWW_ge, hDstar_spec, hdeg₁, hdeg₂⟩ :=
    sliced_classify_heavy_pairs_to_shrunken_box hn4 hlog_ge1 hLa_pos hLb_pos hZ_pos
      (Nat.succ_pos _) (Nat.succ_pos _) ha₁_pos ha₂_neg hθ₁_pos hθ₂_pos hClog_pos hsum rfl
      (hdj12.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (fun p hp ↦ (Finset.mem_filter.mp hp).2.1) (fun p hp ↦ (Finset.mem_filter.mp hp).2.1)
      (fun p hp ↦ Nat.succ_le_of_lt (Nat.floor_lt' (mem_scaledPrimeBand_prime
        (Finset.mem_filter.mp hp).1).pos.ne' |>.mpr (mem_scaledPrimeBand_gt
        (Finset.mem_filter.mp hp).1)))
      (fun p hp ↦ Nat.succ_le_of_lt (Nat.floor_lt' (mem_scaledPrimeBand_prime
        (Finset.mem_filter.mp hp).1).pos.ne' |>.mpr (mem_scaledPrimeBand_gt
        (Finset.mem_filter.mp hp).1)))
      hZ_le_n hFL_le hmaxL_le hp₁_min_gt hp₂_min_gt hP₁_ge hP₁_le hP₂_ge hP₂_le
      hD₁_real hD₂_real hl1 hl2 hl3 hfb hfd hB_val hST_rep
      (fun i hi1 hin ↦ by
        obtain ⟨_, ⟨s, hs, t, ht, rfl⟩, hdvd⟩ := hpair.2.2.2.2.2.2.2.2.2.2.2 i hi1 hin
        exact ⟨s, hs, t, ht, hdvd⟩)
      hcap₁ hcap₂ hM_sub hM_ge hM_sol hkl1 hkl2 hkl3 hkl4 hkl5
  exact ⟨n, hnN, P₁, P₂, Dstar, A, B_y, W₁, W₂, D₁, D₂, a₁, a₂,
    Finset.filter_subset _ _, Finset.filter_subset _ _,
    fun p hp ↦ (Finset.mem_filter.mp hp).2.1, fun p hp ↦ (Finset.mem_filter.mp hp).2.1,
    hP₁_le, hP₂_le, hD₁_real, hD₂_real, hA1, hB1, hAB_le, hDstar_pos, hW₁_pos, hW₁_le,
    hW₂_pos, hW₂_le, hDWW_ge, hDstar_spec, hdeg₁, hdeg₂⟩

/-! ### 4. Finite Shrunken-Box KST Contradictions -/

private theorem sliced_reverseKST_contradiction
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
      exact_mod_cast (Nat.mul_le_mul_right W₂ (Nat.mul_le_mul_left _ hW1_le1)).trans_eq (by ring)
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
    have hsq : (P₁.card : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * θ₁) :=
      (pow_le_pow_left₀ (by positivity) hP₁_le 2).trans_eq (by
        rw [← Real.rpow_natCast ((n : ℝ) ^ θ₁), ← Real.rpow_mul hn_pos.le]; congr 1; ring)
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

private theorem sliced_smallAlpha_contradiction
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
      exact_mod_cast (Nat.mul_le_mul_right W₂ (Nat.mul_le_mul_left _ hW1_le2)).trans_eq (by ring)
    linarith
  have hcodeg₁ := shrunken_box_codeg_le (a₂ := a₂) hP₁_sub hP₁_nd hAB_le hDstar_spec hdiv₁
  have hrev := reverse_kst_s2_bound Dstar P₁ (fun d (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2)
    (by omega : 3 ≤ W₁) hdeg₁ hcodeg₁
  have hDW1_cube : ((Dstar.card * W₁ ^ 3 : ℕ) : ℝ) ≤ 27 * (n : ℝ) ^ (3 * θ₁) := by
    have hc : ((Dstar.card * W₁ ^ 3 : ℕ) : ℝ) ≤ 27 * (P₁.card : ℝ) ^ 3 := by exact_mod_cast hrev
    have hp : (P₁.card : ℝ) ^ 3 ≤ (n : ℝ) ^ (3 * θ₁) :=
      (pow_le_pow_left₀ (by positivity) hP₁_le 3).trans_eq (by
        rw [← Real.rpow_natCast ((n : ℝ) ^ θ₁), ← Real.rpow_mul hn_pos.le]; congr 1; ring)
    linarith
  have hsum₂_sq : ((Dstar.card * W₂ : ℕ) : ℝ) ^ 2 ≤
      2 * (n : ℝ) ^ (2 * θ₂) + 320000 * (n : ℝ) ^ (2 * X) := by
    have h1 := pow_le_pow_left₀ (by positivity) hsum₂ 2
    have h2 : ((n : ℝ) ^ θ₂ + 400 * (n : ℝ) ^ X) ^ 2 ≤
        2 * ((n : ℝ) ^ θ₂) ^ 2 + 2 * (400 * (n : ℝ) ^ X) ^ 2 := by
      have hsq : 0 ≤ ((n : ℝ) ^ θ₂ - 400 * (n : ℝ) ^ X) ^ 2 := sq_nonneg _
      linarith [show ((n : ℝ) ^ θ₂ + 400 * (n : ℝ) ^ X) ^ 2 +
          ((n : ℝ) ^ θ₂ - 400 * (n : ℝ) ^ X) ^ 2 =
          2 * ((n : ℝ) ^ θ₂) ^ 2 + 2 * (400 * (n : ℝ) ^ X) ^ 2 by ring]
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

/-! ### 5. Headline Unbounded-Rank Super-Chebyshev Refutation Theorems (`S1`, `S2`, `S3`) -/

/-- **Theorem S1 (Unbounded-Rank Forward-KST Super-Chebyshev Refutation):**
For every `0 < α < 1 / 3`, `0 ≤ τ < min (α / 9) ((1 - 3 * α) / 2)`, and
`2 * β < 1 - 5 * α / 6 - 3 * τ / 2`, no asymptotic family of arbitrary-rank strong divisor pairs
`(S, T)` with `gapRank2FiberCount S T ≤ n ^ τ` exists. Strictly beats Chebyshev `2 * β < 1 - α`
throughout the entire parameter range. -/
theorem unboundedRank_superChebyshev_forwardKST
    (α β τ : ℝ) (hα₀ : 0 < α) (hα : α < 1 / 3)
    (hτ₀ : 0 ≤ τ) (hτ : τ < min (α / 9) ((1 - 3 * α) / 2))
    (hβ : 2 * β < 1 - 5 * α / 6 - 3 * τ / 2) :
    ¬ Rank2FiberStrongDivisorConjecture τ α β := by
  intro hconj0
  have hτ1 : τ < α / 9 := lt_of_lt_of_le hτ (min_le_left _ _)
  have hτ2 : τ < (1 - 3 * α) / 2 := lt_of_lt_of_le hτ (min_le_right _ _)
  set β' := max β ((1 - 5 * α / 6 - 3 * τ / 2) / 4)
  have hβ' : 2 * β' < 1 - 5 * α / 6 - 3 * τ / 2 := by
    dsimp only [β']; simp only [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), max_lt_iff]
    exact ⟨hβ, by linarith⟩
  have hconj : Rank2FiberStrongDivisorConjecture τ α β' :=
    rank2FiberStrongDivisorConjecture_mono_beta (le_max_left β _) hconj0
  set γ := (1 - 5 * α / 6 - 3 * τ / 2) - 2 * β'
  have hγ_eq : γ = (1 - 5 * α / 6 - 3 * τ / 2) - 2 * β' := rfl
  have hγ : 0 < γ := by linarith
  set m₂ := (1 - 3 * α) / 2 - τ
  have hm₂_eq : m₂ = (1 - 3 * α) / 2 - τ := rfl
  have hm₂ : 0 < m₂ := by linarith
  set ε := min (m₂ / 4) (min (γ / 16) (min (α / 16) (1 / 40)))
  have hε₀ : 0 < ε := by positivity
  have hε1 : ε ≤ m₂ / 4 := min_le_left _ _
  have hε2 : ε ≤ γ / 16 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε3 : ε ≤ α / 16 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε4 : ε ≤ 1 / 40 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  set η := min (γ / 16) (min (α / 8) (1 / 40))
  have hη₀ : 0 < η := by positivity
  have hη1 : η ≤ γ / 16 := min_le_left _ _
  have hη2 : η ≤ α / 8 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hη3 : η ≤ 1 / 40 := le_trans (min_le_right _ _) (min_le_right _ _)
  set θ₁ := α + τ + ε; set θ₃ := α + ε; set θ₂ := 1 - 2 * α - τ - 2 * ε
  set X := 2 * β' + τ - 2 * θ₃ / 3 + 2 * η
  set δ := min (γ / 4) (min ((θ₂ - α) / 2) (θ₁ / 4))
  have hδ₀ : 0 < δ := by
    have : 0 < θ₂ - α := by dsimp only [θ₂, m₂] at *; linarith
    have : 0 < θ₁ := by dsimp only [θ₁]; linarith
    positivity
  have hδ1 : δ ≤ γ / 4 := min_le_left _ _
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
    have hθ₂p : 0 < θ₂ := by dsimp only [θ₂, m₂] at *; linarith
    have hs₁p : (0 : ℝ) < Real.sqrt (2 * (s₁ : ℝ)) := by positivity
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ),
      eventually_band_divisors_const_le (θ := θ₁) (by norm_num : (0 : ℝ) < 2) hs₁_gt,
      eventually_rpow_lt_const_mul_rpow (γ₁ := θ₁ + α) (γ₂ := θ₁ + θ₂ - δ)
        (c := 1 / (2 * (2 / θ₂))) (by positivity) (by dsimp only [θ₁, θ₂, m₂] at *; linarith),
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
    extract_sliced_shrunken_box_witness (θ₁ := θ₁) (θ₂ := θ₂) (θ₃ := θ₃) (η := η) (δ := δ)
      hα₀ hτ₀ hη₀ hδ₀ (by dsimp only [θ₁]; linarith) (by dsimp only [θ₂, m₂] at *; linarith)
      (by dsimp only [θ₃]; linarith) (by dsimp only [θ₁, θ₂, θ₃]; ring)
      (by dsimp only [θ₁, θ₂, m₂] at *; linarith) (by dsimp only [θ₃]; linarith)
      (by dsimp only [θ₁, θ₂, m₂] at *; linarith) (by dsimp only [θ₁]; linarith)
      (by dsimp only [θ₂, m₂] at *; linarith) (by dsimp only [θ₁]; linarith)
      (by dsimp only [θ₁, θ₂, γ]; linarith) (by dsimp only [θ₃, γ]; linarith)
      (by dsimp only [θ₃, γ]; linarith) (by dsimp only [θ₃, γ]; linarith)
      (by dsimp only [θ₁, θ₂, θ₃, γ]; linarith) (by dsimp only [θ₁, θ₂, θ₃, γ]; linarith) hconj N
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

/-- **Theorem S2 (Unbounded-Rank Small-`α` Reverse-KST Super-Chebyshev Refutation):**
For every `0 < α ≤ 3 / 19`, `0 ≤ τ < α / 3`, and `2 * β < 1 - 2 * α / 3 - τ`, no asymptotic
family of arbitrary-rank strong divisor pairs `(S, T)` with `gapRank2FiberCount S T ≤ n ^ τ`
exists. Doubles the super-Chebyshev gain to `+α / 3` at `τ = 0` and stays strictly past Chebyshev
for every `τ < α / 3`. -/
theorem unboundedRank_superChebyshev_smallAlpha
    (α β τ : ℝ) (hα₀ : 0 < α) (hα : α ≤ 3 / 19)
    (hτ₀ : 0 ≤ τ) (hτ : τ < α / 3)
    (hβ : 2 * β < 1 - 2 * α / 3 - τ) :
    ¬ Rank2FiberStrongDivisorConjecture τ α β := by
  intro hconj0
  set β' := max β ((1 - 2 * α / 3 - τ) / 4)
  have hβ' : 2 * β' < 1 - 2 * α / 3 - τ := by
    dsimp only [β']; simp only [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), max_lt_iff]
    exact ⟨hβ, by linarith⟩
  have hconj : Rank2FiberStrongDivisorConjecture τ α β' :=
    rank2FiberStrongDivisorConjecture_mono_beta (le_max_left β _) hconj0
  set γ := (1 - 2 * α / 3 - τ) - 2 * β'
  have hγ_eq : γ = (1 - 2 * α / 3 - τ) - 2 * β' := rfl
  have hγ : 0 < γ := by linarith
  set m₁ := α / 3 - τ
  have hm₁_eq : m₁ = α / 3 - τ := rfl
  have hm₁ : 0 < m₁ := by linarith
  set ε := min (γ / 16) (min (α / 6) (1 / 40))
  have hε₀ : 0 < ε := by positivity
  have hε1 : ε ≤ γ / 16 := min_le_left _ _
  have hε2 : ε ≤ α / 6 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε3 : ε ≤ 1 / 40 := le_trans (min_le_right _ _) (min_le_right _ _)
  set η := min (γ / 16) (min (m₁ / 2) (min (α / 6) (1 / 40)))
  have hη₀ : 0 < η := by positivity
  have hη1 : η ≤ γ / 16 := min_le_left _ _
  have hη2 : η ≤ m₁ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hη3 : η ≤ α / 6 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hη4 : η ≤ 1 / 40 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  set θ₃ := α + ε; set θ₁ := 1 / 3 - 4 * α / 9; set θ₂ := 2 / 3 - 5 * α / 9 - ε
  set X := 2 * β' + τ - 2 * θ₃ / 3 + 2 * η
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
    extract_sliced_shrunken_box_witness (θ₁ := θ₁) (θ₂ := θ₂) (θ₃ := θ₃) (η := η) (δ := δ)
      hα₀ hτ₀ hη₀ hδ₀ (by dsimp only [θ₁]; linarith) (by dsimp only [θ₂]; linarith)
      (by dsimp only [θ₃]; linarith) (by dsimp only [θ₁, θ₂, θ₃]; ring)
      (by dsimp only [θ₁, θ₂]; linarith) (by dsimp only [θ₃, m₁] at *; linarith)
      (by dsimp only [θ₁, θ₂]; linarith) (by dsimp only [θ₁]; linarith)
      (by dsimp only [θ₂]; linarith) (by dsimp only [θ₁]; linarith)
      (by dsimp only [θ₁, θ₂, γ]; linarith) (by dsimp only [θ₃, γ]; linarith)
      (by dsimp only [θ₃, γ]; linarith) (by dsimp only [θ₃, γ]; linarith)
      (by dsimp only [θ₁, θ₂, θ₃, γ]; linarith) (by dsimp only [θ₁, θ₂, θ₃, γ]; linarith) hconj N
  obtain ⟨hn1, hdiv₁, hlt1, hlt2⟩ := hN n hnN
  exact sliced_smallAlpha_contradiction hn1 hA1 hB1 hW₂_le
    hP₁_sub hP₂_sub hP₁_nd hP₂_nd hP₁_le hP₂_le hD₂_le hAB_le hDWW_ge hDstar_spec hdeg₁ hdeg₂
    hdiv₁ hlt1 hlt2

/-- **Theorem S3 (Unbounded-Rank Large-`α` Reverse-KST Super-Chebyshev Refutation):**
For every `3 / 10 < α < 1 / 3`, `0 ≤ τ < min (1 / 5 - 8 * α / 15) ((1 - 3 * α) / 2)`, and
`2 * β < 3 / 2 - 7 * α / 3 - 5 * τ / 2`, no asymptotic family of arbitrary-rank strong divisor
pairs `(S, T)` with `gapRank2FiberCount S T ≤ n ^ τ` exists. -/
theorem unboundedRank_superChebyshev_largeAlpha
    (α β τ : ℝ) (hα₀ : 3 / 10 < α) (hα : α < 1 / 3)
    (hτ₀ : 0 ≤ τ) (hτ : τ < min (1 / 5 - 8 * α / 15) ((1 - 3 * α) / 2))
    (hβ : 2 * β < 3 / 2 - 7 * α / 3 - 5 * τ / 2) :
    ¬ Rank2FiberStrongDivisorConjecture τ α β := by
  intro hconj0
  have hτ1 : τ < 1 / 5 - 8 * α / 15 := lt_of_lt_of_le hτ (min_le_left _ _)
  have hτ2 : τ < (1 - 3 * α) / 2 := lt_of_lt_of_le hτ (min_le_right _ _)
  set β' := max β ((3 / 2 - 7 * α / 3 - 5 * τ / 2) / 4)
  have hβ' : 2 * β' < 3 / 2 - 7 * α / 3 - 5 * τ / 2 := by
    dsimp only [β']; simp only [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), max_lt_iff]
    exact ⟨hβ, by linarith⟩
  have hconj : Rank2FiberStrongDivisorConjecture τ α β' :=
    rank2FiberStrongDivisorConjecture_mono_beta (le_max_left β _) hconj0
  set γ := (3 / 2 - 7 * α / 3 - 5 * τ / 2) - 2 * β'
  have hγ_eq : γ = (3 / 2 - 7 * α / 3 - 5 * τ / 2) - 2 * β' := rfl
  have hγ : 0 < γ := by linarith
  set m₂ := (1 - 3 * α) / 2 - τ
  have hm₂_eq : m₂ = (1 - 3 * α) / 2 - τ := rfl
  have hm₂ : 0 < m₂ := by linarith
  set ε := min (m₂ / 4) (min (γ / 16) (min (α / 16) (1 / 40)))
  have hε₀ : 0 < ε := by positivity
  have hε1 : ε ≤ m₂ / 4 := min_le_left _ _
  have hε2 : ε ≤ γ / 16 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε3 : ε ≤ α / 16 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε4 : ε ≤ 1 / 40 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  set η := min (γ / 16) (min (α / 16) (1 / 40))
  have hη₀ : 0 < η := by positivity
  have hη1 : η ≤ γ / 16 := min_le_left _ _
  have hη2 : η ≤ α / 16 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hη3 : η ≤ 1 / 40 := le_trans (min_le_right _ _) (min_le_right _ _)
  set θ₁ := α + τ + ε; set θ₃ := α + ε; set θ₂ := 1 - 2 * α - τ - 2 * ε
  set X := 2 * β' + τ - 2 * θ₃ / 3 + 2 * η
  have hX_lt_2θ₁ : X < ((1 + 1 : ℕ) : ℝ) * θ₁ := by
    push_cast; dsimp only [X, θ₁, θ₃, γ]; linarith
  have hX_lt_sum : X < θ₁ + θ₂ := by dsimp only [X, θ₁, θ₂, θ₃, γ]; linarith
  set δ := min (γ / 8) (min ((θ₂ - α) / 4) (min (θ₁ / 4) (min (θ₂ / 8) ((θ₁ + θ₂ - X) / 2))))
  have hδ₀ : 0 < δ := by
    have : 0 < θ₂ - α := by dsimp only [θ₂, m₂] at *; linarith
    have : 0 < θ₁ := by dsimp only [θ₁]; linarith
    have : 0 < θ₂ := by dsimp only [θ₂, m₂] at *; linarith
    have : 0 < θ₁ + θ₂ - X := by linarith
    positivity
  have hδ1 : δ ≤ γ / 8 := min_le_left _ _
  have hδ2 : δ ≤ (θ₂ - α) / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ3 : δ ≤ θ₁ / 4 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ4 : δ ≤ θ₂ / 8 := le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hδ5 : δ ≤ (θ₁ + θ₂ - X) / 2 := le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  set s₂ : ℕ := ⌊max X 0 / θ₂⌋₊ + 1
  have hθ₂p : 0 < θ₂ := by dsimp only [θ₂, m₂] at *; linarith
  have hs₂_gt : X < ((s₂ + 1 : ℕ) : ℝ) * θ₂ := by
    have h1 := (div_lt_iff₀ hθ₂p).mp (Nat.lt_floor_add_one (max X 0 / θ₂))
    have h2 : X ≤ max X 0 := le_max_left _ _
    push_cast [s₂]; linarith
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
    extract_sliced_shrunken_box_witness (θ₁ := θ₁) (θ₂ := θ₂) (θ₃ := θ₃) (η := η) (δ := δ)
      (by linarith) hτ₀ hη₀ hδ₀ (by dsimp only [θ₁]; linarith)
      (by dsimp only [θ₂, m₂] at *; linarith)
      (by dsimp only [θ₃]; linarith) (by dsimp only [θ₁, θ₂, θ₃]; ring)
      (by dsimp only [θ₁, θ₂, m₂] at *; linarith) (by dsimp only [θ₃]; linarith)
      (by dsimp only [θ₁, θ₂, m₂] at *; linarith) (by dsimp only [θ₁]; linarith)
      (by dsimp only [θ₂, m₂] at *; linarith) (by dsimp only [θ₁]; linarith)
      (by dsimp only [θ₁, θ₂, γ]; linarith) (by dsimp only [θ₃, γ]; linarith)
      (by dsimp only [θ₃, γ]; linarith) (by dsimp only [θ₃, γ]; linarith)
      (by dsimp only [θ₁, θ₂, θ₃, γ]; linarith) (by dsimp only [θ₁, θ₂, θ₃, γ]; linarith) hconj N
  obtain ⟨hn1, hdiv₁, hdiv₂, hlt1, hlt2, hlt3⟩ := hN n hnN
  exact sliced_reverseKST_contradiction hn1 hA1 hB1 hDstar_pos hW₂_le
    hP₁_sub hP₂_sub hP₁_nd hP₂_nd hP₁_le hP₂_le hD₂_le hAB_le hDWW_ge hDstar_spec hdeg₁ hdeg₂
    hdiv₁ hdiv₂ hlt1 hlt2 hlt3

/-! ### 6. Crisp `τ = 0` Corollaries Strictly Subsuming Unrestricted Rank 2 -/

/-- One-line corollary: setting `τ = 0` in `unboundedRank_superChebyshev_forwardKST` strictly
subsumes the unrestricted rank-2 super-Chebyshev refutation across all `0 < α < 1 / 3`. -/
theorem unboundedRank_forwardKST_subsumes_rank2
    (α β : ℝ) (hα₀ : 0 < α) (hα : α < 1 / 3) (hβ : 2 * β < 1 - 5 * α / 6) :
    ¬ BoundedRankStrongDivisorConjecture 2 α β := fun h ↦
  unboundedRank_superChebyshev_forwardKST α β 0 hα₀ hα le_rfl
    (lt_min (by linarith) (by linarith)) (by linarith)
    (rank2FiberStrongDivisorConjecture_of_boundedRank_two le_rfl h)

/-- One-line corollary: setting `τ = 0` in `unboundedRank_superChebyshev_smallAlpha` strictly
subsumes the unrestricted rank-2 small-`α` refutation across `0 < α ≤ 3 / 19`. -/
theorem unboundedRank_smallAlpha_subsumes_rank2
    (α β : ℝ) (hα₀ : 0 < α) (hα : α ≤ 3 / 19) (hβ : 2 * β < 1 - 2 * α / 3) :
    ¬ BoundedRankStrongDivisorConjecture 2 α β := fun h ↦
  unboundedRank_superChebyshev_smallAlpha α β 0 hα₀ hα le_rfl (by linarith) (by linarith)
    (rank2FiberStrongDivisorConjecture_of_boundedRank_two le_rfl h)

/-- One-line corollary: setting `τ = 0` in `unboundedRank_superChebyshev_largeAlpha` strictly
subsumes the unrestricted rank-2 large-`α` reverse-KST refutation across `3 / 10 < α < 1 / 3`. -/
theorem unboundedRank_largeAlpha_subsumes_rank2
    (α β : ℝ) (hα₀ : 3 / 10 < α) (hα : α < 1 / 3) (hβ : 2 * β < 3 / 2 - 7 * α / 3) :
    ¬ BoundedRankStrongDivisorConjecture 2 α β := fun h ↦
  unboundedRank_superChebyshev_largeAlpha α β 0 hα₀ hα le_rfl
    (lt_min (by linarith) (by linarith)) (by linarith)
    (rank2FiberStrongDivisorConjecture_of_boundedRank_two le_rfl h)

end Papers.rank2_umans_wang_refutation

end
