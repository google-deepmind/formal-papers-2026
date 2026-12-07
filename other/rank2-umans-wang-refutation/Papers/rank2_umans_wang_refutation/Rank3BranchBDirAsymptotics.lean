module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.rank2_umans_wang_refutation.PrimeBandRosser
public import Papers.rank2_umans_wang_refutation.SuperChebyshevRank2Classification
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

import Papers.rank2_umans_wang_refutation.Rank2LatticeGeometry
import Papers.rank2_umans_wang_refutation.Rank3BranchSetup
import Papers.rank2_umans_wang_refutation.Rank3ReverseKST
import Papers.rank2_umans_wang_refutation.TriplePrimeRank2Potential
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forward-KST Asymptotic Direction-Sum Bounds for Branch B2

This internal helper module provides `eventually_close_B2_dir_sums`, closing both the `p₄ ∤`
and `p₄ ∣` non-axis primitive-direction sums arising from `four_way_pair_classification_with_p4`
inside Branch B2.
-/

public section

namespace Papers.rank2_umans_wang_refutation

open scoped BigOperators

/-- Forward-KST asymptotic direction-sum bounds closing both the `p₄ ∤` and `p₄ ∣` non-axis
primitive-direction sums in Branch B2. -/
theorem eventually_close_B2_dir_sums
    {α β θ₁ θ₂ θ₃ θ₄ η C_log : ℝ}
    (hα : 0 < α) (hη : 0 < η)
    (hθ₄ : α < θ₄) (hθ₁ : θ₄ < θ₁) (hθ₃ : θ₁ < θ₃) (hθ₂ : θ₃ < θ₂)
    (hsum : θ₁ + θ₂ + θ₃ + θ₄ = 1) (hClog : 0 < C_log)
    (h2β : 2 * β < 1 - θ₁ / 2 - θ₃ / 3 - 4 * η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (L₁ L₂ D₁ D₂ V p₄ : ℕ) (a₁ a₂ : ℤ) (P₁ P₂ : Finset ℕ) (D_no4 D_yes4 : Finset (ℤ × ℤ)),
        P₁ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁) →
        P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂) →
        (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁ → (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂ →
        (∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁) → (∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁) →
        (∀ p ∈ P₂, Nat.Prime p) →
        (∀ p ∈ P₂, ⌊(1 / 2 : ℝ) * (n : ℝ) ^ θ₂⌋₊ + 1 ≤ p) →
        Nat.Prime p₄ → ¬ (p₄ : ℤ) ∣ a₁ → p₄ ∉ P₂ → (1 / 2 : ℝ) * (n : ℝ) ^ θ₄ < (p₄ : ℝ) →
        2 ≤ V → (n : ℝ) ^ (θ₃ / 3 - η) < ((V - 1 : ℕ) : ℝ) →
        ((L₁ * L₂ : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β) →
        (D₂ : ℝ) ≤ (3 / θ₂) * (n : ℝ) ^ α →
        ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
        ((Nat.log 2 D₂ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
        D_no4 ⊆ nonAxisPrimDirs (L₁ / ((V - 1) * p₄)) (L₂ / ((V - 1) * p₄)) →
        D_yes4 ⊆ nonAxisPrimDirs (L₁ / (V - 1)) (L₂ / (V - 1)) →
        (∀ d ∈ D_yes4, (p₄ : ℤ) ∣ a₁ * d.1 + a₂ * d.2) →
        (∀ d ∈ D_no4, (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₁ ∧
          (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₂) →
        (∀ d ∈ D_yes4, (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₁ ∧
          (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₂) →
        ((∑ d ∈ D_no4,
          (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
          (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) <
          (n : ℝ) ^ (θ₁ + θ₂ - δ) ∧
        ((∑ d ∈ D_yes4,
          (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
          (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) <
          (n : ℝ) ^ (θ₁ + θ₂ - δ) := by
  have hθ₁_pos : 0 < θ₁ := by linarith
  have hθ₂_pos : 0 < θ₂ := by linarith
  have hθ₄_pos : 0 < θ₄ := by linarith
  set X_yes := 2 * β - 2 * θ₃ / 3 + 2 * η
  set X_no := 2 * β - 2 * θ₃ / 3 - θ₄ + 2 * η
  set s₁ : ℕ := ⌊max X_yes 0 / θ₁⌋₊ + 1
  have hs₁_gt : X_yes < ((s₁ + 1 : ℕ) : ℝ) * θ₁ := by
    have h1 := (div_lt_iff₀ hθ₁_pos).mp (Nat.lt_floor_add_one (max X_yes 0 / θ₁))
    have h2 : X_yes ≤ max X_yes 0 := le_max_left _ _
    push_cast [s₁]; linarith
  have hgap_yes : X_yes - θ₄ + θ₁ / 2 < θ₁ + θ₂ := by
    dsimp only [X_yes]; linarith
  have hgap_no : X_no + θ₁ / 2 < θ₁ + θ₂ := by
    dsimp only [X_no]; linarith
  set δ := min (min (θ₂ - α) (θ₁ / 2))
    (min ((θ₁ + θ₂) - (X_yes - θ₄ + θ₁ / 2)) ((θ₁ + θ₂) - (X_no + θ₁ / 2))) / 6
  have hδ_pos : 0 < δ := by
    have h1 : 0 < θ₂ - α := by linarith
    have h2 : 0 < (θ₁ + θ₂) - (X_yes - θ₄ + θ₁ / 2) := by linarith
    have h3 : 0 < (θ₁ + θ₂) - (X_no + θ₁ / 2) := by linarith
    dsimp only [δ]; positivity
  have hδ_a : θ₁ + α < θ₁ + θ₂ - 2 * δ := by
    have h1 : δ ≤ (θ₂ - α) / 6 := div_le_div_of_nonneg_right
      (le_trans (min_le_left _ _) (min_le_left _ _)) (by norm_num)
    linarith
  have hδ_b : θ₂ + θ₁ / 2 < θ₁ + θ₂ - 2 * δ := by
    have h1 : δ ≤ (θ₁ / 2) / 6 := div_le_div_of_nonneg_right
      (le_trans (min_le_left _ _) (min_le_right _ _)) (by norm_num)
    linarith
  have hδ_c : X_yes - θ₄ + θ₁ / 2 < θ₁ + θ₂ - 2 * δ := by
    have h1 : δ ≤ ((θ₁ + θ₂) - (X_yes - θ₄ + θ₁ / 2)) / 6 := div_le_div_of_nonneg_right
      (le_trans (min_le_right _ _) (min_le_left _ _)) (by norm_num)
    linarith
  have hδ_d : X_no + θ₁ / 2 < θ₁ + θ₂ - 2 * δ := by
    have h1 : δ ≤ ((θ₁ + θ₂) - (X_no + θ₁ / 2)) / 6 := div_le_div_of_nonneg_right
      (le_trans (min_le_right _ _) (min_le_right _ _)) (by norm_num)
    linarith
  have hsq_pos : (0 : ℝ) < Real.sqrt (2 * (s₁ : ℝ)) := by positivity
  have hdiv1 := eventually_band_divisors_const_le (θ := θ₁) (γ_m := X_yes) (s := s₁) (C_m := 2)
    (by norm_num) hs₁_gt
  have h4abs := eventually_rpow_lt_const_mul_rpow (γ₁ := 2 * β - 2 * θ₃ / 3 - 2 * θ₄ + 2 * η)
    (γ₂ := X_no) (c := 1 / 4) (by norm_num) (by dsimp only [X_no]; linarith)
  have hdyad := eventually_polylog_rpow_lt 2 (γ₁ := θ₁ + θ₂ - 2 * δ) (γ₂ := θ₁ + θ₂ - δ)
    (c := 1 / (4 * C_log ^ 2)) (by positivity) (by linarith)
  have hsm := eventually_rpow_lt_const_mul_rpow (γ₁ := θ₁ + α) (γ₂ := θ₁ + θ₂ - 2 * δ)
    (c := 1 / (6 / θ₂)) (by positivity) hδ_a
  have hbg1 := eventually_rpow_lt_const_mul_rpow (γ₁ := θ₂ + θ₁ / 2) (γ₂ := θ₁ + θ₂ - 2 * δ)
    (c := 1 / (4 * Real.sqrt (2 * (s₁ : ℝ)))) (by positivity) hδ_b
  have hbg2 := eventually_rpow_lt_const_mul_rpow (γ₁ := X_no + θ₁ / 2) (γ₂ := θ₁ + θ₂ - 2 * δ)
    (c := 1 / (800 * Real.sqrt (2 * (s₁ : ℝ)))) (by positivity) hδ_d
  have hbg3 := eventually_rpow_lt_const_mul_rpow (γ₁ := X_yes - θ₄ + θ₁ / 2)
    (γ₂ := θ₁ + θ₂ - 2 * δ) (c := 1 / (128 * Real.sqrt (2 * (s₁ : ℝ)))) (by positivity) hδ_c
  refine ⟨δ, hδ_pos, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hdiv1, h4abs, hdyad, hsm, hbg1, hbg2, hbg3]
    with n hn hd1 h4ab hdy hsm' hbg1' hbg2' hbg3'
    L₁ L₂ D₁ D₂ V p₄ a₁ a₂ P₁ P₂ D_no4 D_yes4
    hP₁_sub hP₂_sub hP₁_le hP₂_le hP₁_nd hP₂_nd hP₂_pr hP₂_ge
    hp₄_pr hp₄_nd hp₄_notP₂ hp₄_gt hV2 hV1_gt hL_le hD₂_le hl1 hl2
    hDno_sub hDyes_sub hDyes_p4 hcap_no hcap_yes
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hV1_pos : (0 : ℝ) < ((V - 1 : ℕ) : ℝ) := lt_trans (by positivity) hV1_gt
  have hp₄_pos : (0 : ℝ) < (p₄ : ℝ) := lt_trans (by positivity) hp₄_gt
  have hdy_mul : 4 * ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) * ((Nat.log 2 D₂ + 1 : ℕ) : ℝ) *
      (n : ℝ) ^ (θ₁ + θ₂ - 2 * δ) < (n : ℝ) ^ (θ₁ + θ₂ - δ) := by
    have hm := mul_le_mul hl1 hl2 (by positivity) (by positivity)
    have h4m := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 4)
    have hlt2 := mul_lt_mul_of_pos_left hdy (show (0 : ℝ) < 4 * C_log ^ 2 by positivity)
    rw [show 4 * C_log ^ 2 * (1 / (4 * C_log ^ 2) * (n : ℝ) ^ (θ₁ + θ₂ - δ)) =
      (n : ℝ) ^ (θ₁ + θ₂ - δ) by field_simp] at hlt2
    calc 4 * ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) * ((Nat.log 2 D₂ + 1 : ℕ) : ℝ) *
          (n : ℝ) ^ (θ₁ + θ₂ - 2 * δ)
        ≤ 4 * (C_log * Real.log (n : ℝ) * (C_log * Real.log (n : ℝ))) *
          (n : ℝ) ^ (θ₁ + θ₂ - 2 * δ) := by
          have := mul_le_mul_of_nonneg_right h4m (by positivity :
            0 ≤ (n : ℝ) ^ (θ₁ + θ₂ - 2 * δ))
          linarith
      _ = 4 * C_log ^ 2 * ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (θ₁ + θ₂ - 2 * δ)) := by ring
      _ < (n : ℝ) ^ (θ₁ + θ₂ - δ) := hlt2
  have hsm_lt : 2 * (P₁.card : ℝ) * (D₂ : ℝ) < (n : ℝ) ^ (θ₁ + θ₂ - 2 * δ) := by
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left hP₁_le (by norm_num : (0 : ℝ) ≤ 2)) hD₂_le
      (by positivity) (by positivity)
    rw [show 2 * (n : ℝ) ^ θ₁ * ((3 / θ₂) * (n : ℝ) ^ α) =
      (6 / θ₂) * (n : ℝ) ^ (θ₁ + α) by rw [Real.rpow_add hn_pos]; ring] at hm
    have hlt := mul_lt_mul_of_pos_left hsm' (show (0 : ℝ) < 6 / θ₂ by positivity)
    rw [show 6 / θ₂ * (1 / (6 / θ₂) * (n : ℝ) ^ (θ₁ + θ₂ - 2 * δ)) =
      (n : ℝ) ^ (θ₁ + θ₂ - 2 * δ) by field_simp] at hlt
    linarith
  have hbg1_lt : 2 * Real.sqrt (2 * (s₁ : ℝ)) * (n : ℝ) ^ (θ₂ + θ₁ / 2) <
      (1 / 2) * (n : ℝ) ^ (θ₁ + θ₂ - 2 * δ) := by
    have hlt := mul_lt_mul_of_pos_left hbg1' (show (0 : ℝ) < 2 * Real.sqrt (2 * (s₁ : ℝ)) by
      positivity)
    rwa [show 2 * Real.sqrt (2 * (s₁ : ℝ)) *
        (1 / (4 * Real.sqrt (2 * (s₁ : ℝ))) * (n : ℝ) ^ (θ₁ + θ₂ - 2 * δ)) =
        (1 / 2) * (n : ℝ) ^ (θ₁ + θ₂ - 2 * δ) by field_simp; ring] at hlt
  have hbg2_lt : 400 * Real.sqrt (2 * (s₁ : ℝ)) * (n : ℝ) ^ (X_no + θ₁ / 2) <
      (1 / 2) * (n : ℝ) ^ (θ₁ + θ₂ - 2 * δ) := by
    have hlt := mul_lt_mul_of_pos_left hbg2' (show (0 : ℝ) < 400 * Real.sqrt (2 * (s₁ : ℝ)) by
      positivity)
    rwa [show 400 * Real.sqrt (2 * (s₁ : ℝ)) *
        (1 / (800 * Real.sqrt (2 * (s₁ : ℝ))) * (n : ℝ) ^ (θ₁ + θ₂ - 2 * δ)) =
        (1 / 2) * (n : ℝ) ^ (θ₁ + θ₂ - 2 * δ) by field_simp; ring] at hlt
  have hbg3_lt : 64 * Real.sqrt (2 * (s₁ : ℝ)) * (n : ℝ) ^ (X_yes - θ₄ + θ₁ / 2) <
      (1 / 2) * (n : ℝ) ^ (θ₁ + θ₂ - 2 * δ) := by
    have hlt := mul_lt_mul_of_pos_left hbg3' (show (0 : ℝ) < 64 * Real.sqrt (2 * (s₁ : ℝ)) by
      positivity)
    rwa [show 64 * Real.sqrt (2 * (s₁ : ℝ)) *
        (1 / (128 * Real.sqrt (2 * (s₁ : ℝ))) * (n : ℝ) ^ (θ₁ + θ₂ - 2 * δ)) =
        (1 / 2) * (n : ℝ) ^ (θ₁ + θ₂ - 2 * δ) by field_simp; ring] at hlt
  have hX_no_le_yes : X_no ≤ X_yes := by dsimp only [X_no, X_yes]; linarith
  have hAB_yes : (((L₁ / (V - 1)) * (L₂ / (V - 1)) : ℕ) : ℝ) ≤ (n : ℝ) ^ X_yes := by
    have h1 : (((L₁ / (V - 1)) * (L₂ / (V - 1)) : ℕ) : ℝ) ≤
        ((L₁ * L₂ : ℕ) : ℝ) / ((V - 1 : ℕ) : ℝ) ^ 2 := by
      rw [Nat.cast_mul, Nat.cast_mul]
      have ha : ((L₁ / (V - 1) : ℕ) : ℝ) ≤ (L₁ : ℝ) / ((V - 1 : ℕ) : ℝ) := Nat.cast_div_le
      have hb : ((L₂ / (V - 1) : ℕ) : ℝ) ≤ (L₂ : ℝ) / ((V - 1 : ℕ) : ℝ) := Nat.cast_div_le
      exact (mul_le_mul ha hb (by positivity) (by positivity)).trans_eq (by ring)
    have hVsq : (n : ℝ) ^ (2 * θ₃ / 3 - 2 * η) ≤ ((V - 1 : ℕ) : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hV1_gt.le 2
      rwa [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
        show (θ₃ / 3 - η) * ((2 : ℕ) : ℝ) = 2 * θ₃ / 3 - 2 * η by ring] at h
    exact h1.trans ((div_le_div₀ (by positivity) hL_le (by positivity) hVsq).trans_eq
      (by rw [← Real.rpow_sub hn_pos]; congr 1; dsimp only [X_yes]; ring))
  have hAB_no : (((L₁ / ((V - 1) * p₄)) * (L₂ / ((V - 1) * p₄)) : ℕ) : ℝ) ≤ (n : ℝ) ^ X_no := by
    have h1 : (((L₁ / ((V - 1) * p₄)) * (L₂ / ((V - 1) * p₄)) : ℕ) : ℝ) ≤
        ((L₁ * L₂ : ℕ) : ℝ) / (((V - 1 : ℕ) : ℝ) * (p₄ : ℝ)) ^ 2 := by
      rw [Nat.cast_mul, Nat.cast_mul]
      have ha : ((L₁ / ((V - 1) * p₄) : ℕ) : ℝ) ≤ (L₁ : ℝ) / (((V - 1) * p₄ : ℕ) : ℝ) :=
        Nat.cast_div_le
      have hb : ((L₂ / ((V - 1) * p₄) : ℕ) : ℝ) ≤ (L₂ : ℝ) / (((V - 1) * p₄ : ℕ) : ℝ) :=
        Nat.cast_div_le
      push_cast at ha hb
      exact (mul_le_mul ha hb (by positivity) (by positivity)).trans_eq (by ring)
    have hVp : (1 / 4 : ℝ) * (n : ℝ) ^ (2 * θ₃ / 3 + 2 * θ₄ - 2 * η) ≤
        (((V - 1 : ℕ) : ℝ) * (p₄ : ℝ)) ^ 2 := by
      have hm := mul_le_mul hV1_gt.le hp₄_gt.le (by positivity) (by positivity)
      have hsq := pow_le_pow_left₀ (by positivity) hm 2
      rw [mul_pow, show ((1 / 2 : ℝ) * (n : ℝ) ^ θ₄) ^ 2 =
          (1 / 4 : ℝ) * ((n : ℝ) ^ θ₄) ^ 2 by ring,
        ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_mul hn_pos.le,
        show (n : ℝ) ^ ((θ₃ / 3 - η) * ((2 : ℕ) : ℝ)) *
          ((1 / 4 : ℝ) * (n : ℝ) ^ (θ₄ * ((2 : ℕ) : ℝ))) =
          (1 / 4 : ℝ) * ((n : ℝ) ^ ((θ₃ / 3 - η) * 2) * (n : ℝ) ^ (θ₄ * 2)) by push_cast; ring,
        ← Real.rpow_add hn_pos,
        show (θ₃ / 3 - η) * 2 + θ₄ * 2 = 2 * θ₃ / 3 + 2 * θ₄ - 2 * η by ring] at hsq
      exact hsq
    have h2 : ((L₁ * L₂ : ℕ) : ℝ) / (((V - 1 : ℕ) : ℝ) * (p₄ : ℝ)) ^ 2 ≤
        4 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₄ + 2 * η) := by
      refine (div_le_div₀ (by positivity) hL_le (by positivity) hVp).trans_eq ?_
      rw [show (n : ℝ) ^ (2 * β) / ((1 / 4 : ℝ) * (n : ℝ) ^ (2 * θ₃ / 3 + 2 * θ₄ - 2 * η)) =
        4 * ((n : ℝ) ^ (2 * β) / (n : ℝ) ^ (2 * θ₃ / 3 + 2 * θ₄ - 2 * η)) by ring,
        ← Real.rpow_sub hn_pos]
      congr 2; ring
    have h4lt := mul_lt_mul_of_pos_left h4ab (by norm_num : (0 : ℝ) < 4)
    rw [show 4 * (1 / 4 * (n : ℝ) ^ X_no) = (n : ℝ) ^ X_no by ring] at h4lt
    exact (h1.trans h2).trans h4lt.le
  have hspec_na : ∀ A B_y : ℕ, ∀ d ∈ nonAxisPrimDirs A B_y,
      IsPrimDir d ∧ 1 ≤ d.1 ∧ d.1 ≤ (A : ℤ) ∧ 1 ≤ d.2.natAbs ∧ d.2.natAbs ≤ B_y :=
    fun A B_y d hd ↦ by
    rcases Finset.mem_filter.mp hd with ⟨hprod, hprim⟩
    rcases Finset.mem_product.mp hprod with ⟨hx, hy⟩
    rcases Finset.mem_Icc.mp hx with ⟨hx1, hx2⟩
    refine ⟨hprim, hx1, hx2, ?_, ?_⟩
    · rcases Finset.mem_union.mp hy with hyl | hyr
      · rcases Finset.mem_Icc.mp hyl with ⟨_, hb⟩; omega
      · rcases Finset.mem_Icc.mp hyr with ⟨ha, _⟩; omega
    · rcases Finset.mem_union.mp hy with hyl | hyr
      · rcases Finset.mem_Icc.mp hyl with ⟨ha, hb⟩; omega
      · rcases Finset.mem_Icc.mp hyr with ⟨ha, hb⟩; omega
  constructor
  · by_contra hge; push Not at hge
    have hpos : 0 < ∑ d ∈ D_no4,
        (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
        (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card := by
      have : (0 : ℝ) < ((∑ d ∈ D_no4,
          (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
          (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) :=
        lt_of_lt_of_le (by positivity) hge
      exact_mod_cast this
    have hA1 : 1 ≤ L₁ / ((V - 1) * p₄) := by
      by_contra h0
      have hA0 : L₁ / ((V - 1) * p₄) = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
      have hc0 : D_no4.card = 0 := Nat.eq_zero_of_le_zero
        (((Finset.card_le_card hDno_sub).trans (card_nonAxisPrimDirs_le _ _)).trans_eq
          (by rw [hA0]; simp))
      rw [Finset.card_eq_zero.mp hc0, Finset.sum_empty] at hpos; omega
    have hB1 : 1 ≤ L₂ / ((V - 1) * p₄) := by
      by_contra h0
      have hB0 : L₂ / ((V - 1) * p₄) = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
      have hc0 : D_no4.card = 0 := Nat.eq_zero_of_le_zero
        (((Finset.card_le_card hDno_sub).trans (card_nonAxisPrimDirs_le _ _)).trans_eq
          (by rw [hB0]; simp))
      rw [Finset.card_eq_zero.mp hc0, Finset.sum_empty] at hpos; omega
    obtain ⟨Dstar, W₁, W₂, hDs_sub, hDs_pos, _, _, _, hW₂_le, hdeg, hbuck⟩ :=
      dyadic_direction_bucket (fun d hd ↦ (hcap_no d hd).1) (fun d hd ↦ (hcap_no d hd).2) hpos
    have hDW_ge : (n : ℝ) ^ (θ₁ + θ₂ - 2 * δ) ≤ ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) := by
      by_contra hlt; push Not at hlt
      have hbr : ((∑ d ∈ D_no4,
          (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
          (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) ≤
          4 * ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) * ((Nat.log 2 D₂ + 1 : ℕ) : ℝ) *
            ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) := by exact_mod_cast hbuck
      have hprod := mul_le_mul_of_nonneg_left hlt.le
        (show (0 : ℝ) ≤ 4 * ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) * ((Nat.log 2 D₂ + 1 : ℕ) : ℝ) by
          positivity)
      linarith
    have hDsp := fun d hd ↦ hspec_na _ _ d (hDno_sub (hDs_sub hd))
    have hdiv_no : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ 2 * (n : ℝ) ^ X_no →
        ((scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁)).filter fun p ↦ p ∣ m).card ≤ s₁ :=
      fun m hm hle ↦ hd1 m hm (hle.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le h1n hX_no_le_yes) (by norm_num)))
    have hcodeg := shrunken_box_codeg_le (a₂ := a₂) hP₁_sub hP₁_nd hAB_no hDsp hdiv_no
    have hsum₂ := shrunken_box_sum_deg_le (by omega : 1 ≤ n) hA1 hB1 hP₂_sub hP₂_nd hP₂_le
      hAB_no hDsp (fun d hd ↦ (hdeg d hd).2)
    rcases forward_kst_bound Dstar P₁ (fun d (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2)
      (fun d hd ↦ (hdeg d hd).1) hcodeg with hsmall | hbig
    · have hnat : Dstar.card * W₁ * W₂ ≤ 2 * P₁.card * D₂ := Nat.mul_le_mul hsmall hW₂_le
      have hreal : ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) ≤ 2 * (P₁.card : ℝ) * (D₂ : ℝ) := by
        exact_mod_cast hnat
      linarith
    · have hW1_sq : W₁ ^ 2 ≤ 2 * s₁ * P₁.card := by
        have h1 : Dstar.card ^ 2 * W₁ ^ 2 ≤ Dstar.card ^ 2 * (2 * s₁ * P₁.card) := by
          calc Dstar.card ^ 2 * W₁ ^ 2 = (Dstar.card * W₁) ^ 2 := by ring
            _ ≤ 2 * s₁ * P₁.card * Dstar.card ^ 2 := hbig
            _ = Dstar.card ^ 2 * (2 * s₁ * P₁.card) := by ring
        exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos hDs_pos)
      have hW1_r : (W₁ : ℝ) ≤ Real.sqrt (2 * (s₁ : ℝ)) * (n : ℝ) ^ (θ₁ / 2) := by
        have h1 : (W₁ : ℝ) ≤ Real.sqrt (2 * (s₁ : ℝ) * (n : ℝ) ^ θ₁) := by
          rw [← Real.sqrt_sq (Nat.cast_nonneg W₁)]
          exact Real.sqrt_le_sqrt
            ((by exact_mod_cast hW1_sq : (W₁ : ℝ) ^ 2 ≤ 2 * (s₁ : ℝ) * (P₁.card : ℝ)).trans
              (mul_le_mul_of_nonneg_left hP₁_le (by positivity)))
        rwa [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((n : ℝ) ^ θ₁),
          ← Real.rpow_mul hn_pos.le, show θ₁ * (1 / 2) = θ₁ / 2 by ring] at h1
      have hprod : ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) ≤
          Real.sqrt (2 * (s₁ : ℝ)) * (n : ℝ) ^ (θ₂ + θ₁ / 2) +
            400 * Real.sqrt (2 * (s₁ : ℝ)) * (n : ℝ) ^ (X_no + θ₁ / 2) := by
        rw [show ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) = ((Dstar.card * W₂ : ℕ) : ℝ) * (W₁ : ℝ) by
          push_cast; ring]
        have hm := mul_le_mul hsum₂ hW1_r (by positivity) (by positivity)
        rwa [show ((n : ℝ) ^ θ₂ + 400 * (n : ℝ) ^ X_no) *
            (Real.sqrt (2 * (s₁ : ℝ)) * (n : ℝ) ^ (θ₁ / 2)) =
          Real.sqrt (2 * (s₁ : ℝ)) * ((n : ℝ) ^ θ₂ * (n : ℝ) ^ (θ₁ / 2)) +
            400 * Real.sqrt (2 * (s₁ : ℝ)) * ((n : ℝ) ^ X_no * (n : ℝ) ^ (θ₁ / 2)) by ring,
          ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos] at hm
      have hnn : (0 : ℝ) ≤ Real.sqrt (2 * (s₁ : ℝ)) * (n : ℝ) ^ (θ₂ + θ₁ / 2) := by positivity
      linarith
  · by_contra hge; push Not at hge
    have hpos : 0 < ∑ d ∈ D_yes4,
        (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
        (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card := by
      have : (0 : ℝ) < ((∑ d ∈ D_yes4,
          (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
          (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) :=
        lt_of_lt_of_le (by positivity) hge
      exact_mod_cast this
    obtain ⟨Dstar, W₁, W₂, hDs_sub, hDs_pos, _, _, _, hW₂_le, hdeg, hbuck⟩ :=
      dyadic_direction_bucket (fun d hd ↦ (hcap_yes d hd).1) (fun d hd ↦ (hcap_yes d hd).2) hpos
    have hDW_ge : (n : ℝ) ^ (θ₁ + θ₂ - 2 * δ) ≤ ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) := by
      by_contra hlt; push Not at hlt
      have hbr : ((∑ d ∈ D_yes4,
          (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
          (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) ≤
          4 * ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) * ((Nat.log 2 D₂ + 1 : ℕ) : ℝ) *
            ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) := by exact_mod_cast hbuck
      have hprod := mul_le_mul_of_nonneg_left hlt.le
        (show (0 : ℝ) ≤ 4 * ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) * ((Nat.log 2 D₂ + 1 : ℕ) : ℝ) by
          positivity)
      linarith
    have hDsp := fun d hd ↦ hspec_na _ _ d (hDyes_sub (hDs_sub hd))
    have hcodeg := shrunken_box_codeg_le (a₂ := a₂) hP₁_sub hP₁_nd hAB_yes hDsp hd1
    set p₂_min := ⌊(1 / 2 : ℝ) * (n : ℝ) ^ θ₂⌋₊ + 1
    have hp₂_gt : (1 / 2 : ℝ) * (n : ℝ) ^ θ₂ < (p₂_min : ℝ) := by
      dsimp only [p₂_min]; push_cast; exact Nat.lt_floor_add_one _
    have hsum₂_nat := primDir_p4_sum_deg_le (Nat.succ_pos _) hp₄_pr hp₄_nd hp₄_notP₂ hP₂_pr hP₂_ge
      hP₂_nd (hDs_sub.trans hDyes_sub) (fun d hd ↦ hDyes_p4 d (hDs_sub hd))
      (fun d hd ↦ (hdeg d hd).2)
    have hsum₂ : ((Dstar.card * W₂ : ℕ) : ℝ) ≤
        2 * (n : ℝ) ^ θ₂ + 64 * (n : ℝ) ^ (X_yes - θ₄) := by
      have h1 : ((Dstar.card * W₂ : ℕ) : ℝ) ≤
          (P₂.card : ℝ) * (2 + 8 * (((L₁ / (V - 1)) * (L₂ / (V - 1)) : ℕ) : ℝ) /
            ((p₂_min : ℝ) * (p₄ : ℝ))) := by
        have hnat : ((Dstar.card * W₂ : ℕ) : ℝ) ≤
            (P₂.card : ℝ) *
              (2 + ((8 * ((L₁ / (V - 1)) * (L₂ / (V - 1))) / (p₂_min * p₄) : ℕ) : ℝ)) := by
          exact_mod_cast hsum₂_nat
        have hd : ((8 * ((L₁ / (V - 1)) * (L₂ / (V - 1))) / (p₂_min * p₄) : ℕ) : ℝ) ≤
            8 * (((L₁ / (V - 1)) * (L₂ / (V - 1)) : ℕ) : ℝ) / ((p₂_min : ℝ) * (p₄ : ℝ)) := by
          have := (Nat.cast_div_le :
            ((8 * ((L₁ / (V - 1)) * (L₂ / (V - 1))) / (p₂_min * p₄) : ℕ) : ℝ) ≤
            ((8 * ((L₁ / (V - 1)) * (L₂ / (V - 1))) : ℕ) : ℝ) / ((p₂_min * p₄ : ℕ) : ℝ))
          push_cast at this ⊢; exact this
        exact hnat.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
      have hq : (P₂.card : ℝ) / (p₂_min : ℝ) ≤ 2 :=
        (div_le_iff₀ (lt_trans (by positivity) hp₂_gt)).mpr (by linarith)
      have h8 : (P₂.card : ℝ) * (8 * (((L₁ / (V - 1)) * (L₂ / (V - 1)) : ℕ) : ℝ) /
          ((p₂_min : ℝ) * (p₄ : ℝ))) ≤ 64 * (n : ℝ) ^ (X_yes - θ₄) := by
        have heq : (P₂.card : ℝ) * (8 * (((L₁ / (V - 1)) * (L₂ / (V - 1)) : ℕ) : ℝ) /
            ((p₂_min : ℝ) * (p₄ : ℝ))) =
            8 * ((P₂.card : ℝ) / (p₂_min : ℝ)) *
              ((((L₁ / (V - 1)) * (L₂ / (V - 1)) : ℕ) : ℝ) / (p₄ : ℝ)) := by ring
        rw [heq]
        have hdiv : (((L₁ / (V - 1)) * (L₂ / (V - 1)) : ℕ) : ℝ) / (p₄ : ℝ) ≤
            2 * (n : ℝ) ^ (X_yes - θ₄) := by
          refine (div_le_div₀ (by positivity) hAB_yes (by positivity) hp₄_gt.le).trans_eq ?_
          rw [show (n : ℝ) ^ X_yes / ((1 / 2 : ℝ) * (n : ℝ) ^ θ₄) =
            2 * ((n : ℝ) ^ X_yes / (n : ℝ) ^ θ₄) by ring, ← Real.rpow_sub hn_pos]
        have hm := mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 8)) hdiv
          (by positivity) (by positivity)
        linarith [show (0 : ℝ) ≤ (n : ℝ) ^ (X_yes - θ₄) by positivity]
      linarith [show (P₂.card : ℝ) * (2 + 8 * (((L₁ / (V - 1)) * (L₂ / (V - 1)) : ℕ) : ℝ) /
          ((p₂_min : ℝ) * (p₄ : ℝ))) = 2 * (P₂.card : ℝ) +
          (P₂.card : ℝ) * (8 * (((L₁ / (V - 1)) * (L₂ / (V - 1)) : ℕ) : ℝ) /
            ((p₂_min : ℝ) * (p₄ : ℝ))) by ring]
    rcases forward_kst_bound Dstar P₁ (fun d (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2)
      (fun d hd ↦ (hdeg d hd).1) hcodeg with hsmall | hbig
    · have hnat : Dstar.card * W₁ * W₂ ≤ 2 * P₁.card * D₂ := Nat.mul_le_mul hsmall hW₂_le
      have hreal : ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) ≤ 2 * (P₁.card : ℝ) * (D₂ : ℝ) := by
        exact_mod_cast hnat
      linarith
    · have hW1_sq : W₁ ^ 2 ≤ 2 * s₁ * P₁.card := by
        have h1 : Dstar.card ^ 2 * W₁ ^ 2 ≤ Dstar.card ^ 2 * (2 * s₁ * P₁.card) := by
          calc Dstar.card ^ 2 * W₁ ^ 2 = (Dstar.card * W₁) ^ 2 := by ring
            _ ≤ 2 * s₁ * P₁.card * Dstar.card ^ 2 := hbig
            _ = Dstar.card ^ 2 * (2 * s₁ * P₁.card) := by ring
        exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos hDs_pos)
      have hW1_r : (W₁ : ℝ) ≤ Real.sqrt (2 * (s₁ : ℝ)) * (n : ℝ) ^ (θ₁ / 2) := by
        have h1 : (W₁ : ℝ) ≤ Real.sqrt (2 * (s₁ : ℝ) * (n : ℝ) ^ θ₁) := by
          rw [← Real.sqrt_sq (Nat.cast_nonneg W₁)]
          exact Real.sqrt_le_sqrt
            ((by exact_mod_cast hW1_sq : (W₁ : ℝ) ^ 2 ≤ 2 * (s₁ : ℝ) * (P₁.card : ℝ)).trans
              (mul_le_mul_of_nonneg_left hP₁_le (by positivity)))
        rwa [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((n : ℝ) ^ θ₁),
          ← Real.rpow_mul hn_pos.le, show θ₁ * (1 / 2) = θ₁ / 2 by ring] at h1
      have hprod : ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) ≤
          2 * Real.sqrt (2 * (s₁ : ℝ)) * (n : ℝ) ^ (θ₂ + θ₁ / 2) +
            64 * Real.sqrt (2 * (s₁ : ℝ)) * (n : ℝ) ^ (X_yes - θ₄ + θ₁ / 2) := by
        rw [show ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) = ((Dstar.card * W₂ : ℕ) : ℝ) * (W₁ : ℝ) by
          push_cast; ring]
        have hm := mul_le_mul hsum₂ hW1_r (by positivity) (by positivity)
        rwa [show (2 * (n : ℝ) ^ θ₂ + 64 * (n : ℝ) ^ (X_yes - θ₄)) *
            (Real.sqrt (2 * (s₁ : ℝ)) * (n : ℝ) ^ (θ₁ / 2)) =
          2 * Real.sqrt (2 * (s₁ : ℝ)) * ((n : ℝ) ^ θ₂ * (n : ℝ) ^ (θ₁ / 2)) +
            64 * Real.sqrt (2 * (s₁ : ℝ)) * ((n : ℝ) ^ (X_yes - θ₄) * (n : ℝ) ^ (θ₁ / 2)) by ring,
          ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos] at hm
      linarith

end Papers.rank2_umans_wang_refutation

end
