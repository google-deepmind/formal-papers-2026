module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.rank2_umans_wang_refutation.PrimeBandRosser
public import Papers.rank2_umans_wang_refutation.Rank3PlaneGeometry
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

import Papers.rank2_umans_wang_refutation.Rank2LatticeGeometry
import Papers.rank2_umans_wang_refutation.Rank3BranchBDirAsymptotics
import Papers.rank2_umans_wang_refutation.Rank3BranchSetup
import Papers.rank2_umans_wang_refutation.Rank3DualBoxAsymptotics
import Papers.rank2_umans_wang_refutation.Rank3PotentialDrop
import Papers.rank2_umans_wang_refutation.Rank3ReverseKST
import Papers.rank2_umans_wang_refutation.SuperChebyshevRank2Classification
import Papers.rank2_umans_wang_refutation.TriplePrimeRank2Potential
import Papers.rank2_umans_wang_refutation.UnboundedRankSlicedExtraction
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Closure of Branches B1 and B2 (Heavy Plane + Sub-Chebyshev 2D Slice)

This internal helper module provides the complete asymptotic closure of Branches B1 and B2
of the 4-band nested rank-3 super-Chebyshev refutation:

* `Papers.rank2_umans_wang_refutation.eventually_close_branch_B`: forces any heavy plane
  `(p₄, n_vec, d, T₄)` from `potential_drop_iteration_3d` to be horizontal (Branch B1) and
  closes the resulting `p₄`-filtered 2D slice via `sliced_potential_drop_iteration_subset`,
  `four_way_pair_classification_with_p4`, `primDir_p4_sum_deg_le`, and forward KST (Branch B2).
-/

public section

namespace Papers.rank2_umans_wang_refutation

open scoped BigOperators

/-! ### 4. Complete Asymptotic Closure of Branches B1 and B2 -/

private theorem eventually_B2_asymptotics
    {α β τ θ₁ θ₂ θ₃ θ₄ η η₀ δ_dir C_log γ_cap C_cap : ℝ} {T_max₄ T_max₂ s₃ : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hClog : 0 < C_log) (hT4 : 1 ≤ T_max₄)
    (hη₀_pos : 0 < η₀) (hδ_dir_pos : 0 < δ_dir)
    (hθ₁_pos : 0 < θ₁) (hθ₂_pos : 0 < θ₂) (hθ₃_pos : 0 < θ₃)
    (hθ₄ : α < θ₄) (hθ₁ : θ₄ < θ₁) (hθ₃ : θ₁ < θ₃) (hθ₂ : θ₃ < θ₂)
    (hB1 : β + τ + 3 * α < θ₁ + θ₂ + θ₃)
    (hTmax2_gt : (2 * β + α + 1) / η₀ < (T_max₂ : ℝ))
    (hγ_cap_lt : γ_cap < θ₁ + θ₂) (hγ_cap_nn : 0 ≤ γ_cap) (hCcap_pos : 0 < C_cap)
    (hη_1 : η ≤ θ₃ / 6) (hη₀_eq : η₀ = η / 2)
    (hη_6 : η ≤ (2 * θ₁ + θ₂ + 2 * θ₃ / 3 + θ₄ - α - 2 * β) / 6)
    (hη_7 : η ≤ (θ₁ + 2 * θ₂ + 2 * θ₃ / 3 - α - 2 * β) / 6) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (4 * (n : ℝ) ^ (β + τ) * (2 * (T_max₄ : ℝ) * (C_log * Real.log (n : ℝ)) ^ T_max₄) *
          ((3 / θ₁) * (3 / θ₂) * (3 / θ₃) * (n : ℝ) ^ (3 * α)) <
          ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
          ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)) *
          ((1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ))) ∧
      ((n : ℝ) ^ (2 * β) * ((3 / θ₃) * (n : ℝ) ^ α) * ((n : ℝ) ^ (-η₀)) ^ T_max₂ < 1) ∧
      (2 * (C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap + 1) * (T_max₂ : ℝ) *
          (C_log * Real.log (n : ℝ)) ^ T_max₂ *
          (2 * (T_max₄ : ℝ) * (C_log * Real.log (n : ℝ)) ^ T_max₄) <
          ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
            ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ))) ∧
      (((n : ℝ) ^ (θ₃ / 3 - η) + 2) *
          (16 * (T_max₄ : ℝ) * ((s₃ : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (2 * θ₃ / 3 + η₀)) *
            (C_log * Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 1)) <
          (1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ)) ∧
      (((2 + 32 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₁ - 2 * θ₄ + 2 * η)) *
            ((n : ℝ) ^ θ₁ * ((3 / θ₂) * (n : ℝ) ^ α)) +
          (4 + 64 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₁ - θ₄ + 2 * η)) *
            ((n : ℝ) ^ θ₁ * ((3 / θ₂) * (n : ℝ) ^ α)) +
          (2 + 8 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₂ + 2 * η)) *
            (((3 / θ₁) * (n : ℝ) ^ α) * (n : ℝ) ^ θ₂) +
          2 * (((3 / θ₁) * (n : ℝ) ^ α) * ((3 / θ₂) * (n : ℝ) ^ α)) +
          2 * (n : ℝ) ^ (θ₁ + θ₂ - δ_dir)) *
          (8 * (T_max₄ : ℝ) * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 1)) <
          ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
            ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ))) := by
  have hB1_ev : ∀ᶠ n : ℕ in Filter.atTop,
      4 * (n : ℝ) ^ (β + τ) * (2 * (T_max₄ : ℝ) * (C_log * Real.log (n : ℝ)) ^ T_max₄) *
        ((3 / θ₁) * (3 / θ₂) * (3 / θ₃) * (n : ℝ) ^ (3 * α)) <
        ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
        ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)) *
        ((1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ)) := by
    have hexp : β + τ + 3 * α < θ₁ + θ₂ + θ₃ := hB1
    set C1 : ℝ := 4 * (2 * (T_max₄ : ℝ) * C_log ^ T_max₄) * ((3 / θ₁) * (3 / θ₂) * (3 / θ₃))
    have hlt := eventually_polylog_rpow_lt (T_max₄ + 3) (γ₁ := β + τ + 3 * α)
      (γ₂ := θ₁ + θ₂ + θ₃) (c := 1 / (512 * C1)) (by positivity) hexp
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hlt] with n hn h
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [show ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
        ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)) *
        ((1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ)) =
      (1 / 512) * (n : ℝ) ^ (θ₁ + θ₂ + θ₃) / (Real.log (n : ℝ)) ^ 3 by
        rw [Real.rpow_add hn_pos, Real.rpow_add hn_pos]; ring]
    refine (lt_div_iff₀ (by positivity : 0 < (Real.log (n : ℝ)) ^ 3)).mpr ?_
    have hm := mul_lt_mul_of_pos_left h (show 0 < C1 by positivity)
    have hC1_ne : C1 ≠ 0 := by positivity
    rw [show C1 * (1 / (512 * C1) * (n : ℝ) ^ (θ₁ + θ₂ + θ₃)) =
      (1 / 512) * (n : ℝ) ^ (θ₁ + θ₂ + θ₃) by field_simp [hC1_ne]] at hm
    have heq : 4 * (n : ℝ) ^ (β + τ) * (2 * (T_max₄ : ℝ) * (C_log * Real.log (n : ℝ)) ^ T_max₄) *
        ((3 / θ₁) * (3 / θ₂) * (3 / θ₃) * (n : ℝ) ^ (3 * α)) * (Real.log (n : ℝ)) ^ 3 =
        C1 * ((Real.log (n : ℝ)) ^ (T_max₄ + 3) * (n : ℝ) ^ (β + τ + 3 * α)) := by
      rw [mul_pow, pow_add (Real.log (n : ℝ)), Real.rpow_add hn_pos (β + τ) (3 * α)]
      dsimp only [C1]; ring
    linarith
  have hhalt_ev : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ (2 * β) * ((3 / θ₃) * (n : ℝ) ^ α) * ((n : ℝ) ^ (-η₀)) ^ T_max₂ < 1 := by
    have hexp : 2 * β + α - η₀ * (T_max₂ : ℝ) < 0 := by
      have h2 := (div_lt_iff₀ hη₀_pos).mp hTmax2_gt; linarith
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ),
      eventually_rpow_lt_const_mul_rpow (γ₁ := 2 * β + α - η₀ * (T_max₂ : ℝ)) (γ₂ := 0)
        (c := θ₃ / 3) (by positivity) hexp] with n hn hlt
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-η₀)), ← Real.rpow_mul hn_pos.le,
      show (n : ℝ) ^ (2 * β) * ((3 / θ₃) * (n : ℝ) ^ α) * (n : ℝ) ^ (-η₀ * (T_max₂ : ℝ)) =
        (3 / θ₃) * ((n : ℝ) ^ (2 * β) * (n : ℝ) ^ α * (n : ℝ) ^ (-η₀ * (T_max₂ : ℝ))) by ring,
      ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
      show 2 * β + α + -η₀ * (T_max₂ : ℝ) = 2 * β + α - η₀ * (T_max₂ : ℝ) by ring]
    rw [Real.rpow_zero, mul_one] at hlt
    have := mul_lt_mul_of_pos_left hlt (show (0 : ℝ) < 3 / θ₃ by positivity)
    rwa [show 3 / θ₃ * (θ₃ / 3) = 1 by field_simp] at this
  have hsurv_ev : ∀ᶠ n : ℕ in Filter.atTop,
      2 * (C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap + 1) * (T_max₂ : ℝ) *
          (C_log * Real.log (n : ℝ)) ^ T_max₂ *
          (2 * (T_max₄ : ℝ) * (C_log * Real.log (n : ℝ)) ^ T_max₄) <
        ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
          ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)) := by
    have hTmax2_pos : (0 : ℝ) < (T_max₂ : ℝ) := by
      have : (0 : ℝ) < (2 * β + α + 1) / η₀ := by positivity
      linarith
    set C2 : ℝ := 4 * (C_cap + 1) * (T_max₂ : ℝ) * (T_max₄ : ℝ) * C_log ^ (T_max₂ + T_max₄)
    have hlt := eventually_polylog_rpow_lt (T_max₂ + T_max₄ + 3) (γ₁ := γ_cap) (γ₂ := θ₁ + θ₂)
      (c := 1 / (64 * C2)) (by positivity) hγ_cap_lt
    have hlog1 := tendsto_natCast_atTop_atTop.eventually
      (Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ))
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hlog1, hlt] with n hn hlog1 h
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have h1_le_γ : (1 : ℝ) ≤ (n : ℝ) ^ γ_cap := Real.one_le_rpow h1n hγ_cap_nn
    have ha : C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap + 1 ≤
        (C_cap + 1) * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap := by nlinarith
    rw [show ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
        ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)) =
      (1 / 64) * (n : ℝ) ^ (θ₁ + θ₂) / (Real.log (n : ℝ)) ^ 2 by
        rw [Real.rpow_add hn_pos]; ring]
    refine (lt_div_iff₀ (by positivity : 0 < (Real.log (n : ℝ)) ^ 2)).mpr ?_
    have hL : 2 * (C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap + 1) * (T_max₂ : ℝ) *
        (C_log * Real.log (n : ℝ)) ^ T_max₂ *
        (2 * (T_max₄ : ℝ) * (C_log * Real.log (n : ℝ)) ^ T_max₄) * (Real.log (n : ℝ)) ^ 2 ≤
        C2 * ((Real.log (n : ℝ)) ^ (T_max₂ + T_max₄ + 3) * (n : ℝ) ^ γ_cap) := by
      have hm := mul_le_mul_of_nonneg_right ha (show (0 : ℝ) ≤ 2 * (T_max₂ : ℝ) *
        (C_log * Real.log (n : ℝ)) ^ T_max₂ *
        (2 * (T_max₄ : ℝ) * (C_log * Real.log (n : ℝ)) ^ T_max₄) * (Real.log (n : ℝ)) ^ 2 by
          positivity)
      have heq : ((C_cap + 1) * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap) *
          (2 * (T_max₂ : ℝ) * (C_log * Real.log (n : ℝ)) ^ T_max₂ *
          (2 * (T_max₄ : ℝ) * (C_log * Real.log (n : ℝ)) ^ T_max₄) * (Real.log (n : ℝ)) ^ 2) =
          C2 * ((Real.log (n : ℝ)) ^ (T_max₂ + T_max₄ + 3) * (n : ℝ) ^ γ_cap) := by
        dsimp only [C2]
        rw [mul_pow, mul_pow, pow_add C_log,
          pow_add (Real.log (n : ℝ)) (T_max₂ + T_max₄) 3,
          pow_add (Real.log (n : ℝ)) T_max₂ T_max₄]
        ring
      linarith
    have hm := mul_lt_mul_of_pos_left h (show 0 < C2 by positivity)
    have hC2_ne : C2 ≠ 0 := by positivity
    rw [show C2 * (1 / (64 * C2) * (n : ℝ) ^ (θ₁ + θ₂)) = (1 / 64) * (n : ℝ) ^ (θ₁ + θ₂) by
      field_simp [hC2_ne]] at hm
    linarith
  have hV_ev : ∀ᶠ n : ℕ in Filter.atTop,
      ((n : ℝ) ^ (θ₃ / 3 - η) + 2) *
        (16 * (T_max₄ : ℝ) * ((s₃ : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (2 * θ₃ / 3 + η₀)) *
          (C_log * Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 1)) <
        (1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ) := by
    have hmax_lt : max (θ₃ / 3 - η) 0 + (2 * θ₃ / 3 + η₀) < θ₃ := by
      rcases max_cases (θ₃ / 3 - η) 0 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
    set C3 : ℝ := 48 * (T_max₄ : ℝ) * ((s₃ : ℝ) ^ ((1 : ℝ) / 3) + 1) *
      C_log ^ (T_max₄ + T_max₂ + 1)
    have hlt := eventually_polylog_rpow_lt (T_max₄ + T_max₂ + 2)
      (γ₁ := max (θ₃ / 3 - η) 0 + (2 * θ₃ / 3 + η₀)) (γ₂ := θ₃)
      (c := 1 / (8 * C3)) (by positivity) hmax_lt
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hlt] with n hn h
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hb : (n : ℝ) ^ (θ₃ / 3 - η) + 2 ≤ 3 * (n : ℝ) ^ max (θ₃ / 3 - η) 0 := by
      have ha' := Real.rpow_le_rpow_of_exponent_le h1n (le_max_left (θ₃ / 3 - η) 0)
      have hb' := Real.one_le_rpow h1n (le_max_right (θ₃ / 3 - η) 0)
      linarith
    refine (lt_div_iff₀ hlog_pos).mpr ?_
    have hL : ((n : ℝ) ^ (θ₃ / 3 - η) + 2) *
        (16 * (T_max₄ : ℝ) * ((s₃ : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (2 * θ₃ / 3 + η₀)) *
          (C_log * Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 1)) * Real.log (n : ℝ) ≤
        C3 * ((Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 2) *
          (n : ℝ) ^ (max (θ₃ / 3 - η) 0 + (2 * θ₃ / 3 + η₀))) := by
      have hm := mul_le_mul hb
        (show (s₃ : ℝ) ^ ((1 : ℝ) / 3) ≤ (s₃ : ℝ) ^ ((1 : ℝ) / 3) + 1 by linarith)
        (by positivity) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_right hm (show (0 : ℝ) ≤ 16 * (T_max₄ : ℝ) *
        (n : ℝ) ^ (2 * θ₃ / 3 + η₀) * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 1) *
        Real.log (n : ℝ) by positivity)
      have heq : 3 * (n : ℝ) ^ max (θ₃ / 3 - η) 0 * ((s₃ : ℝ) ^ ((1 : ℝ) / 3) + 1) *
          (16 * (T_max₄ : ℝ) * (n : ℝ) ^ (2 * θ₃ / 3 + η₀) *
          (C_log * Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 1) * Real.log (n : ℝ)) =
          C3 * ((Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 2) *
            (n : ℝ) ^ (max (θ₃ / 3 - η) 0 + (2 * θ₃ / 3 + η₀))) := by
        rw [Real.rpow_add hn_pos (max (θ₃ / 3 - η) 0), mul_pow,
          show (Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 2) =
            (Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 1) * Real.log (n : ℝ) by
              rw [show T_max₄ + T_max₂ + 2 = (T_max₄ + T_max₂ + 1) + 1 by omega, pow_succ]]
        dsimp only [C3]; ring
      linarith
    have hC3_ne : C3 ≠ 0 := by positivity
    have hm := mul_lt_mul_of_pos_left h (show 0 < C3 by positivity)
    rw [show C3 * (1 / (8 * C3) * (n : ℝ) ^ θ₃) = (1 / 8) * (n : ℝ) ^ θ₃ by
      field_simp [hC3_ne]] at hm
    linarith
  have hErr_ev : ∀ᶠ n : ℕ in Filter.atTop,
      ((2 + 32 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₁ - 2 * θ₄ + 2 * η)) *
          ((n : ℝ) ^ θ₁ * ((3 / θ₂) * (n : ℝ) ^ α)) +
        (4 + 64 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₁ - θ₄ + 2 * η)) *
          ((n : ℝ) ^ θ₁ * ((3 / θ₂) * (n : ℝ) ^ α)) +
        (2 + 8 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₂ + 2 * η)) *
          (((3 / θ₁) * (n : ℝ) ^ α) * (n : ℝ) ^ θ₂) +
        2 * (((3 / θ₁) * (n : ℝ) ^ α) * ((3 / θ₂) * (n : ℝ) ^ α)) +
        2 * (n : ℝ) ^ (θ₁ + θ₂ - δ_dir)) *
        (8 * (T_max₄ : ℝ) * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 1)) <
        ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
          ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)) := by
    set γ_e := max (max (max (θ₁ + α) (2 * β - 2 * θ₃ / 3 - θ₁ - 2 * θ₄ + 2 * η + α))
        (max (2 * β - 2 * θ₃ / 3 - θ₁ - θ₄ + 2 * η + α) (θ₂ + α)))
      (max (max (2 * β - 2 * θ₃ / 3 - θ₂ + 2 * η + α) (2 * α)) (θ₁ + θ₂ - δ_dir))
    have hγe_lt : γ_e < θ₁ + θ₂ := by
      simp only [γ_e, max_lt_iff]
      exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
        ⟨⟨by linarith, by linarith⟩, by linarith⟩⟩
    set C_e : ℝ := (6 * (3 / θ₂) + 32 * (3 / θ₂) + 64 * (3 / θ₂) + 10 * (3 / θ₁) +
      2 * (3 / θ₁) * (3 / θ₂) + 2) * (8 * (T_max₄ : ℝ) * C_log ^ (T_max₄ + T_max₂ + 1))
    have hlt := eventually_polylog_rpow_lt (T_max₄ + T_max₂ + 3) (γ₁ := γ_e) (γ₂ := θ₁ + θ₂)
      (c := 1 / (64 * C_e)) (by positivity) hγe_lt
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hlt] with n hn h
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have ha1 : (n : ℝ) ^ (θ₁ + α) ≤ (n : ℝ) ^ γ_e := Real.rpow_le_rpow_of_exponent_le h1n
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
    have ha2 : (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - θ₁ - 2 * θ₄ + 2 * η + α) ≤ (n : ℝ) ^ γ_e :=
      Real.rpow_le_rpow_of_exponent_le h1n
        (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
    have ha3 : (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - θ₁ - θ₄ + 2 * η + α) ≤ (n : ℝ) ^ γ_e :=
      Real.rpow_le_rpow_of_exponent_le h1n
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
    have ha4 : (n : ℝ) ^ (θ₂ + α) ≤ (n : ℝ) ^ γ_e := Real.rpow_le_rpow_of_exponent_le h1n
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
    have ha5 : (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - θ₂ + 2 * η + α) ≤ (n : ℝ) ^ γ_e :=
      Real.rpow_le_rpow_of_exponent_le h1n
        (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
    have ha6 : (n : ℝ) ^ (2 * α) ≤ (n : ℝ) ^ γ_e := Real.rpow_le_rpow_of_exponent_le h1n
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
    have ha7 : (n : ℝ) ^ (θ₁ + θ₂ - δ_dir) ≤ (n : ℝ) ^ γ_e := Real.rpow_le_rpow_of_exponent_le h1n
      (le_trans (le_max_right _ _) (le_max_right _ _))
    have hr1 : (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₁ - 2 * θ₄ + 2 * η) * (n : ℝ) ^ θ₁ *
        (n : ℝ) ^ α = (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - θ₁ - 2 * θ₄ + 2 * η + α) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
    have hr2 : (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₁ - θ₄ + 2 * η) * (n : ℝ) ^ θ₁ *
        (n : ℝ) ^ α = (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - θ₁ - θ₄ + 2 * η + α) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
    have hr3 : (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₂ + 2 * η) * (n : ℝ) ^ α * (n : ℝ) ^ θ₂ =
        (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - θ₂ + 2 * η + α) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
    have hr4 : (n : ℝ) ^ θ₁ * (n : ℝ) ^ α = (n : ℝ) ^ (θ₁ + α) := (Real.rpow_add hn_pos _ _).symm
    have hr5 : (n : ℝ) ^ α * (n : ℝ) ^ θ₂ = (n : ℝ) ^ (θ₂ + α) := by
      rw [← Real.rpow_add hn_pos, add_comm]
    have hr6 : (n : ℝ) ^ α * (n : ℝ) ^ α = (n : ℝ) ^ (2 * α) := by
      rw [← Real.rpow_add hn_pos, two_mul]
    have hsum_le :
        (2 + 32 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₁ - 2 * θ₄ + 2 * η)) *
          ((n : ℝ) ^ θ₁ * ((3 / θ₂) * (n : ℝ) ^ α)) +
        (4 + 64 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₁ - θ₄ + 2 * η)) *
          ((n : ℝ) ^ θ₁ * ((3 / θ₂) * (n : ℝ) ^ α)) +
        (2 + 8 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₂ + 2 * η)) *
          (((3 / θ₁) * (n : ℝ) ^ α) * (n : ℝ) ^ θ₂) +
        2 * (((3 / θ₁) * (n : ℝ) ^ α) * ((3 / θ₂) * (n : ℝ) ^ α)) +
        2 * (n : ℝ) ^ (θ₁ + θ₂ - δ_dir) ≤
        (6 * (3 / θ₂) + 32 * (3 / θ₂) + 64 * (3 / θ₂) + 10 * (3 / θ₁) +
          2 * (3 / θ₁) * (3 / θ₂) + 2) * (n : ℝ) ^ γ_e := by
      have c1 : (0 : ℝ) < 3 / θ₂ := by positivity
      have c2 : (0 : ℝ) < 3 / θ₁ := by positivity
      have e1 : (2 + 32 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₁ - 2 * θ₄ + 2 * η)) *
          ((n : ℝ) ^ θ₁ * ((3 / θ₂) * (n : ℝ) ^ α)) =
          (3 / θ₂) * (2 * ((n : ℝ) ^ θ₁ * (n : ℝ) ^ α) +
            32 * ((n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₁ - 2 * θ₄ + 2 * η) * (n : ℝ) ^ θ₁ *
              (n : ℝ) ^ α)) := by ring
      have e2 : (4 + 64 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₁ - θ₄ + 2 * η)) *
          ((n : ℝ) ^ θ₁ * ((3 / θ₂) * (n : ℝ) ^ α)) =
          (3 / θ₂) * (4 * ((n : ℝ) ^ θ₁ * (n : ℝ) ^ α) +
            64 * ((n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₁ - θ₄ + 2 * η) * (n : ℝ) ^ θ₁ *
              (n : ℝ) ^ α)) := by ring
      have e3 : (2 + 8 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₂ + 2 * η)) *
          (((3 / θ₁) * (n : ℝ) ^ α) * (n : ℝ) ^ θ₂) =
          (3 / θ₁) * (2 * ((n : ℝ) ^ α * (n : ℝ) ^ θ₂) +
            8 * ((n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₂ + 2 * η) * (n : ℝ) ^ α *
              (n : ℝ) ^ θ₂)) := by ring
      have e4 : 2 * (((3 / θ₁) * (n : ℝ) ^ α) * ((3 / θ₂) * (n : ℝ) ^ α)) =
          2 * (3 / θ₁) * (3 / θ₂) * ((n : ℝ) ^ α * (n : ℝ) ^ α) := by ring
      rw [e1, e2, e3, e4, hr1, hr2, hr3, hr4, hr5, hr6]
      have m1 : (3 / θ₂) * (2 * (n : ℝ) ^ (θ₁ + α) +
          32 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - θ₁ - 2 * θ₄ + 2 * η + α)) ≤
          (3 / θ₂) * (34 * (n : ℝ) ^ γ_e) :=
        mul_le_mul_of_nonneg_left (by linarith) c1.le
      have m2 : (3 / θ₂) * (4 * (n : ℝ) ^ (θ₁ + α) +
          64 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - θ₁ - θ₄ + 2 * η + α)) ≤
          (3 / θ₂) * (68 * (n : ℝ) ^ γ_e) :=
        mul_le_mul_of_nonneg_left (by linarith) c1.le
      have m3 : (3 / θ₁) * (2 * (n : ℝ) ^ (θ₂ + α) +
          8 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - θ₂ + 2 * η + α)) ≤
          (3 / θ₁) * (10 * (n : ℝ) ^ γ_e) :=
        mul_le_mul_of_nonneg_left (by linarith) c2.le
      have m4 : 2 * (3 / θ₁) * (3 / θ₂) * (n : ℝ) ^ (2 * α) ≤
          2 * (3 / θ₁) * (3 / θ₂) * (n : ℝ) ^ γ_e :=
        mul_le_mul_of_nonneg_left ha6 (by positivity)
      linarith
    rw [show ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
        ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)) =
      (1 / 64) * (n : ℝ) ^ (θ₁ + θ₂) / (Real.log (n : ℝ)) ^ 2 by
        rw [Real.rpow_add hn_pos]; ring]
    refine (lt_div_iff₀ (by positivity : 0 < (Real.log (n : ℝ)) ^ 2)).mpr ?_
    have hmul := mul_le_mul_of_nonneg_right hsum_le (show (0 : ℝ) ≤
      8 * (T_max₄ : ℝ) * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 1) *
        (Real.log (n : ℝ)) ^ 2 by positivity)
    have hlt2 := mul_lt_mul_of_pos_left h (show 0 < C_e by positivity)
    have hCe_ne : C_e ≠ 0 := by positivity
    rw [show C_e * (1 / (64 * C_e) * (n : ℝ) ^ (θ₁ + θ₂)) = (1 / 64) * (n : ℝ) ^ (θ₁ + θ₂) by
      field_simp [hCe_ne]] at hlt2
    have hrew : (6 * (3 / θ₂) + 32 * (3 / θ₂) + 64 * (3 / θ₂) + 10 * (3 / θ₁) +
        2 * (3 / θ₁) * (3 / θ₂) + 2) * (n : ℝ) ^ γ_e *
        (8 * (T_max₄ : ℝ) * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 1) *
          (Real.log (n : ℝ)) ^ 2) =
        C_e * ((Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 3) * (n : ℝ) ^ γ_e) := by
      rw [mul_pow, show (Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 3) =
        (Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 1) * (Real.log (n : ℝ)) ^ 2 by rw [← pow_add]]
      dsimp only [C_e]; ring
    linarith
  filter_upwards [hB1_ev, hhalt_ev, hsurv_ev, hV_ev, hErr_ev] with n h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

private theorem close_branch_B_sub4
    {α β θ₁ θ₂ θ₃ θ₄ η δ_dir C_log : ℝ} {T_max₄ T_max₂ n L₁ L₂ H D₁ D₂ D₃ D₄ V : ℕ}
    {a₁ a₂ : ℤ} {P₁ P₂ : Finset ℕ} {p₄ : ℕ} {M : Finset (ℕ × ℕ)}
    (hθ₁_pos : 0 < θ₁) (hθ₂_pos : 0 < θ₂) (hClog : 0 < C_log)
    (hn : 4 ≤ n) (hlog1 : 1 ≤ Real.log (n : ℝ))
    (hV2 : 2 ≤ V) (hV1_gt : (n : ℝ) ^ (θ₃ / 3 - η) < ((V - 1 : ℕ) : ℝ))
    (hL12_le : ((L₁ * L₂ : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β))
    (hP₁_sub : P₁ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁))
    (hP₂_sub : P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂))
    (hp₄_pr : Nat.Prime p₄) (hp₄_nd : ¬ (p₄ : ℤ) ∣ a₁)
    (hp₄_notP₂ : p₄ ∉ P₂) (hp₄_gt : (1 / 2 : ℝ) * (n : ℝ) ^ θ₄ < (p₄ : ℝ))
    (hP₂_pr : ∀ p ∈ P₂, Nat.Prime p)
    (hP₁_nd : ∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁) (hP₂_nd : ∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁)
    (hP₁_ge : (1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ) ≤ (P₁.card : ℝ))
    (hP₁_le : (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁)
    (hP₂_ge : (1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ) ≤ (P₂.card : ℝ))
    (hP₂_le : (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂)
    (hcap₁ : ∀ m : ℕ, 0 < m → m ≤ 2 * H → (P₁.filter fun p ↦ p ∣ m).card ≤ D₁)
    (hcap₂ : ∀ m : ℕ, 0 < m → m ≤ 2 * H → (P₂.filter fun p ↦ p ∣ m).card ≤ D₂)
    (hD₁_le : (D₁ : ℝ) ≤ (3 / θ₁) * (n : ℝ) ^ α) (hD₂_le : (D₂ : ℝ) ≤ (3 / θ₂) * (n : ℝ) ^ α)
    (hl1 : ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hl2 : ((Nat.log 2 D₂ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hl3 : ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hl4 : ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hM_lb : P₁.card * P₂.card ≤
      8 * T_max₄ * (Nat.log 2 D₄ + 1) ^ T_max₄ * (Nat.log 2 D₃ + 1) ^ (T_max₂ + 1) * M.card)
    (hErr_n : ((2 + 32 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₁ - 2 * θ₄ + 2 * η)) *
          ((n : ℝ) ^ θ₁ * ((3 / θ₂) * (n : ℝ) ^ α)) +
        (4 + 64 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₁ - θ₄ + 2 * η)) *
          ((n : ℝ) ^ θ₁ * ((3 / θ₂) * (n : ℝ) ^ α)) +
        (2 + 8 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₂ + 2 * η)) *
          (((3 / θ₁) * (n : ℝ) ^ α) * (n : ℝ) ^ θ₂) +
        2 * (((3 / θ₁) * (n : ℝ) ^ α) * ((3 / θ₂) * (n : ℝ) ^ α)) +
        2 * (n : ℝ) ^ (θ₁ + θ₂ - δ_dir)) *
        (8 * (T_max₄ : ℝ) * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 1)) <
        ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
          ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)))
    (hdir_n : ∀ (L₁ L₂ D₁ D₂ V p₄ : ℕ) (a₁ a₂ : ℤ) (P₁ P₂ : Finset ℕ)
      (D_no4 D_yes4 : Finset (ℤ × ℤ)),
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
        (n : ℝ) ^ (θ₁ + θ₂ - δ_dir) ∧
      ((∑ d ∈ D_yes4,
        (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
        (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) <
        (n : ℝ) ^ (θ₁ + θ₂ - δ_dir))
    (hBr4 : M.card ≤
      (2 + 2 * (L₁ / ((V - 1) * (⌊(1 / 2 : ℝ) * (n : ℝ) ^ θ₁⌋₊ + 1) * p₄)) *
          (L₂ / ((V - 1) * (⌊(1 / 2 : ℝ) * (n : ℝ) ^ θ₁⌋₊ + 1) * p₄))) * (P₁.card * D₂) +
      (4 + 8 * ((L₁ / ((V - 1) * (⌊(1 / 2 : ℝ) * (n : ℝ) ^ θ₁⌋₊ + 1))) *
          (L₂ / ((V - 1) * (⌊(1 / 2 : ℝ) * (n : ℝ) ^ θ₁⌋₊ + 1)))) / p₄) * (P₁.card * D₂) +
      (2 + 2 * (L₁ / ((V - 1) * (⌊(1 / 2 : ℝ) * (n : ℝ) ^ θ₂⌋₊ + 1))) *
          (L₂ / ((V - 1) * (⌊(1 / 2 : ℝ) * (n : ℝ) ^ θ₂⌋₊ + 1)))) * (D₁ * P₂.card) +
      2 * (D₁ * D₂) +
      (∑ d ∈ (nonAxisPrimDirs (L₁ / ((V - 1) * p₄)) (L₂ / ((V - 1) * p₄))).filter (fun d ↦
          0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H),
        (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
        (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card) +
      (∑ d ∈ (nonAxisPrimDirs (L₁ / (V - 1)) (L₂ / (V - 1))).filter (fun d ↦
          (p₄ : ℤ) ∣ a₁ * d.1 + a₂ * d.2 ∧
          0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H),
        (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
        (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card)) :
    False := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  set p₁_min := ⌊(1 / 2 : ℝ) * (n : ℝ) ^ θ₁⌋₊ + 1
  set p₂_min := ⌊(1 / 2 : ℝ) * (n : ℝ) ^ θ₂⌋₊ + 1
  have hp₁_min_gt : (1 / 2 : ℝ) * (n : ℝ) ^ θ₁ < (p₁_min : ℝ) := by
    dsimp only [p₁_min]; push_cast; exact Nat.lt_floor_add_one _
  have hp₂_min_gt : (1 / 2 : ℝ) * (n : ℝ) ^ θ₂ < (p₂_min : ℝ) := by
    dsimp only [p₂_min]; push_cast; exact Nat.lt_floor_add_one _
  have hP₂_min : ∀ p ∈ P₂, p₂_min ≤ p := fun p hp ↦
    Nat.succ_le_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hP₂_sub hp)).1).1
  set V₁ := V - 1
  set D_no4 := (nonAxisPrimDirs (L₁ / (V₁ * p₄)) (L₂ / (V₁ * p₄))).filter fun d ↦
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H
  set D_yes4 := (nonAxisPrimDirs (L₁ / V₁) (L₂ / V₁)).filter fun d ↦
    (p₄ : ℤ) ∣ a₁ * d.1 + a₂ * d.2 ∧
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H
  have hcap1_d : ∀ d : ℤ × ℤ, 0 < (a₁ * d.1 + a₂ * d.2).natAbs →
      (a₁ * d.1 + a₂ * d.2).natAbs ≤ H →
      (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₁ := fun d hpos hle ↦ by
    have heq : (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) =
        P₁.filter fun p ↦ p ∣ (a₁ * d.1 + a₂ * d.2).natAbs := by
      ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
    rw [heq]; exact hcap₁ _ hpos (by omega)
  have hcap2_d : ∀ d : ℤ × ℤ, 0 < (a₁ * d.1 + a₂ * d.2).natAbs →
      (a₁ * d.1 + a₂ * d.2).natAbs ≤ H →
      (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₂ := fun d hpos hle ↦ by
    have heq : (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) =
        P₂.filter fun p ↦ p ∣ (a₁ * d.1 + a₂ * d.2).natAbs := by
      ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
    rw [heq]; exact hcap₂ _ hpos (by omega)
  obtain ⟨hno_lt, hyes_lt⟩ := hdir_n L₁ L₂ D₁ D₂ V p₄ a₁ a₂ P₁ P₂ D_no4 D_yes4
    hP₁_sub hP₂_sub hP₁_le hP₂_le hP₁_nd hP₂_nd hP₂_pr hP₂_min
    hp₄_pr hp₄_nd hp₄_notP₂ hp₄_gt hV2 hV1_gt hL12_le hD₂_le hl1 hl2
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (fun d hd ↦ (Finset.mem_filter.mp hd).2.1)
    (fun d hd ↦ ⟨hcap1_d d (Finset.mem_filter.mp hd).2.1 (Finset.mem_filter.mp hd).2.2,
      hcap2_d d (Finset.mem_filter.mp hd).2.1 (Finset.mem_filter.mp hd).2.2⟩)
    (fun d hd ↦ ⟨hcap1_d d (Finset.mem_filter.mp hd).2.2.1 (Finset.mem_filter.mp hd).2.2.2,
      hcap2_d d (Finset.mem_filter.mp hd).2.2.1 (Finset.mem_filter.mp hd).2.2.2⟩)
  clear hdir_n
  have hq_bd : ∀ q : ℕ, ∀ c_q γ_q : ℝ, 0 < c_q → c_q * (n : ℝ) ^ γ_q < (q : ℝ) →
      (((L₁ / q) * (L₂ / q) : ℕ) : ℝ) ≤ (1 / c_q ^ 2) * (n : ℝ) ^ (2 * β - 2 * γ_q) := by
    intro q c_q γ_q hcq hq_gt
    have h1 : (((L₁ / q) * (L₂ / q) : ℕ) : ℝ) ≤ ((L₁ * L₂ : ℕ) : ℝ) / (q : ℝ) ^ 2 := by
      rw [Nat.cast_mul, Nat.cast_mul]
      exact (mul_le_mul Nat.cast_div_le Nat.cast_div_le (by positivity) (by positivity)).trans_eq
        (by ring)
    have hq2 : c_q ^ 2 * (n : ℝ) ^ (2 * γ_q) ≤ (q : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hq_gt.le 2
      rwa [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ γ_q), ← Real.rpow_mul hn_pos.le,
        show γ_q * ((2 : ℕ) : ℝ) = 2 * γ_q by ring] at h
    refine h1.trans ((div_le_div₀ (by positivity) hL12_le (by positivity) hq2).trans_eq ?_)
    rw [show (n : ℝ) ^ (2 * β) / (c_q ^ 2 * (n : ℝ) ^ (2 * γ_q)) =
      (1 / c_q ^ 2) * ((n : ℝ) ^ (2 * β) / (n : ℝ) ^ (2 * γ_q)) by ring,
      ← Real.rpow_sub hn_pos]
  have hq14 : (((L₁ / (V₁ * p₁_min * p₄)) * (L₂ / (V₁ * p₁_min * p₄)) : ℕ) : ℝ) ≤
      16 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₁ - 2 * θ₄ + 2 * η) := by
    have hgt : (1 / 4 : ℝ) * (n : ℝ) ^ (θ₃ / 3 - η + θ₁ + θ₄) < ((V₁ * p₁_min * p₄ : ℕ) : ℝ) := by
      push_cast
      have hm := mul_lt_mul'' (mul_lt_mul'' hV1_gt hp₁_min_gt (by positivity) (by positivity))
        hp₄_gt (by positivity) (by positivity)
      rwa [show (n : ℝ) ^ (θ₃ / 3 - η) * ((1 / 2 : ℝ) * (n : ℝ) ^ θ₁) *
          ((1 / 2 : ℝ) * (n : ℝ) ^ θ₄) =
          (1 / 4 : ℝ) * ((n : ℝ) ^ (θ₃ / 3 - η) * (n : ℝ) ^ θ₁ * (n : ℝ) ^ θ₄) by ring,
        ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos] at hm
    exact (hq_bd _ (1 / 4) _ (by norm_num) hgt).trans_eq (by
      rw [show (1 : ℝ) / (1 / 4 : ℝ) ^ 2 = 16 by norm_num]; congr 2; ring)
  have hq1_4 : ((8 * ((L₁ / (V₁ * p₁_min)) * (L₂ / (V₁ * p₁_min))) / p₄ : ℕ) : ℝ) ≤
      64 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₁ - θ₄ + 2 * η) := by
    have hgt : (1 / 2 : ℝ) * (n : ℝ) ^ (θ₃ / 3 - η + θ₁) < ((V₁ * p₁_min : ℕ) : ℝ) := by
      push_cast
      have hm := mul_lt_mul'' hV1_gt hp₁_min_gt (by positivity) (by positivity)
      rwa [show (n : ℝ) ^ (θ₃ / 3 - η) * ((1 / 2 : ℝ) * (n : ℝ) ^ θ₁) =
        (1 / 2 : ℝ) * ((n : ℝ) ^ (θ₃ / 3 - η) * (n : ℝ) ^ θ₁) by ring,
        ← Real.rpow_add hn_pos] at hm
    have hq1 := (hq_bd _ (1 / 2) _ (by norm_num) hgt).trans_eq (by
      rw [show (1 : ℝ) / (1 / 2 : ℝ) ^ 2 = 4 by norm_num])
    have hdiv : ((8 * ((L₁ / (V₁ * p₁_min)) * (L₂ / (V₁ * p₁_min))) / p₄ : ℕ) : ℝ) ≤
        8 * (((L₁ / (V₁ * p₁_min)) * (L₂ / (V₁ * p₁_min)) : ℕ) : ℝ) / (p₄ : ℝ) := by
      have := (Nat.cast_div_le :
        ((8 * ((L₁ / (V₁ * p₁_min)) * (L₂ / (V₁ * p₁_min))) / p₄ : ℕ) : ℝ) ≤
        ((8 * ((L₁ / (V₁ * p₁_min)) * (L₂ / (V₁ * p₁_min))) : ℕ) : ℝ) / (p₄ : ℝ))
      push_cast at this ⊢; exact this
    refine hdiv.trans ((div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hq1 (by norm_num)) (by positivity) hp₄_gt.le).trans_eq ?_)
    rw [show 8 * (4 * (n : ℝ) ^ (2 * β - 2 * (θ₃ / 3 - η + θ₁))) / ((1 / 2 : ℝ) * (n : ℝ) ^ θ₄) =
      64 * ((n : ℝ) ^ (2 * β - 2 * (θ₃ / 3 - η + θ₁)) / (n : ℝ) ^ θ₄) by ring,
      ← Real.rpow_sub hn_pos]
    congr 2; ring
  have hq2 : (((L₁ / (V₁ * p₂_min)) * (L₂ / (V₁ * p₂_min)) : ℕ) : ℝ) ≤
      4 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₂ + 2 * η) := by
    have hgt : (1 / 2 : ℝ) * (n : ℝ) ^ (θ₃ / 3 - η + θ₂) < ((V₁ * p₂_min : ℕ) : ℝ) := by
      push_cast
      have hm := mul_lt_mul'' hV1_gt hp₂_min_gt (by positivity) (by positivity)
      rwa [show (n : ℝ) ^ (θ₃ / 3 - η) * ((1 / 2 : ℝ) * (n : ℝ) ^ θ₂) =
        (1 / 2 : ℝ) * ((n : ℝ) ^ (θ₃ / 3 - η) * (n : ℝ) ^ θ₂) by ring,
        ← Real.rpow_add hn_pos] at hm
    exact (hq_bd _ (1 / 2) _ (by norm_num) hgt).trans_eq (by
      rw [show (1 : ℝ) / (1 / 2 : ℝ) ^ 2 = 4 by norm_num]; congr 2; ring)
  have hM_real : (M.card : ℝ) ≤
      (2 + 32 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₁ - 2 * θ₄ + 2 * η)) *
        ((n : ℝ) ^ θ₁ * ((3 / θ₂) * (n : ℝ) ^ α)) +
      (4 + 64 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₁ - θ₄ + 2 * η)) *
        ((n : ℝ) ^ θ₁ * ((3 / θ₂) * (n : ℝ) ^ α)) +
      (2 + 8 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₂ + 2 * η)) *
        (((3 / θ₁) * (n : ℝ) ^ α) * (n : ℝ) ^ θ₂) +
      2 * (((3 / θ₁) * (n : ℝ) ^ α) * ((3 / θ₂) * (n : ℝ) ^ α)) +
      2 * (n : ℝ) ^ (θ₁ + θ₂ - δ_dir) := by
    have hBr4_r : (M.card : ℝ) ≤
        (2 + 2 * (((L₁ / (V₁ * p₁_min * p₄)) * (L₂ / (V₁ * p₁_min * p₄)) : ℕ) : ℝ)) *
          ((P₁.card : ℝ) * (D₂ : ℝ)) +
        (4 + ((8 * ((L₁ / (V₁ * p₁_min)) * (L₂ / (V₁ * p₁_min))) / p₄ : ℕ) : ℝ)) *
          ((P₁.card : ℝ) * (D₂ : ℝ)) +
        (2 + 2 * (((L₁ / (V₁ * p₂_min)) * (L₂ / (V₁ * p₂_min)) : ℕ) : ℝ)) *
          ((D₁ : ℝ) * (P₂.card : ℝ)) +
        2 * ((D₁ : ℝ) * (D₂ : ℝ)) +
        ((∑ d ∈ D_no4,
          (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
          (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) +
        ((∑ d ∈ D_yes4,
          (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
          (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) := by
      have h := (Nat.cast_le (α := ℝ)).mpr hBr4
      push_cast at h ⊢; linarith
    have h1 : (2 + 2 * (((L₁ / (V₁ * p₁_min * p₄)) * (L₂ / (V₁ * p₁_min * p₄)) : ℕ) : ℝ)) *
        ((P₁.card : ℝ) * (D₂ : ℝ)) ≤
        (2 + 32 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₁ - 2 * θ₄ + 2 * η)) *
        ((n : ℝ) ^ θ₁ * ((3 / θ₂) * (n : ℝ) ^ α)) := by
      have ha : 2 + 2 * (((L₁ / (V₁ * p₁_min * p₄)) * (L₂ / (V₁ * p₁_min * p₄)) : ℕ) : ℝ) ≤
          2 + 32 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₁ - 2 * θ₄ + 2 * η) := by linarith
      have hb : (P₁.card : ℝ) * (D₂ : ℝ) ≤ (n : ℝ) ^ θ₁ * ((3 / θ₂) * (n : ℝ) ^ α) :=
        mul_le_mul hP₁_le hD₂_le (Nat.cast_nonneg _) (by positivity)
      exact mul_le_mul ha hb (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
    have h2 : (4 + ((8 * ((L₁ / (V₁ * p₁_min)) * (L₂ / (V₁ * p₁_min))) / p₄ : ℕ) : ℝ)) *
        ((P₁.card : ℝ) * (D₂ : ℝ)) ≤
        (4 + 64 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₁ - θ₄ + 2 * η)) *
        ((n : ℝ) ^ θ₁ * ((3 / θ₂) * (n : ℝ) ^ α)) := by
      have ha : 4 + ((8 * ((L₁ / (V₁ * p₁_min)) * (L₂ / (V₁ * p₁_min))) / p₄ : ℕ) : ℝ) ≤
          4 + 64 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₁ - θ₄ + 2 * η) := by linarith
      have hb : (P₁.card : ℝ) * (D₂ : ℝ) ≤ (n : ℝ) ^ θ₁ * ((3 / θ₂) * (n : ℝ) ^ α) :=
        mul_le_mul hP₁_le hD₂_le (Nat.cast_nonneg _) (by positivity)
      exact mul_le_mul ha hb (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
    have h3 : (2 + 2 * (((L₁ / (V₁ * p₂_min)) * (L₂ / (V₁ * p₂_min)) : ℕ) : ℝ)) *
        ((D₁ : ℝ) * (P₂.card : ℝ)) ≤
        (2 + 8 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₂ + 2 * η)) *
        (((3 / θ₁) * (n : ℝ) ^ α) * (n : ℝ) ^ θ₂) := by
      have ha : 2 + 2 * (((L₁ / (V₁ * p₂_min)) * (L₂ / (V₁ * p₂_min)) : ℕ) : ℝ) ≤
          2 + 8 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₂ + 2 * η) := by linarith
      have hb : (D₁ : ℝ) * (P₂.card : ℝ) ≤ ((3 / θ₁) * (n : ℝ) ^ α) * (n : ℝ) ^ θ₂ :=
        mul_le_mul hD₁_le hP₂_le (Nat.cast_nonneg _) (by positivity)
      exact mul_le_mul ha hb (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
    have h4 : 2 * ((D₁ : ℝ) * (D₂ : ℝ)) ≤
        2 * (((3 / θ₁) * (n : ℝ) ^ α) * ((3 / θ₂) * (n : ℝ) ^ α)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hD₁_le hD₂_le (Nat.cast_nonneg _) (by positivity))
        (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hK43 : ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ^ T_max₄ *
      ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ^ (T_max₂ + 1) ≤
      (C_log * Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 1) := by
    have hm := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hl4 T_max₄)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hl3 (T_max₂ + 1)) (by positivity) (by positivity)
    rwa [← pow_add, show T_max₄ + (T_max₂ + 1) = T_max₄ + T_max₂ + 1 by ring] at hm
  have hP12_ge := mul_le_mul hP₁_ge hP₂_ge (by positivity) (by positivity)
  have hM_lb_r : (P₁.card : ℝ) * (P₂.card : ℝ) ≤
      (M.card : ℝ) * (8 * (T_max₄ : ℝ) * (((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ^ T_max₄ *
        ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ^ (T_max₂ + 1))) := by
    have h : (P₁.card : ℝ) * (P₂.card : ℝ) ≤
        8 * (T_max₄ : ℝ) * ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ^ T_max₄ *
          ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ^ (T_max₂ + 1) * (M.card : ℝ) := by exact_mod_cast hM_lb
    linarith
  have hprod := mul_le_mul hM_real (mul_le_mul_of_nonneg_left hK43 (by positivity :
    (0 : ℝ) ≤ 8 * (T_max₄ : ℝ))) (by positivity) (by positivity)
  linarith



private theorem close_branch_B_four_way
    {α β θ₁ θ₂ θ₃ θ₄ η δ_dir C_log : ℝ} {T_max₄ T_max₂ n L₁ L₂ L₃ H D₁ D₂ D₃ D₄ V : ℕ}
    {c c' a₁ a₂ a₃ : ℤ} {P₁ P₂ : Finset ℕ} {p₄ : ℕ} {M : Finset (ℕ × ℕ)}
    (hθ₁_pos : 0 < θ₁) (hθ₂_pos : 0 < θ₂) (hClog : 0 < C_log) (hsum : θ₁ + θ₂ + θ₃ + θ₄ = 1)
    (hn : 4 ≤ n) (hlog1 : 1 ≤ Real.log (n : ℝ))
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hV2 : 2 ≤ V)
    (hV1_gt : (n : ℝ) ^ (θ₃ / 3 - η) < ((V - 1 : ℕ) : ℝ))
    (hL₁_le : (L₁ : ℝ) ≤ (n : ℝ) ^ β) (hL₂_le : (L₂ : ℝ) ≤ (n : ℝ) ^ β)
    (hL12_le : ((L₁ * L₂ : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β))
    (hL123_le : ((L₁ * L₂ * L₃ : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β))
    (hIm_ge : (1 / 12 : ℝ) * (n : ℝ) ^ (1 - α) ≤
      (((box3 L₁ L₂ L₃).image fun u ↦
        c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)).card : ℝ))
    (hP₁_sub : P₁ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁))
    (hP₂_sub : P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂))
    (hdisj12 : Disjoint P₁ P₂) (hp₄_pr : Nat.Prime p₄) (hp₄_nd : ¬ (p₄ : ℤ) ∣ a₁)
    (hp₄_notP₁ : p₄ ∉ P₁) (hp₄_notP₂ : p₄ ∉ P₂) (hp₄_gt : (1 / 2 : ℝ) * (n : ℝ) ^ θ₄ < (p₄ : ℝ))
    (hP₁_pr : ∀ p ∈ P₁, Nat.Prime p) (hP₂_pr : ∀ p ∈ P₂, Nat.Prime p)
    (hP₁_nd : ∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁) (hP₂_nd : ∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁)
    (hP₁_ge : (1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ) ≤ (P₁.card : ℝ))
    (hP₁_le : (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁)
    (hP₂_ge : (1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ) ≤ (P₂.card : ℝ))
    (hP₂_le : (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂)
    (hB₂_val : ∀ u ∈ Finset.range L₁ ×ˢ Finset.range L₂,
      0 < c' + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ∧ c' + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ≤ H)
    (hcap₁ : ∀ m : ℕ, 0 < m → m ≤ 2 * H → (P₁.filter fun p ↦ p ∣ m).card ≤ D₁)
    (hcap₂ : ∀ m : ℕ, 0 < m → m ≤ 2 * H → (P₂.filter fun p ↦ p ∣ m).card ≤ D₂)
    (hD₁_le : (D₁ : ℝ) ≤ (3 / θ₁) * (n : ℝ) ^ α) (hD₂_le : (D₂ : ℝ) ≤ (3 / θ₂) * (n : ℝ) ^ α)
    (hl1 : ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hl2 : ((Nat.log 2 D₂ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hl3 : ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hl4 : ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hM_sub : M ⊆ P₁ ×ˢ P₂)
    (hM_sol : ∀ pq ∈ M, V ≤ ((Finset.range L₁ ×ˢ Finset.range L₂).filter fun u ↦
      (p₄ : ℤ) ∣ c' + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ∧
      (pq.1 : ℤ) ∣ c' + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ∧
      (pq.2 : ℤ) ∣ c' + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).card)
    (hM_lb : P₁.card * P₂.card ≤
      8 * T_max₄ * (Nat.log 2 D₄ + 1) ^ T_max₄ * (Nat.log 2 D₃ + 1) ^ (T_max₂ + 1) * M.card)
    (hPack_n : (n : ℝ) ^ (2 * β) < (1 / 32) * (n : ℝ) ^ (1 - 2 * θ₃ / 3 - η))
    (hKer_n : (n : ℝ) ^ (2 * β) < (1 / 36) * (n : ℝ) ^ (1 - α + θ₃ / 3 - η))
    (hStep_n : (n : ℝ) ^ β < (1 / 4) * (n : ℝ) ^ (θ₁ + θ₂ + θ₃ / 3 - η))
    (hErr_n : ((2 + 32 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₁ - 2 * θ₄ + 2 * η)) *
          ((n : ℝ) ^ θ₁ * ((3 / θ₂) * (n : ℝ) ^ α)) +
        (4 + 64 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₁ - θ₄ + 2 * η)) *
          ((n : ℝ) ^ θ₁ * ((3 / θ₂) * (n : ℝ) ^ α)) +
        (2 + 8 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 - 2 * θ₂ + 2 * η)) *
          (((3 / θ₁) * (n : ℝ) ^ α) * (n : ℝ) ^ θ₂) +
        2 * (((3 / θ₁) * (n : ℝ) ^ α) * ((3 / θ₂) * (n : ℝ) ^ α)) +
        2 * (n : ℝ) ^ (θ₁ + θ₂ - δ_dir)) *
        (8 * (T_max₄ : ℝ) * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 1)) <
        ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
          ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)))
    (hdir_n : ∀ (L₁ L₂ D₁ D₂ V p₄ : ℕ) (a₁ a₂ : ℤ) (P₁ P₂ : Finset ℕ)
      (D_no4 D_yes4 : Finset (ℤ × ℤ)),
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
        (n : ℝ) ^ (θ₁ + θ₂ - δ_dir) ∧
      ((∑ d ∈ D_yes4,
        (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
        (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) <
        (n : ℝ) ^ (θ₁ + θ₂ - δ_dir)) :
    False := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  let f : ℕ × ℕ × ℕ → ℤ := fun u ↦ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)
  set p₁_min := ⌊(1 / 2 : ℝ) * (n : ℝ) ^ θ₁⌋₊ + 1
  set p₂_min := ⌊(1 / 2 : ℝ) * (n : ℝ) ^ θ₂⌋₊ + 1
  have hp₁_min_gt : (1 / 2 : ℝ) * (n : ℝ) ^ θ₁ < (p₁_min : ℝ) := by
    dsimp only [p₁_min]; push_cast; exact Nat.lt_floor_add_one _
  have hp₂_min_gt : (1 / 2 : ℝ) * (n : ℝ) ^ θ₂ < (p₂_min : ℝ) := by
    dsimp only [p₂_min]; push_cast; exact Nat.lt_floor_add_one _
  have hP₁_min : ∀ p ∈ P₁, p₁_min ≤ p := fun p hp ↦
    Nat.succ_le_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hP₁_sub hp)).1).1
  have hP₂_min : ∀ p ∈ P₂, p₂_min ≤ p := fun p hp ↦
    Nat.succ_le_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hP₂_sub hp)).1).1
  -- Step 3: Apply `four_way_pair_classification_with_p4` to M on B₂!
  have h4way := four_way_pair_classification_with_p4 hL₁ hL₂ hV2 (Nat.succ_pos _) (Nat.succ_pos _)
    hp₄_pr hp₄_nd hp₄_notP₁ hp₄_notP₂ hdisj12 hP₁_pr hP₂_pr hP₁_min hP₂_min
    hP₁_nd hP₂_nd hB₂_val (fun m hm0 hmH ↦ hcap₁ m hm0 (by omega))
    (fun m hm0 hmH ↦ hcap₂ m hm0 (by omega)) hM_sub hM_sol
  dsimp only at h4way
  rcases h4way with hBr1 | hBr2 | hBr3 | hBr4
  · -- Subbranch 1: non-collinear packing V * (p₁_min * p₂_min * p₄) ≤ 4 * (L₁ * L₂)
    have h1 : ((V - 1 : ℕ) : ℝ) * ((p₁_min : ℝ) * (p₂_min : ℝ) * (p₄ : ℝ)) ≤
        4 * ((L₁ * L₂ : ℕ) : ℝ) := by
      have hVle : V - 1 ≤ V := Nat.sub_le V 1
      have hnat : (V - 1) * (p₁_min * p₂_min * p₄) ≤ 4 * (L₁ * L₂) :=
        (Nat.mul_le_mul_right _ hVle).trans hBr1
      exact_mod_cast hnat
    have hLHS : (1 / 8 : ℝ) * (n : ℝ) ^ (1 - 2 * θ₃ / 3 - η) <
        ((V - 1 : ℕ) : ℝ) * ((p₁_min : ℝ) * (p₂_min : ℝ) * (p₄ : ℝ)) := by
      have hm := mul_lt_mul'' hV1_gt (mul_lt_mul'' (mul_lt_mul'' hp₁_min_gt hp₂_min_gt
        (by positivity) (by positivity)) hp₄_gt (by positivity) (by positivity))
        (by positivity) (by positivity)
      rwa [show (n : ℝ) ^ (θ₃ / 3 - η) *
          ((1 / 2 : ℝ) * (n : ℝ) ^ θ₁ * ((1 / 2 : ℝ) * (n : ℝ) ^ θ₂) *
            ((1 / 2 : ℝ) * (n : ℝ) ^ θ₄)) =
          (1 / 8 : ℝ) * ((n : ℝ) ^ (θ₃ / 3 - η) * (n : ℝ) ^ θ₁ * (n : ℝ) ^ θ₂ * (n : ℝ) ^ θ₄) by
            ring,
        ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
        show θ₃ / 3 - η + θ₁ + θ₂ + θ₄ = 1 - 2 * θ₃ / 3 - η by linarith] at hm
    have hlt := mul_lt_mul_of_pos_left hPack_n (by norm_num : (0 : ℝ) < 4)
    rw [show 4 * (1 / 32 * (n : ℝ) ^ (1 - 2 * θ₃ / 3 - η)) =
      (1 / 8) * (n : ℝ) ^ (1 - 2 * θ₃ / 3 - η) by ring] at hlt
    linarith
  · -- Subbranch 2: 2D kernel direction lifts to 3D kernel (d.1, d.2, 0), collapsing Im(f)
    rcases hBr2 with ⟨dk, hprim_d, hdk1, hdk2, hker_eq⟩
    have hw_ne : (dk.1, dk.2, (0 : ℤ)) ≠ (0, 0, 0) := fun h0 ↦ by
      have e1 : dk.1 = 0 := congrArg Prod.fst h0
      have e2 : dk.2 = 0 := congrArg (fun p ↦ p.2.1) h0
      rcases hprim_d.2 with h | ⟨_, h⟩ <;> omega
    have hdot0 : dot3 (a₁, a₂, a₃) (dk.1, dk.2, (0 : ℤ)) = 0 := by
      unfold dot3; dsimp only; linarith
    have him := card_image_3d_le_of_kernel_vec (L₁ := L₁) (L₂ := L₂) (L₃ := L₃) (c₀ := c)
      hw_ne hdot0
    have hIm_mul : ((box3 L₁ L₂ L₃).image f).card * (V - 1) ≤ 3 * (L₁ * L₂ * L₃) := by
      have h1 : (dk.1.natAbs * L₂ * L₃ + L₁ * dk.2.natAbs * L₃ + L₁ * L₂ * (0 : ℤ).natAbs) *
          (V - 1) ≤ 3 * (L₁ * L₂ * L₃) := by
        have ha : (V - 1) * dk.1.natAbs * (L₂ * L₃) ≤ L₁ * (L₂ * L₃) :=
          Nat.mul_le_mul_right _ hdk1.le
        have hb : (V - 1) * dk.2.natAbs * (L₁ * L₃) ≤ L₂ * (L₁ * L₃) :=
          Nat.mul_le_mul_right _ hdk2.le
        simp only [Int.natAbs_zero, mul_zero, add_zero]
        nlinarith
      exact (Nat.mul_le_mul_right (V - 1) him).trans h1
    have hIm_r : (((box3 L₁ L₂ L₃).image f).card : ℝ) * ((V - 1 : ℕ) : ℝ) ≤
        3 * (n : ℝ) ^ (2 * β) :=
      (by exact_mod_cast hIm_mul : (((box3 L₁ L₂ L₃).image f).card : ℝ) * ((V - 1 : ℕ) : ℝ) ≤
        3 * ((L₁ * L₂ * L₃ : ℕ) : ℝ)).trans
        (mul_le_mul_of_nonneg_left hL123_le (by norm_num))
    have hLHS : (1 / 12 : ℝ) * (n : ℝ) ^ (1 - α + θ₃ / 3 - η) <
        (((box3 L₁ L₂ L₃).image f).card : ℝ) * ((V - 1 : ℕ) : ℝ) := by
      have hm := mul_lt_mul_of_pos_left hV1_gt (show (0 : ℝ) < (1 / 12 : ℝ) * (n : ℝ) ^ (1 - α) by
        positivity)
      have hm2 := lt_of_lt_of_le hm (mul_le_mul_of_nonneg_right hIm_ge (by positivity))
      rwa [show (1 / 12 : ℝ) * (n : ℝ) ^ (1 - α) * (n : ℝ) ^ (θ₃ / 3 - η) =
        (1 / 12 : ℝ) * ((n : ℝ) ^ (1 - α) * (n : ℝ) ^ (θ₃ / 3 - η)) by ring,
        ← Real.rpow_add hn_pos,
        show (1 - α) + (θ₃ / 3 - η) = 1 - α + θ₃ / 3 - η by ring] at hm2
    have hlt := mul_lt_mul_of_pos_left hKer_n (by norm_num : (0 : ℝ) < 3)
    rw [show 3 * (1 / 36 * (n : ℝ) ^ (1 - α + θ₃ / 3 - η)) =
      (1 / 12) * (n : ℝ) ^ (1 - α + θ₃ / 3 - η) by ring] at hlt
    linarith
  · -- Subbranch 3: large step (V - 1) * (p₁_min * p₂_min) < max L₁ L₂
    have h1 : ((V - 1 : ℕ) : ℝ) * ((p₁_min : ℝ) * (p₂_min : ℝ)) < ((max L₁ L₂ : ℕ) : ℝ) := by
      exact_mod_cast hBr3
    have hLHS : (1 / 4 : ℝ) * (n : ℝ) ^ (θ₁ + θ₂ + θ₃ / 3 - η) <
        ((V - 1 : ℕ) : ℝ) * ((p₁_min : ℝ) * (p₂_min : ℝ)) := by
      have hm := mul_lt_mul'' hV1_gt
        (mul_lt_mul'' hp₁_min_gt hp₂_min_gt (by positivity) (by positivity))
        (by positivity) (by positivity)
      rwa [show (n : ℝ) ^ (θ₃ / 3 - η) *
          ((1 / 2 : ℝ) * (n : ℝ) ^ θ₁ * ((1 / 2 : ℝ) * (n : ℝ) ^ θ₂)) =
        (1 / 4 : ℝ) * ((n : ℝ) ^ (θ₃ / 3 - η) * (n : ℝ) ^ θ₁ * (n : ℝ) ^ θ₂) by ring,
        ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
        show θ₃ / 3 - η + θ₁ + θ₂ = θ₁ + θ₂ + θ₃ / 3 - η by ring] at hm
    have hRHS : ((max L₁ L₂ : ℕ) : ℝ) ≤ (n : ℝ) ^ β := by
      rw [Nat.cast_max]; exact max_le hL₁_le hL₂_le
    linarith
  · exact close_branch_B_sub4 hθ₁_pos hθ₂_pos hClog hn hlog1 hV2 hV1_gt hL12_le hP₁_sub hP₂_sub
      hp₄_pr hp₄_nd hp₄_notP₂ hp₄_gt hP₂_pr hP₁_nd hP₂_nd hP₁_ge hP₁_le hP₂_ge hP₂_le
      hcap₁ hcap₂ hD₁_le hD₂_le hl1 hl2 hl3 hl4 hM_lb hErr_n hdir_n hBr4

private theorem branch_B_force_horizontal
    {α β τ θ₁ θ₂ θ₃ C_log : ℝ} {T_max₄ n L₁ L₂ L₃ H D₁ D₂ D₃ D₄ : ℕ}
    {c a₁ a₂ a₃ : ℤ} {P₁ P₂ P₃ : Finset ℕ} {p₄ : ℕ} {n_vec : ℤ × ℤ × ℤ} {d : ℤ}
    {T₄ : Finset (ℕ × ℕ × ℕ)}
    (hβ : 0 < β) (hτ : 0 ≤ τ) (hClog : 0 < C_log)
    (hθ₁_pos : 0 < θ₁) (hθ₂_pos : 0 < θ₂) (_hθ₃_pos : 0 < θ₃)
    (hn : 4 ≤ n) (hlog1 : 1 ≤ Real.log (n : ℝ))
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hL₃ : 1 ≤ L₃)
    (hL₁_le : (L₁ : ℝ) ≤ (n : ℝ) ^ β) (hL₂_le : (L₂ : ℝ) ≤ (n : ℝ) ^ β)
    (hL₃_le : (L₃ : ℝ) ≤ (n : ℝ) ^ τ)
    (hP₁_ge : (1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ) ≤ (P₁.card : ℝ))
    (hP₂_ge : (1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ) ≤ (P₂.card : ℝ))
    (hP₃_ge : (1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ) ≤ (P₃.card : ℝ))
    (hB_val : ∀ u ∈ box3 L₁ L₂ L₃,
      0 < c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
        c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ≤ H)
    (hcap₁ : ∀ m : ℕ, 0 < m → m ≤ 2 * H → (P₁.filter fun p ↦ p ∣ m).card ≤ D₁)
    (hcap₂ : ∀ m : ℕ, 0 < m → m ≤ 2 * H → (P₂.filter fun p ↦ p ∣ m).card ≤ D₂)
    (hcap₃ : ∀ m : ℕ, 0 < m → m ≤ 2 * H → (P₃.filter fun p ↦ p ∣ m).card ≤ D₃)
    (hD₁_le : (D₁ : ℝ) ≤ (3 / θ₁) * (n : ℝ) ^ α)
    (hD₂_le : (D₂ : ℝ) ≤ (3 / θ₂) * (n : ℝ) ^ α)
    (hD₃_le : (D₃ : ℝ) ≤ (3 / θ₃) * (n : ℝ) ^ α)
    (hl4 : ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hprim_n : IsPrimVec3 n_vec) (hT₄_sub : T₄ ⊆ P₁ ×ˢ (P₂ ×ˢ P₃))
    (hT₄_cov : ∀ e ∈ T₄, ∃ u ∈ (box3 L₁ L₂ L₃).filter fun w ↦
        onPlane3 n_vec d w ∧
          (p₄ : ℤ) ∣ c + a₁ * (w.1 : ℤ) + a₂ * (w.2.1 : ℤ) + a₃ * (w.2.2 : ℤ),
      (e.1 : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
      (e.2.1 : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
      (e.2.2 : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ))
    (hT₄_lb : P₁.card * P₂.card * P₃.card ≤ 2 * T_max₄ * (Nat.log 2 D₄ + 1) ^ T_max₄ * T₄.card)
    (hB1_n : 4 * (n : ℝ) ^ (β + τ) * (2 * (T_max₄ : ℝ) * (C_log * Real.log (n : ℝ)) ^ T_max₄) *
        ((3 / θ₁) * (3 / θ₂) * (3 / θ₃) * (n : ℝ) ^ (3 * α)) <
        ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
        ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)) *
        ((1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ))) :
    n_vec = (0, 0, 1) ∧ ∃ z₀ : ℕ, z₀ < L₃ ∧ (z₀ : ℤ) = d := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  let f : ℕ × ℕ × ℕ → ℤ := fun u ↦ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)
  set S₄ := (box3 L₁ L₂ L₃).filter fun w ↦ onPlane3 n_vec d w ∧ (p₄ : ℤ) ∣ f w
  -- Step 1 (Branch B1): Force horizontal plane n_vec = (0, 0, 1) and d = z₀ < L₃.
  have hT₄_le_S₄ : T₄.card ≤ S₄.card * (D₁ * D₂ * D₃) := by
    have hsub : T₄ ⊆ S₄.biUnion fun u ↦
        (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u) ×ˢ
        ((P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u) ×ˢ
          (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u)) := fun e he ↦ by
      rcases Finset.mem_product.mp (hT₄_sub he) with ⟨hp1, hp23⟩
      rcases Finset.mem_product.mp hp23 with ⟨hp2, hp3⟩
      obtain ⟨u, huS, h1, h2, h3⟩ := hT₄_cov e he
      exact Finset.mem_biUnion.mpr ⟨u, huS, Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hp1, h1⟩, Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hp2, h2⟩, Finset.mem_filter.mpr ⟨hp3, h3⟩⟩⟩⟩
    calc T₄.card ≤ ∑ u ∈ S₄,
            ((P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u) ×ˢ
            ((P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u) ×ˢ
              (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u))).card :=
            (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ S₄, (D₁ * D₂ * D₃) := Finset.sum_le_sum fun u hu ↦ by
            have hv : 0 < f u ∧ f u ≤ H := hB_val u (Finset.mem_filter.mp hu).1
            simp only [Finset.card_product]
            have h1 : (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card ≤ D₁ := by
              have heq : (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u) =
                  P₁.filter fun p ↦ p ∣ (f u).natAbs := by
                ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
              rw [heq]; exact hcap₁ _ (by omega) (by omega)
            have h2 : (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card ≤ D₂ := by
              have heq : (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u) =
                  P₂.filter fun p ↦ p ∣ (f u).natAbs := by
                ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
              rw [heq]; exact hcap₂ _ (by omega) (by omega)
            have h3 : (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card ≤ D₃ := by
              have heq : (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u) =
                  P₃.filter fun p ↦ p ∣ (f u).natAbs := by
                ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
              rw [heq]; exact hcap₃ _ (by omega) (by omega)
            rw [← mul_assoc]; exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      _ = S₄.card * (D₁ * D₂ * D₃) := by rw [Finset.sum_const, smul_eq_mul]
  have hS₄_gt : 4 * (n : ℝ) ^ (β + τ) < (S₄.card : ℝ) := by
    by_contra hle; push Not at hle
    have hP123_ge : ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
        ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)) *
        ((1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ)) ≤
        (P₁.card : ℝ) * (P₂.card : ℝ) * (P₃.card : ℝ) :=
      mul_le_mul (mul_le_mul hP₁_ge hP₂_ge (by positivity) (Nat.cast_nonneg _)) hP₃_ge
        (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hT₄_r : (P₁.card : ℝ) * (P₂.card : ℝ) * (P₃.card : ℝ) ≤
        2 * (T_max₄ : ℝ) * ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ^ T_max₄ *
          ((S₄.card : ℝ) * ((D₁ : ℝ) * (D₂ : ℝ) * (D₃ : ℝ))) := by
      have h1 : P₁.card * P₂.card * P₃.card ≤
          2 * T_max₄ * (Nat.log 2 D₄ + 1) ^ T_max₄ * (S₄.card * (D₁ * D₂ * D₃)) :=
        hT₄_lb.trans (Nat.mul_le_mul_left _ hT₄_le_S₄)
      exact_mod_cast h1
    have hD123 : (D₁ : ℝ) * (D₂ : ℝ) * (D₃ : ℝ) ≤
        (3 / θ₁) * (3 / θ₂) * (3 / θ₃) * (n : ℝ) ^ (3 * α) := by
      have hm := mul_le_mul (mul_le_mul hD₁_le hD₂_le (by positivity) (by positivity)) hD₃_le
        (by positivity) (by positivity)
      rwa [show (3 / θ₁) * (n : ℝ) ^ α * ((3 / θ₂) * (n : ℝ) ^ α) * ((3 / θ₃) * (n : ℝ) ^ α) =
        (3 / θ₁) * (3 / θ₂) * (3 / θ₃) * (n : ℝ) ^ (3 * α) by
          rw [show (3 * α : ℝ) = α + α + α by ring, Real.rpow_add hn_pos, Real.rpow_add hn_pos]
          ring] at hm
    have hK4p : ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ^ T_max₄ ≤ (C_log * Real.log (n : ℝ)) ^ T_max₄ :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hl4 T_max₄
    have hprod := mul_le_mul
      (mul_le_mul_of_nonneg_left hK4p (show (0 : ℝ) ≤ 2 * (T_max₄ : ℝ) by positivity))
      (mul_le_mul hle hD123 (by positivity) (by positivity)) (by positivity) (by positivity)
    linarith
  have hL_gt_line : max L₁ (max L₂ L₃) < S₄.card := by
    have h1 : ((max L₁ (max L₂ L₃) : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ (β + τ) := by
      have hm : ((max L₁ (max L₂ L₃) : ℕ) : ℝ) ≤ (n : ℝ) ^ (β + τ) := by
        have hβτ : (n : ℝ) ^ β ≤ (n : ℝ) ^ (β + τ) :=
          Real.rpow_le_rpow_of_exponent_le h1n (by linarith)
        have hτβ : (n : ℝ) ^ τ ≤ (n : ℝ) ^ (β + τ) :=
          Real.rpow_le_rpow_of_exponent_le h1n (by linarith)
        rw [Nat.cast_max, Nat.cast_max]
        exact max_le (hL₁_le.trans hβτ) (max_le (hL₂_le.trans hβτ) (hL₃_le.trans hτβ))
      linarith [show (0 : ℝ) ≤ (n : ℝ) ^ (β + τ) by positivity]
    exact_mod_cast h1.trans_lt hS₄_gt
  have hL_gt_x : 4 * (L₂ * L₃) < S₄.card := by
    have h1 : ((4 * (L₂ * L₃) : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ (β + τ) := by
      push_cast
      have hm := mul_le_mul hL₂_le hL₃_le (by positivity) (by positivity)
      rw [← Real.rpow_add hn_pos] at hm; linarith
    exact_mod_cast h1.trans_lt hS₄_gt
  have hL_gt_y : 4 * (L₁ * L₃) < S₄.card := by
    have h1 : ((4 * (L₁ * L₃) : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ (β + τ) := by
      push_cast
      have hm := mul_le_mul hL₁_le hL₃_le (by positivity) (by positivity)
      rw [← Real.rpow_add hn_pos] at hm; linarith
    exact_mod_cast h1.trans_lt hS₄_gt
  exact heavy_plane_forces_horizontal hL₁ hL₂ hL₃ hprim_n
    (Finset.filter_subset _ _) (fun u hu ↦ (Finset.mem_filter.mp hu).2.1)
    hL_gt_line hL_gt_x hL_gt_y

/-- **Complete Asymptotic Closure of Branches B1 and B2 (Heavy Plane + Sub-Chebyshev 2D Slice):**
Whenever `potential_drop_iteration_3d` outputs a heavy plane `(p₄, n_vec, d, T₄)`, Branch B1 forces
the plane to be horizontal (`n_vec = (0, 0, 1)`, `d = z₀ < L₃`), and Branch B2 closes the
resulting `p₄`-filtered 2D slice via `sliced_potential_drop_iteration_subset`,
`four_way_pair_classification_with_p4`, `primDir_p4_sum_deg_le`, and forward KST. -/
theorem eventually_close_branch_B
    {α β τ θ₁ θ₂ θ₃ θ₄ C_log : ℝ} {T_max₄ : ℕ}
    (hα : 0 < α) (hτ : 0 ≤ τ) (hβ : 0 < β) (hClog : 0 < C_log) (hT4 : 1 ≤ T_max₄)
    (hθ₄ : α < θ₄) (hθ₁ : θ₄ < θ₁) (hθ₃ : θ₁ < θ₃) (hθ₂ : θ₃ < θ₂)
    (hsum : θ₁ + θ₂ + θ₃ + θ₄ = 1)
    (hB1 : β + τ + 3 * α < θ₁ + θ₂ + θ₃)
    (hLine1 : 2 * α + β < θ₁ + θ₂)
    (hLine2 : β < θ₁ / 2 + θ₂)
    (hStep : β < θ₁ + θ₂ + θ₃ / 3)
    (hPack : 2 * β < 1 - 2 * θ₃ / 3)
    (hYes4 : 2 * β < 1 - θ₁ / 2 - θ₃ / 3)
    (hTerm3 : 2 * β < θ₁ + 2 * θ₂ + 2 * θ₃ / 3 - α) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (L₁ L₂ L₃ H D₁ D₂ D₃ D₄ : ℕ) (c a₁ a₂ a₃ : ℤ)
        (P₁ P₂ P₃ P₄ : Finset ℕ) (p₄ : ℕ) (n_vec : ℤ × ℤ × ℤ) (d : ℤ)
        (T₄ : Finset (ℕ × ℕ × ℕ)),
        1 ≤ L₁ → 1 ≤ L₂ → 1 ≤ L₃ →
        (L₁ : ℝ) ≤ (n : ℝ) ^ β → (L₂ : ℝ) ≤ (n : ℝ) ^ β → (L₃ : ℝ) ≤ (n : ℝ) ^ τ →
        ((L₁ * L₂ * L₃ : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β) →
        (1 / 12 : ℝ) * (n : ℝ) ^ (1 - α) ≤
          (((box3 L₁ L₂ L₃).image fun u ↦
            c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)).card : ℝ) →
        P₁ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁) →
        P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂) →
        P₃ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₃) →
        P₄ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₄) →
        Disjoint P₁ P₂ → p₄ ∈ P₄ → p₄ ∉ P₁ → p₄ ∉ P₂ →
        (∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁) → (∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁) →
        (∀ p ∈ P₃, ¬ (p : ℤ) ∣ a₁) → (∀ p ∈ P₄, ¬ (p : ℤ) ∣ a₁) →
        (1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ) ≤ (P₁.card : ℝ) →
        (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁ →
        (1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ) ≤ (P₂.card : ℝ) →
        (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂ →
        (1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ) ≤ (P₃.card : ℝ) →
        (P₃.card : ℝ) ≤ (n : ℝ) ^ θ₃ →
        (∀ u ∈ box3 L₁ L₂ L₃,
          0 < c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
            c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ≤ H) →
        (∀ m : ℕ, 0 < m → m ≤ 2 * H → (P₁.filter fun p ↦ p ∣ m).card ≤ D₁) →
        (∀ m : ℕ, 0 < m → m ≤ 2 * H → (P₂.filter fun p ↦ p ∣ m).card ≤ D₂) →
        (∀ m : ℕ, 0 < m → m ≤ 2 * H → (P₃.filter fun p ↦ p ∣ m).card ≤ D₃) →
        (D₁ : ℝ) ≤ (3 / θ₁) * (n : ℝ) ^ α →
        (D₂ : ℝ) ≤ (3 / θ₂) * (n : ℝ) ^ α →
        (D₃ : ℝ) ≤ (3 / θ₃) * (n : ℝ) ^ α →
        ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
        ((Nat.log 2 D₂ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
        ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
        ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
        IsPrimVec3 n_vec → T₄ ⊆ P₁ ×ˢ (P₂ ×ˢ P₃) →
        (∀ e ∈ T₄, ∃ u ∈ (box3 L₁ L₂ L₃).filter fun w ↦
            onPlane3 n_vec d w ∧
              (p₄ : ℤ) ∣ c + a₁ * (w.1 : ℤ) + a₂ * (w.2.1 : ℤ) + a₃ * (w.2.2 : ℤ),
          (e.1 : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
          (e.2.1 : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
          (e.2.2 : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)) →
        P₁.card * P₂.card * P₃.card ≤ 2 * T_max₄ * (Nat.log 2 D₄ + 1) ^ T_max₄ * T₄.card →
        False := by
  have hθ₁_pos : 0 < θ₁ := by linarith
  have hθ₂_pos : 0 < θ₂ := by linarith
  have hθ₃_pos : 0 < θ₃ := by linarith
  have hθ₄_pos : 0 < θ₄ := by linarith
  have hker_gap : 2 * β < 1 - α + θ₃ / 3 := by linarith
  have hT1_gap : 2 * β < 2 * θ₁ + θ₂ + 2 * θ₃ / 3 + 2 * θ₄ - α := by linarith
  have hT2_gap : 2 * β < 2 * θ₁ + θ₂ + 2 * θ₃ / 3 + θ₄ - α := by linarith
  obtain ⟨η, hη_pos, hη_1, hη_2, hη_3, hη_4, hη_5, hη_6, hη_7⟩ :
      ∃ η : ℝ, 0 < η ∧ η ≤ θ₃ / 6 ∧ η ≤ (1 - 2 * θ₃ / 3 - 2 * β) / 4 ∧
        η ≤ (1 - θ₁ / 2 - θ₃ / 3 - 2 * β) / 8 ∧ η ≤ (1 - α + θ₃ / 3 - 2 * β) / 4 ∧
        η ≤ (θ₁ + θ₂ + θ₃ / 3 - β) / 4 ∧
        η ≤ (2 * θ₁ + θ₂ + 2 * θ₃ / 3 + θ₄ - α - 2 * β) / 6 ∧
        η ≤ (θ₁ + 2 * θ₂ + 2 * θ₃ / 3 - α - 2 * β) / 6 := by
    refine ⟨min (min (min (θ₃ / 6) ((1 - 2 * θ₃ / 3 - 2 * β) / 4))
        (min ((1 - θ₁ / 2 - θ₃ / 3 - 2 * β) / 8) ((1 - α + θ₃ / 3 - 2 * β) / 4)))
      (min (min ((θ₁ + θ₂ + θ₃ / 3 - β) / 4) ((2 * θ₁ + θ₂ + 2 * θ₃ / 3 + θ₄ - α - 2 * β) / 6))
        ((θ₁ + 2 * θ₂ + 2 * θ₃ / 3 - α - 2 * β) / 6)), ?_,
      le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)),
      le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _)),
      le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)),
      le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)),
      le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)),
      le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)),
      le_trans (min_le_right _ _) (min_le_right _ _)⟩
    have : 0 < 1 - 2 * θ₃ / 3 - 2 * β := by linarith
    have : 0 < 1 - θ₁ / 2 - θ₃ / 3 - 2 * β := by linarith
    have : 0 < 1 - α + θ₃ / 3 - 2 * β := by linarith
    have : 0 < θ₁ + θ₂ + θ₃ / 3 - β := by linarith
    have : 0 < 2 * θ₁ + θ₂ + 2 * θ₃ / 3 + θ₄ - α - 2 * β := by linarith
    have : 0 < θ₁ + 2 * θ₂ + 2 * θ₃ / 3 - α - 2 * β := by linarith
    positivity
  obtain ⟨δ_dir, hδ_dir_pos, hdir_ev⟩ :=
    eventually_close_B2_dir_sums (β := β) (C_log := C_log) hα hη_pos
    hθ₄ hθ₁ hθ₃ hθ₂ hsum hClog (by linarith)
  set η₀ := η / 2; have hη₀_pos : 0 < η₀ := by dsimp only [η₀]; linarith
  set T_max₂ : ℕ := ⌊(2 * β + α + 1) / η₀⌋₊ + 1
  set s₃ : ℕ := ⌊2 * β / θ₃⌋₊ + 1
  set r₁ : ℕ := ⌊β / θ₁⌋₊ + 1
  have hs₃_gt : 2 * β < ((s₃ + 1 : ℕ) : ℝ) * θ₃ := by
    have := (div_lt_iff₀ hθ₃_pos).mp (Nat.lt_floor_add_one (2 * β / θ₃)); push_cast [s₃]; linarith
  have hr₁_gt : β < ((r₁ + 1 : ℕ) : ℝ) * θ₁ := by
    have := (div_lt_iff₀ hθ₁_pos).mp (Nat.lt_floor_add_one (β / θ₁)); push_cast [r₁]; linarith
  obtain ⟨γ_cap, hγ_cap_lt, hγ_cap_nn, hγ_cap_eq⟩ :
      ∃ γ_cap : ℝ, γ_cap < θ₁ + θ₂ ∧ 0 ≤ γ_cap ∧
        γ_cap = max (max (2 * α + β) (θ₁ + α)) (max (θ₁ / 2 + θ₂) (θ₁ / 2 + β)) := by
    refine ⟨max (max (2 * α + β) (θ₁ + α)) (max (θ₁ / 2 + θ₂) (θ₁ / 2 + β)), ?_, ?_, rfl⟩
    · simp only [max_lt_iff]
      exact ⟨⟨hLine1, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · exact le_trans (by positivity : (0 : ℝ) ≤ 2 * α + β)
        (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨C_cap, hCcap_pos, hCcap_eq⟩ :
      ∃ C_cap : ℝ, 0 < C_cap ∧ C_cap = (1 + 2 * 1) * (3 / θ₁) * (3 / θ₂) +
        C_log * (4 * (3 / θ₂) + (2 + 4 * 1) * Real.sqrt (2 * (r₁ : ℝ))) :=
    ⟨_, by positivity, rfl⟩
  have hTmax2_gt : (2 * β + α + 1) / η₀ < (T_max₂ : ℝ) := by
    push_cast [T_max₂]; exact Nat.lt_floor_add_one _
  have hpack5_ev := eventually_B2_asymptotics (τ := τ) (T_max₄ := T_max₄) (T_max₂ := T_max₂)
    (s₃ := s₃) hα hβ hClog hT4 hη₀_pos hδ_dir_pos hθ₁_pos hθ₂_pos hθ₃_pos
    hθ₄ hθ₁ hθ₃ hθ₂ hB1 hTmax2_gt hγ_cap_lt hγ_cap_nn hCcap_pos hη_1 rfl hη_6 hη_7
  have hPack_ev := eventually_rpow_lt_const_mul_rpow (γ₁ := 2 * β) (γ₂ := 1 - 2 * θ₃ / 3 - η)
    (c := 1 / 32) (by norm_num) (by linarith)
  have hKer_ev := eventually_rpow_lt_const_mul_rpow (γ₁ := 2 * β) (γ₂ := 1 - α + θ₃ / 3 - η)
    (c := 1 / 36) (by norm_num) (by linarith)
  have hStep_ev := eventually_rpow_lt_const_mul_rpow (γ₁ := β) (γ₂ := θ₁ + θ₂ + θ₃ / 3 - η)
    (c := 1 / 4) (by norm_num) (by linarith)
  have hs3_ev := eventually_band_divisors_const_le (θ := θ₃) (γ_m := 2 * β) (s := s₃) (C_m := 2)
    (by norm_num) hs₃_gt
  have hr1_ev := eventually_band_divisors_const_le (θ := θ₁) (γ_m := β) (s := r₁) (C_m := 1)
    one_pos hr₁_gt
  have hlog1_ev := tendsto_natCast_atTop_atTop.eventually
    (Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ))
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hlog1_ev, hpack5_ev,
    hPack_ev, hKer_ev, hStep_ev, hs3_ev, hr1_ev, hdir_ev]
    with n hn hlog1 ⟨hB1_n, hhalt_n, hsurv_n, hV_n, hErr_n⟩
      hPack_n hKer_n hStep_n hs3_n hr1_n hdir_n
    L₁ L₂ L₃ H D₁ D₂ D₃ D₄ c a₁ a₂ a₃ P₁ P₂ P₃ P₄ p₄ n_vec d T₄
    hL₁ hL₂ hL₃ hL₁_le hL₂_le hL₃_le hL123_le hIm_ge
    hP₁_sub hP₂_sub hP₃_sub hP₄_sub hdisj12 hp₄_P₄ hp₄_notP₁ hp₄_notP₂
    hP₁_nd hP₂_nd hP₃_nd hP₄_nd hP₁_ge hP₁_le hP₂_ge hP₂_le hP₃_ge hP₃_le
    hB_val hcap₁ hcap₂ hcap₃ hD₁_le hD₂_le hD₃_le hl1 hl2 hl3 hl4
    hprim_n hT₄_sub hT₄_cov hT₄_lb
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  let f : ℕ × ℕ × ℕ → ℤ := fun u ↦ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)
  set S₄ := (box3 L₁ L₂ L₃).filter fun w ↦ onPlane3 n_vec d w ∧ (p₄ : ℤ) ∣ f w
  have hL12_le : ((L₁ * L₂ : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β) := by
    have : L₁ * L₂ ≤ L₁ * L₂ * L₃ := Nat.le_mul_of_pos_right _ (by omega)
    exact (Nat.cast_le.mpr this).trans hL123_le
  obtain ⟨hn_eq, z₀, hz₀_lt, hz₀_eq⟩ := branch_B_force_horizontal hβ hτ hClog hθ₁_pos hθ₂_pos
    hθ₃_pos hn hlog1 hL₁ hL₂ hL₃ hL₁_le hL₂_le hL₃_le hP₁_ge hP₂_ge hP₃_ge hB_val
    hcap₁ hcap₂ hcap₃ hD₁_le hD₂_le hD₃_le hl4 hprim_n hT₄_sub hT₄_cov hT₄_lb hB1_n
  -- Step 2 (Branch B2): Sliced potential drop on the horizontal slice u.2.2 = z₀ with p₄ ∣ g u.
  set c' : ℤ := c + a₃ * (z₀ : ℤ)
  let g : ℕ × ℕ → ℤ := fun u ↦ c' + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)
  set B₂ := Finset.range L₁ ×ˢ Finset.range L₂
  set B₂' := B₂.filter fun u ↦ (p₄ : ℤ) ∣ g u
  have hg_eq : ∀ u : ℕ × ℕ, g u = f (u.1, (u.2, z₀)) := fun u ↦ by dsimp only [g, c', f]; ring
  have hB₂_val : ∀ u ∈ B₂, 0 < g u ∧ g u ≤ H := fun u hu ↦ by
    rw [hg_eq u]
    exact hB_val (u.1, (u.2, z₀)) (Finset.mem_product.mpr ⟨(Finset.mem_product.mp hu).1,
      Finset.mem_product.mpr ⟨(Finset.mem_product.mp hu).2, Finset.mem_range.mpr hz₀_lt⟩⟩)
  have hB₂_val_abs : ∀ u ∈ B₂, 0 < (g u).natAbs ∧ (g u).natAbs ≤ H := fun u hu ↦ by
    have hv := hB₂_val u hu; exact ⟨by omega, by omega⟩
  have hP₁_pr : ∀ p ∈ P₁, Nat.Prime p := fun p hp ↦ mem_scaledPrimeBand_prime (hP₁_sub hp)
  have hP₂_pr : ∀ p ∈ P₂, Nat.Prime p := fun p hp ↦ mem_scaledPrimeBand_prime (hP₂_sub hp)
  have hP₃_pr : ∀ p ∈ P₃, Nat.Prime p := fun p hp ↦ mem_scaledPrimeBand_prime (hP₃_sub hp)
  have hp₄_pr : Nat.Prime p₄ := mem_scaledPrimeBand_prime (hP₄_sub hp₄_P₄)
  have hp₄_gt : (1 / 2 : ℝ) * (n : ℝ) ^ θ₄ < (p₄ : ℝ) := mem_scaledPrimeBand_gt (hP₄_sub hp₄_P₄)
  set p₁_min := ⌊(1 / 2 : ℝ) * (n : ℝ) ^ θ₁⌋₊ + 1
  set p₂_min := ⌊(1 / 2 : ℝ) * (n : ℝ) ^ θ₂⌋₊ + 1
  have hp₁_min_gt : (1 / 2 : ℝ) * (n : ℝ) ^ θ₁ < (p₁_min : ℝ) := by
    dsimp only [p₁_min]; push_cast; exact Nat.lt_floor_add_one _
  have hp₂_min_gt : (1 / 2 : ℝ) * (n : ℝ) ^ θ₂ < (p₂_min : ℝ) := by
    dsimp only [p₂_min]; push_cast; exact Nat.lt_floor_add_one _
  have hP₁_min : ∀ p ∈ P₁, p₁_min ≤ p := fun p hp ↦
    Nat.succ_le_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hP₁_sub hp)).1).1
  have hP₂_min : ∀ p ∈ P₂, p₂_min ≤ p := fun p hp ↦
    Nat.succ_le_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hP₂_sub hp)).1).1
  set C_line := ⌊C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap⌋₊
  have hline_B2 : ∀ _z ∈ ({(0 : ℤ)} : Finset ℤ), ∀ ℓ : (ℤ × ℤ) × ℤ, IsPrimDir ℓ.1 →
      ((P₁ ×ˢ P₂).filter fun pq ↦
        ∃ u ∈ B₂'.filter (onLine ℓ), (pq.1 : ℤ) ∣ g u ∧ (pq.2 : ℤ) ∣ g u).card ≤ C_line := by
    intro _ _ ℓ hprimℓ
    have hsub : ((P₁ ×ˢ P₂).filter fun pq ↦
        ∃ u ∈ B₂'.filter (onLine ℓ), (pq.1 : ℤ) ∣ g u ∧ (pq.2 : ℤ) ∣ g u) ⊆
        ((P₁ ×ˢ P₂).filter fun pq ↦
          ∃ u ∈ B₂.filter (onLine ℓ), (pq.1 : ℤ) ∣ g u ∧ (pq.2 : ℤ) ∣ g u) := fun pq hpq ↦ by
      rcases Finset.mem_filter.mp hpq with ⟨hm, u, hu, h1, h2⟩
      exact Finset.mem_filter.mpr ⟨hm, u, Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1, (Finset.mem_filter.mp hu).2⟩,
        h1, h2⟩
    have hr1_t : ∀ t : ℕ, 0 < t → t < max L₁ L₂ → (P₁.filter fun p ↦ p ∣ t).card ≤ r₁ := by
      intro t ht0 htlt
      have htle : (t : ℝ) ≤ 1 * (n : ℝ) ^ β := by
        rw [one_mul]
        exact (Nat.cast_le.mpr htlt.le).trans (by rw [Nat.cast_max]; exact max_le hL₁_le hL₂_le)
      exact (Finset.card_le_card (Finset.filter_subset_filter _ hP₁_sub)).trans (hr1_n t ht0 htle)
    have hlc := line_pair_capacity_bound_nonzero hL₁ hL₂ (Nat.succ_pos _) hprimℓ hP₁_pr hP₂_pr
      hP₂_min hB₂_val_abs hcap₁ hcap₂ hr1_t
    have hmaxL : ((max L₁ L₂ : ℕ) : ℝ) ≤ 1 * (n : ℝ) ^ β := by
      rw [one_mul, Nat.cast_max]; exact max_le hL₁_le hL₂_le
    have hreal := line_cap_nz_real_bound (r₁ := r₁) (C_d := 3) (C_L := 1) (γ_L := β)
      hn hlog1 hθ₁_pos hθ₂_pos (by norm_num) le_rfl hβ.le hP₁_le hP₂_le hD₁_le hD₂_le
      hmaxL hp₂_min_gt hl1
    rw [← hCcap_eq, ← hγ_cap_eq] at hreal
    exact Nat.le_floor ((Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hlc.trans hreal))
  have hcov_T₄ : ∀ t ∈ T₄, ∃ zu ∈ ({(0 : ℤ)} : Finset ℤ) ×ˢ B₂',
      (t.1 : ℤ) ∣ g zu.2 ∧ (t.2.1 : ℤ) ∣ g zu.2 ∧ (t.2.2 : ℤ) ∣ g zu.2 := fun t ht ↦ by
    obtain ⟨u, huS, h1, h2, h3⟩ := hT₄_cov t ht
    rcases Finset.mem_filter.mp huS with ⟨huB, hon, h4⟩
    have hu3 : u.2.2 = z₀ := by
      unfold onPlane3 at hon; rw [hn_eq, ← hz₀_eq] at hon; dsimp only at hon; omega
    have hu_eq : u = (u.1, (u.2.1, z₀)) := Prod.ext rfl (Prod.ext rfl hu3)
    change (t.1 : ℤ) ∣ f u at h1
    change (t.2.1 : ℤ) ∣ f u at h2
    change (t.2.2 : ℤ) ∣ f u at h3
    rw [hu_eq, ← hg_eq (u.1, u.2.1)] at h1 h2 h3 h4
    exact ⟨(0, (u.1, u.2.1)), Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp huB).1,
        (Finset.mem_product.mp (Finset.mem_product.mp huB).2).1⟩, h4⟩⟩, h1, h2, h3⟩
  have htriple_B2 : ∀ _z ∈ ({(0 : ℤ)} : Finset ℤ), ∀ u ∈ B₂', ∀ v ∈ B₂', ∀ w ∈ B₂',
      det2 u v w ≠ 0 → (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ g u ∧ (p : ℤ) ∣ g v ∧
        (p : ℤ) ∣ g w).card ≤ s₃ := fun _ _ u hu v hv w hw hdet ↦
    noncollinear_det2_divisors_le hP₃_pr hP₃_nd
      (fun m hm0 hmle ↦ (Finset.card_le_card (Finset.filter_subset_filter _ hP₃_sub)).trans
        (hs3_n m hm0 ((Nat.cast_le.mpr hmle).trans (by
          rw [Nat.cast_mul, Nat.cast_ofNat]
          exact mul_le_mul_of_nonneg_left hL12_le (by norm_num)))))
      (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hw).1 hdet
  have hcap3_B2 : ∀ _z ∈ ({(0 : ℤ)} : Finset ℤ), ∀ u ∈ B₂',
      (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ g u).card ≤ D₃ := fun _ _ u hu ↦ by
    have hv := hB₂_val_abs u (Finset.mem_filter.mp hu).1
    have heq : (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ g u) = P₃.filter fun p ↦ p ∣ (g u).natAbs := by
      ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
    rw [heq]; exact hcap₃ _ hv.1 (by omega)
  have hhalt_B2 : (((({(0 : ℤ)} : Finset ℤ) ×ˢ B₂').card * D₃ : ℕ) : ℝ) *
      ((n : ℝ) ^ (-η₀)) ^ T_max₂ < 1 := by
    have hcard : (({(0 : ℤ)} : Finset ℤ) ×ˢ B₂').card ≤ L₁ * L₂ := by
      rw [Finset.card_product, Finset.card_singleton, one_mul]
      exact (Finset.card_filter_le _ _).trans_eq (by simp [B₂])
    have hmul : (((({(0 : ℤ)} : Finset ℤ) ×ˢ B₂').card * D₃ : ℕ) : ℝ) ≤
        (n : ℝ) ^ (2 * β) * ((3 / θ₃) * (n : ℝ) ^ α) := by
      rw [Nat.cast_mul]
      exact mul_le_mul ((Nat.cast_le.mpr hcard).trans hL12_le) hD₃_le
        (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_right hmul (by positivity)).trans_lt hhalt_n
  have hsurv_B2_real : 2 * (C_line : ℝ) * (T_max₂ : ℝ) * ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ^ T_max₂ *
      (2 * (T_max₄ : ℝ) * ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ^ T_max₄) <
      (P₁.card : ℝ) * (P₂.card : ℝ) := by
    have hCl : (C_line : ℝ) ≤ C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap + 1 :=
      (Nat.floor_le (by positivity)).trans (by linarith)
    have hK3 : ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ^ T_max₂ ≤ (C_log * Real.log (n : ℝ)) ^ T_max₂ :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hl3 T_max₂
    have hK4 : ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ^ T_max₄ ≤ (C_log * Real.log (n : ℝ)) ^ T_max₄ :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hl4 T_max₄
    have hLHS : 2 * (C_line : ℝ) * (T_max₂ : ℝ) * ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ^ T_max₂ *
        (2 * (T_max₄ : ℝ) * ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ^ T_max₄) ≤
        2 * (C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap + 1) * (T_max₂ : ℝ) *
        (C_log * Real.log (n : ℝ)) ^ T_max₂ *
        (2 * (T_max₄ : ℝ) * (C_log * Real.log (n : ℝ)) ^ T_max₄) := by
      gcongr
    have hRHS := mul_le_mul hP₁_ge hP₂_ge (by positivity) (Nat.cast_nonneg _)
    linarith
  have hP₃_pos : 0 < P₃.card := by
    have : (0 : ℝ) < (P₃.card : ℝ) := lt_of_lt_of_le (by positivity) hP₃_ge
    exact_mod_cast this
  have hsurv_B2_2 :
      2 * (1 * P₃.card * C_line * T_max₂ * (Nat.log 2 D₃ + 1) ^ T_max₂) < T₄.card := by
    have h1 : 2 * (P₃.card * C_line * T_max₂ * (Nat.log 2 D₃ + 1) ^ T_max₂) *
        (2 * T_max₄ * (Nat.log 2 D₄ + 1) ^ T_max₄) < P₁.card * P₂.card * P₃.card := by
      have hreal : (2 * (C_line : ℝ) * (T_max₂ : ℝ) * ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ^ T_max₂ *
          (2 * (T_max₄ : ℝ) * ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ^ T_max₄)) * (P₃.card : ℝ) <
          (P₁.card : ℝ) * (P₂.card : ℝ) * (P₃.card : ℝ) :=
        mul_lt_mul_of_pos_right hsurv_B2_real (by exact_mod_cast hP₃_pos)
      have hcast : ((2 * (P₃.card * C_line * T_max₂ * (Nat.log 2 D₃ + 1) ^ T_max₂) *
          (2 * T_max₄ * (Nat.log 2 D₄ + 1) ^ T_max₄) : ℕ) : ℝ) <
          ((P₁.card * P₂.card * P₃.card : ℕ) : ℝ) := by
        convert hreal using 1 <;> push_cast <;> ring
      exact_mod_cast hcast
    have hlt2 : 2 * (P₃.card * C_line * T_max₂ * (Nat.log 2 D₃ + 1) ^ T_max₂) *
        (2 * T_max₄ * (Nat.log 2 D₄ + 1) ^ T_max₄) <
        (2 * T_max₄ * (Nat.log 2 D₄ + 1) ^ T_max₄) * T₄.card := lt_of_lt_of_le h1 hT₄_lb
    rw [mul_comm] at hlt2
    have := Nat.lt_of_mul_lt_mul_left hlt2
    simpa [one_mul] using this
  obtain ⟨U', G', T', Δ, hU'_sub, _, hT'_sub, _, hdegU, hTwit, hΔ3, hT₄_T'⟩ :=
    sliced_potential_drop_iteration_subset (Z := ({(0 : ℤ)} : Finset ℤ)) (B₂ := B₂')
      (f := fun zu ↦ g zu.2) (lam := (n : ℝ) ^ (-η₀)) (D₃ := D₃) (s₃ := s₃)
      (C_line := C_line) (T_max := T_max₂) (by positivity) hT₄_sub hcap3_B2 htriple_B2 hline_B2
      hcov_T₄ hhalt_B2 (by rw [Finset.card_singleton]; omega)
  have hT'_lb : T₄.card ≤ 2 * (Nat.log 2 D₃ + 1) ^ (T_max₂ + 1) * T'.card := by
    have hs := hsurv_B2_2
    rw [Finset.card_singleton] at hT₄_T'
    simp only [one_mul] at hs hT₄_T'
    rw [mul_assoc]; omega
  have hP123_T' : P₁.card * P₂.card * P₃.card ≤
      4 * T_max₄ * (Nat.log 2 D₄ + 1) ^ T_max₄ * (Nat.log 2 D₃ + 1) ^ (T_max₂ + 1) * T'.card := by
    calc P₁.card * P₂.card * P₃.card
        ≤ 2 * T_max₄ * (Nat.log 2 D₄ + 1) ^ T_max₄ * T₄.card := hT₄_lb
      _ ≤ 2 * T_max₄ * (Nat.log 2 D₄ + 1) ^ T_max₄ *
          (2 * (Nat.log 2 D₃ + 1) ^ (T_max₂ + 1) * T'.card) := Nat.mul_le_mul_left _ hT'_lb
      _ = 4 * T_max₄ * (Nat.log 2 D₄ + 1) ^ T_max₄ *
          (Nat.log 2 D₃ + 1) ^ (T_max₂ + 1) * T'.card := by ring
  obtain ⟨hM_card_nat, hM_sol_U'⟩ := sliced_heavy_pairs_extract hT'_sub hdegU hTwit
  set m_pair : ℕ × ℕ → ℕ := fun pq ↦ (P₃.filter fun p₃ ↦ (pq.1, (pq.2, p₃)) ∈ T').card
  set M := (P₁ ×ˢ P₂).filter fun pq ↦ T'.card ≤ 2 * (P₁.card * P₂.card) * m_pair pq
  have hM_sub : M ⊆ P₁ ×ˢ P₂ := Finset.filter_subset _ _
  have hM_lb : P₁.card * P₂.card ≤
      8 * T_max₄ * (Nat.log 2 D₄ + 1) ^ T_max₄ * (Nat.log 2 D₃ + 1) ^ (T_max₂ + 1) * M.card := by
    have h1 : P₁.card * P₂.card * P₃.card ≤
        (8 * T_max₄ * (Nat.log 2 D₄ + 1) ^ T_max₄ * (Nat.log 2 D₃ + 1) ^ (T_max₂ + 1) * M.card) *
          P₃.card := by
      calc P₁.card * P₂.card * P₃.card
          ≤ 4 * T_max₄ * (Nat.log 2 D₄ + 1) ^ T_max₄ * (Nat.log 2 D₃ + 1) ^ (T_max₂ + 1) *
              (2 * P₃.card * M.card) := hP123_T'.trans (Nat.mul_le_mul_left _ hM_card_nat)
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right h1 hP₃_pos
  set V := ⌊(n : ℝ) ^ (θ₃ / 3 - η)⌋₊ + 2
  have hV2 : 2 ≤ V := by omega
  have hV1_gt : (n : ℝ) ^ (θ₃ / 3 - η) < ((V - 1 : ℕ) : ℝ) := by
    have : V - 1 = ⌊(n : ℝ) ^ (θ₃ / 3 - η)⌋₊ + 1 := by omega
    rw [this]; push_cast; exact Nat.lt_floor_add_one _
  have hΔ_real : (Δ : ℝ) ≤ (s₃ : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (2 * θ₃ / 3 + η₀) := by
    have hpow : (Δ : ℝ) ^ 3 ≤ ((s₃ : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (2 * θ₃ / 3 + η₀)) ^ 3 := by
      have hlam_eq : ((n : ℝ) ^ (-η₀)) ^ (-3 : ℝ) = (n : ℝ) ^ (3 * η₀) := by
        rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
      have hP3_sq : (P₃.card : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * θ₃) := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg _) hP₃_le 2
        rwa [← Real.rpow_natCast ((n : ℝ) ^ θ₃), ← Real.rpow_mul hn_pos.le,
          show θ₃ * ((2 : ℕ) : ℝ) = 2 * θ₃ by ring] at this
      have h1 : (Δ : ℝ) ^ 3 ≤ (s₃ : ℝ) * (n : ℝ) ^ (2 * θ₃ + 3 * η₀) := by
        rw [hlam_eq] at hΔ3
        refine hΔ3.trans ?_
        rw [Real.rpow_add hn_pos]
        have := mul_le_mul_of_nonneg_left hP3_sq (show (0 : ℝ) ≤ (s₃ : ℝ) * (n : ℝ) ^ (3 * η₀) by
          positivity)
        linarith
      have h2 : ((s₃ : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (2 * θ₃ / 3 + η₀)) ^ 3 =
          (s₃ : ℝ) * (n : ℝ) ^ (2 * θ₃ + 3 * η₀) := by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg s₃),
          show ((1 : ℝ) / 3) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one,
          ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
          show (2 * θ₃ / 3 + η₀) * ((3 : ℕ) : ℝ) = 2 * θ₃ + 3 * η₀ by ring]
      rw [h2]; exact h1
    exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) hpow
  have hM_sol : ∀ pq ∈ M, V ≤ (B₂.filter fun u ↦
      (p₄ : ℤ) ∣ g u ∧ (pq.1 : ℤ) ∣ g u ∧ (pq.2 : ℤ) ∣ g u).card := by
    intro pq hpq
    have hcard_le : (U'.filter fun zu ↦ (pq.1 : ℤ) ∣ g zu.2 ∧ (pq.2 : ℤ) ∣ g zu.2).card ≤
        (B₂.filter fun u ↦ (p₄ : ℤ) ∣ g u ∧ (pq.1 : ℤ) ∣ g u ∧ (pq.2 : ℤ) ∣ g u).card := by
      have hinj : Set.InjOn Prod.snd
          (↑(U'.filter fun zu ↦ (pq.1 : ℤ) ∣ g zu.2 ∧ (pq.2 : ℤ) ∣ g zu.2) : Set (ℤ × ℕ × ℕ)) := by
        intro a ha b hb heq
        have ha0 : a.1 = 0 := Finset.mem_singleton.mp
          (Finset.mem_product.mp (hU'_sub (Finset.mem_filter.mp ha).1)).1
        have hb0 : b.1 = 0 := Finset.mem_singleton.mp
          (Finset.mem_product.mp (hU'_sub (Finset.mem_filter.mp hb).1)).1
        exact Prod.ext (ha0.trans hb0.symm) heq
      refine (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card fun u hu ↦ ?_)
      rcases Finset.mem_image.mp hu with ⟨zu, hzu, rfl⟩
      rcases Finset.mem_filter.mp hzu with ⟨hzuU, h1, h2⟩
      rcases Finset.mem_filter.mp (Finset.mem_product.mp (hU'_sub hzuU)).2 with ⟨huB, h4⟩
      exact Finset.mem_filter.mpr ⟨huB, h4, h1, h2⟩
    set S_pq := B₂.filter fun u ↦ (p₄ : ℤ) ∣ g u ∧ (pq.1 : ℤ) ∣ g u ∧ (pq.2 : ℤ) ∣ g u
    have hP3_le_mul : P₃.card ≤
        16 * T_max₄ * (Nat.log 2 D₄ + 1) ^ T_max₄ * (Nat.log 2 D₃ + 1) ^ (T_max₂ + 1) * Δ *
          S_pq.card := by
      have h1 : P₁.card * P₂.card * P₃.card ≤
          (16 * T_max₄ * (Nat.log 2 D₄ + 1) ^ T_max₄ * (Nat.log 2 D₃ + 1) ^ (T_max₂ + 1) * Δ *
            S_pq.card) * (P₁.card * P₂.card) := by
        calc P₁.card * P₂.card * P₃.card
            ≤ 4 * T_max₄ * (Nat.log 2 D₄ + 1) ^ T_max₄ * (Nat.log 2 D₃ + 1) ^ (T_max₂ + 1) *
                (4 * (P₁.card * P₂.card) * Δ * S_pq.card) :=
                hP123_T'.trans (Nat.mul_le_mul_left _
                  ((hM_sol_U' pq hpq).trans (Nat.mul_le_mul_left _ hcard_le)))
          _ = _ := by ring
      have hP12_pos : 0 < P₁.card * P₂.card := by
        have : (0 : ℝ) < (P₁.card : ℝ) * (P₂.card : ℝ) :=
          mul_pos (lt_of_lt_of_le (by positivity) hP₁_ge) (lt_of_lt_of_le (by positivity) hP₂_ge)
        exact_mod_cast this
      rw [mul_comm (P₁.card * P₂.card) P₃.card] at h1
      exact Nat.le_of_mul_le_mul_right h1 hP12_pos
    by_contra hlt; push Not at hlt
    have hS_le : (S_pq.card : ℝ) ≤ (n : ℝ) ^ (θ₃ / 3 - η) + 2 := by
      have : S_pq.card ≤ V := hlt.le
      have hVr : (V : ℝ) ≤ (n : ℝ) ^ (θ₃ / 3 - η) + 2 := by
        dsimp only [V]; push_cast
        linarith [Nat.floor_le (by positivity : 0 ≤ (n : ℝ) ^ (θ₃ / 3 - η))]
      exact (Nat.cast_le.mpr this).trans hVr
    have hK43 : ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ^ T_max₄ *
        ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ^ (T_max₂ + 1) ≤
        (C_log * Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 1) := by
      have hm := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hl4 T_max₄)
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hl3 (T_max₂ + 1)) (by positivity) (by positivity)
      rwa [← pow_add, show T_max₄ + (T_max₂ + 1) = T_max₄ + T_max₂ + 1 by ring] at hm
    have hP3_r : (P₃.card : ℝ) ≤
        (S_pq.card : ℝ) * (16 * (T_max₄ : ℝ) * (Δ : ℝ) *
          (((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ^ T_max₄ *
            ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ^ (T_max₂ + 1))) := by
      have : (P₃.card : ℝ) ≤ 16 * (T_max₄ : ℝ) * ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ^ T_max₄ *
          ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ^ (T_max₂ + 1) * (Δ : ℝ) * (S_pq.card : ℝ) := by
        exact_mod_cast hP3_le_mul
      linarith
    have hRHS_le : (S_pq.card : ℝ) * (16 * (T_max₄ : ℝ) * (Δ : ℝ) *
        (((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ^ T_max₄ *
          ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ^ (T_max₂ + 1))) ≤
        ((n : ℝ) ^ (θ₃ / 3 - η) + 2) *
          (16 * (T_max₄ : ℝ) * ((s₃ : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (2 * θ₃ / 3 + η₀)) *
            (C_log * Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 1)) :=
      mul_le_mul hS_le (mul_le_mul (mul_le_mul_of_nonneg_left hΔ_real (by positivity)) hK43
        (by positivity) (by positivity)) (by positivity) (by positivity)
    linarith
  exact close_branch_B_four_way hθ₁_pos hθ₂_pos hClog hsum hn hlog1 hL₁ hL₂ hV2 hV1_gt
    hL₁_le hL₂_le hL12_le hL123_le hIm_ge hP₁_sub hP₂_sub hdisj12 hp₄_pr (hP₄_nd p₄ hp₄_P₄)
    hp₄_notP₁ hp₄_notP₂ hp₄_gt hP₁_pr hP₂_pr hP₁_nd hP₂_nd hP₁_ge hP₁_le hP₂_ge hP₂_le
    hB₂_val hcap₁ hcap₂ hD₁_le hD₂_le hl1 hl2 hl3 hl4 hM_sub hM_sol hM_lb
    hPack_n hKer_n hStep_n hErr_n hdir_n
end Papers.rank2_umans_wang_refutation

end
