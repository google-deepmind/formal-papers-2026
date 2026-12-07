module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.rank2_umans_wang_refutation.PrimeBandRosser
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Filter.AtTopBot.Basic

import Papers.rank2_umans_wang_refutation.Rank2LatticeGeometry
import Papers.rank2_umans_wang_refutation.Rank3BranchM1
import Papers.rank2_umans_wang_refutation.Rank3DualBoxAsymptotics
import Papers.rank2_umans_wang_refutation.Rank3PotentialDrop
import Papers.rank2_umans_wang_refutation.Rank3ReverseKST
import Papers.rank2_umans_wang_refutation.SuperChebyshevRank2Classification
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
# Asymptotic Closure of the Shrunken 3D Subbranch (`M₁_3D`) inside Branch B4

This internal helper module closes the true-3D shrunken-box subbranch `M₁_3D` of Branch B4 via
`sliced_potential_drop_iteration_subset`, `line_pair_capacity_bound_nonzero`,
`sliced_heavy_pairs_extract`, `sliced_four_way_pair_classification_nonzero`, and
`exists_twoBand_reverseKST_lt`.
-/

public section

namespace Papers.rank2_umans_wang_refutation

open scoped BigOperators

private theorem eventually_B4_3D_asymptotics
    {α β θ₁ θ₂ θ₃ η η₀ δ_rk C_log X_sh γ_Z γ_cap C_cap : ℝ} {T_max₄ T_max₂ s₃ : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hClog : 0 < C_log)
    (hη₀_pos : 0 < η₀) (hδ_rk_pos : 0 < δ_rk)
    (hθ₁_pos : 0 < θ₁) (hθ₂_pos : 0 < θ₂) (hθ₃_pos : 0 < θ₃)
    (hθ₁_gt_α : α < θ₁) (hθ₂_gt_α : α < θ₂)
    (hXsh_sum : X_sh < θ₁ + θ₂) (hTmax2_gt : (2 * β + α + 2) / η₀ < (T_max₂ : ℝ))
    (hγ_cap_lt : γ_Z + γ_cap < θ₁ + θ₂) (hγ_cap_nn : 0 ≤ γ_cap) (hCcap_pos : 0 < C_cap)
    (hγZ_lt : γ_Z < θ₃ / 3 - η) (hη_1 : η ≤ θ₃ / 6) (hη₀_eq : η₀ = η / 2) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (9 * (n : ℝ) ^ (2 * β) * ((3 / θ₃) * (n : ℝ) ^ α) * ((n : ℝ) ^ (-η₀)) ^ T_max₂ < 1) ∧
      (2 * (n : ℝ) ^ γ_Z * (C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap + 1) * (T_max₂ : ℝ) *
          (C_log * Real.log (n : ℝ)) ^ T_max₂ * (64 * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + 1)) <
        ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
          ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ))) ∧
      (((n : ℝ) ^ (θ₃ / 3 - η) + 2 * (n : ℝ) ^ γ_Z + 2) *
          (512 * ((s₃ : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (2 * θ₃ / 3 + η₀)) *
            (C_log * Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 2)) <
        (1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ)) ∧
      (((2 + 8 * (n : ℝ) ^ (X_sh - 2 * θ₁)) * ((n : ℝ) ^ θ₁ * ((3 / θ₂) * (n : ℝ) ^ α)) +
          (2 + 8 * (n : ℝ) ^ (X_sh - 2 * θ₂)) * (((3 / θ₁) * (n : ℝ) ^ α) * (n : ℝ) ^ θ₂) +
          2 * (((3 / θ₁) * (n : ℝ) ^ α) * ((3 / θ₂) * (n : ℝ) ^ α)) +
          (n : ℝ) ^ (θ₁ + θ₂ - δ_rk)) *
          (256 * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 2)) <
        ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
          ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ))) := by
  -- Eventual inequalities for B4_3D:
  have hhalt_ev : ∀ᶠ n : ℕ in Filter.atTop,
      9 * (n : ℝ) ^ (2 * β) * ((3 / θ₃) * (n : ℝ) ^ α) * ((n : ℝ) ^ (-η₀)) ^ T_max₂ < 1 := by
    have hexp : 2 * β + α - η₀ * (T_max₂ : ℝ) < 0 := by
      have h2 := (div_lt_iff₀ hη₀_pos).mp hTmax2_gt; linarith
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ),
      eventually_rpow_lt_const_mul_rpow (γ₁ := 2 * β + α - η₀ * (T_max₂ : ℝ)) (γ₂ := 0)
        (c := θ₃ / 27) (by positivity) hexp] with n hn hlt
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-η₀)), ← Real.rpow_mul hn_pos.le,
      show 9 * (n : ℝ) ^ (2 * β) * ((3 / θ₃) * (n : ℝ) ^ α) * (n : ℝ) ^ (-η₀ * (T_max₂ : ℝ)) =
        (27 / θ₃) * ((n : ℝ) ^ (2 * β) * (n : ℝ) ^ α * (n : ℝ) ^ (-η₀ * (T_max₂ : ℝ))) by ring,
      ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
      show 2 * β + α + -η₀ * (T_max₂ : ℝ) = 2 * β + α - η₀ * (T_max₂ : ℝ) by ring]
    rw [Real.rpow_zero, mul_one] at hlt
    have := mul_lt_mul_of_pos_left hlt (show (0 : ℝ) < 27 / θ₃ by positivity)
    rwa [show 27 / θ₃ * (θ₃ / 27) = 1 by field_simp] at this
  have hsurv_ev : ∀ᶠ n : ℕ in Filter.atTop,
      2 * (n : ℝ) ^ γ_Z * (C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap + 1) * (T_max₂ : ℝ) *
        (C_log * Real.log (n : ℝ)) ^ T_max₂ * (64 * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + 1)) <
      ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
        ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)) := by
    have hTmax2_pos : (0 : ℝ) < (T_max₂ : ℝ) := by
      have : (0 : ℝ) < (2 * β + α + 2) / η₀ := by positivity
      linarith
    set C2 : ℝ := 128 * (C_cap + 1) * (T_max₂ : ℝ) * C_log ^ (T_max₂ + T_max₄ + 1)
    have hlt := eventually_polylog_rpow_lt (T_max₂ + T_max₄ + 4) (γ₁ := γ_Z + γ_cap)
      (γ₂ := θ₁ + θ₂) (c := 1 / (64 * C2)) (by positivity) hγ_cap_lt
    have hlog1 := tendsto_natCast_atTop_atTop.eventually
      (Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ))
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hlog1, hlt] with n hn hlog1 h
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have h1_le_γ : (1 : ℝ) ≤ (n : ℝ) ^ γ_cap := Real.one_le_rpow h1n hγ_cap_nn
    have ha : C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap + 1 ≤
        (C_cap + 1) * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap := by
      have h1m : 1 ≤ Real.log (n : ℝ) * (n : ℝ) ^ γ_cap :=
        one_le_mul_of_one_le_of_one_le hlog1 h1_le_γ
      linarith
    rw [show ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
        ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)) =
      (1 / 64) * (n : ℝ) ^ (θ₁ + θ₂) / (Real.log (n : ℝ)) ^ 2 by
        rw [Real.rpow_add hn_pos]; ring]
    refine (lt_div_iff₀ (by positivity : 0 < (Real.log (n : ℝ)) ^ 2)).mpr ?_
    have hL : 2 * (n : ℝ) ^ γ_Z * (C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap + 1) * (T_max₂ : ℝ) *
        (C_log * Real.log (n : ℝ)) ^ T_max₂ * (64 * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + 1)) *
        (Real.log (n : ℝ)) ^ 2 ≤
        C2 * ((Real.log (n : ℝ)) ^ (T_max₂ + T_max₄ + 4) * (n : ℝ) ^ (γ_Z + γ_cap)) := by
      have hm := mul_le_mul_of_nonneg_right ha (show (0 : ℝ) ≤ 2 * (n : ℝ) ^ γ_Z * (T_max₂ : ℝ) *
        (C_log * Real.log (n : ℝ)) ^ T_max₂ * (64 * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + 1)) *
        (Real.log (n : ℝ)) ^ 2 by positivity)
      have heq : (C_cap + 1) * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap *
          (2 * (n : ℝ) ^ γ_Z * (T_max₂ : ℝ) * (C_log * Real.log (n : ℝ)) ^ T_max₂ *
          (64 * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + 1)) * (Real.log (n : ℝ)) ^ 2) =
          C2 * ((Real.log (n : ℝ)) ^ (T_max₂ + T_max₄ + 4) * (n : ℝ) ^ (γ_Z + γ_cap)) := by
        dsimp only [C2]
        rw [Real.rpow_add hn_pos γ_Z γ_cap, mul_pow, mul_pow,
          show C_log ^ (T_max₂ + T_max₄ + 1) = C_log ^ T_max₂ * C_log ^ (T_max₄ + 1) by
            rw [← pow_add, Nat.add_assoc],
          show (Real.log (n : ℝ)) ^ (T_max₂ + T_max₄ + 4) =
            Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ T_max₂ *
            (Real.log (n : ℝ)) ^ (T_max₄ + 1) * (Real.log (n : ℝ)) ^ 2 by
            rw [← pow_succ', ← pow_add, ← pow_add]; congr 1; omega]
        ring
      linarith
    have hm := mul_lt_mul_of_pos_left h (show 0 < C2 by positivity)
    have hC2_ne : C2 ≠ 0 := by positivity
    rw [show C2 * (1 / (64 * C2) * (n : ℝ) ^ (θ₁ + θ₂)) = (1 / 64) * (n : ℝ) ^ (θ₁ + θ₂) by
      field_simp [hC2_ne]] at hm
    linarith
  have hV_ev : ∀ᶠ n : ℕ in Filter.atTop,
      ((n : ℝ) ^ (θ₃ / 3 - η) + 2 * (n : ℝ) ^ γ_Z + 2) *
        (512 * ((s₃ : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (2 * θ₃ / 3 + η₀)) *
          (C_log * Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 2)) <
        (1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ) := by
    have hmax_lt : (θ₃ / 3 - η) + (2 * θ₃ / 3 + η₀) < θ₃ := by linarith
    set C3 : ℝ := 5 * 512 * ((s₃ : ℝ) ^ ((1 : ℝ) / 3) + 1) * C_log ^ (T_max₄ + T_max₂ + 2)
    have hlt := eventually_polylog_rpow_lt (T_max₄ + T_max₂ + 3)
      (γ₁ := (θ₃ / 3 - η) + (2 * θ₃ / 3 + η₀)) (γ₂ := θ₃)
      (c := 1 / (8 * C3)) (by positivity) hmax_lt
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hlt] with n hn h
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (θ₃ / 3 - η) := Real.one_le_rpow h1n (by linarith)
    have hZ_le : (n : ℝ) ^ γ_Z ≤ (n : ℝ) ^ (θ₃ / 3 - η) :=
      Real.rpow_le_rpow_of_exponent_le h1n hγZ_lt.le
    have hb : (n : ℝ) ^ (θ₃ / 3 - η) + 2 * (n : ℝ) ^ γ_Z + 2 ≤ 5 * (n : ℝ) ^ (θ₃ / 3 - η) := by
      linarith
    refine (lt_div_iff₀ hlog_pos).mpr ?_
    have hL : ((n : ℝ) ^ (θ₃ / 3 - η) + 2 * (n : ℝ) ^ γ_Z + 2) *
        (512 * ((s₃ : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (2 * θ₃ / 3 + η₀)) *
          (C_log * Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 2)) * Real.log (n : ℝ) ≤
        C3 * ((Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 3) *
          (n : ℝ) ^ ((θ₃ / 3 - η) + (2 * θ₃ / 3 + η₀))) := by
      have hm := mul_le_mul hb
        (show (s₃ : ℝ) ^ ((1 : ℝ) / 3) ≤ (s₃ : ℝ) ^ ((1 : ℝ) / 3) + 1 by linarith)
        (by positivity) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_right hm (show (0 : ℝ) ≤ 512 * (n : ℝ) ^ (2 * θ₃ / 3 + η₀) *
        (C_log * Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 2) * Real.log (n : ℝ) by positivity)
      have heq : 5 * (n : ℝ) ^ (θ₃ / 3 - η) * ((s₃ : ℝ) ^ ((1 : ℝ) / 3) + 1) *
          (512 * (n : ℝ) ^ (2 * θ₃ / 3 + η₀) *
            (C_log * Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 2) * Real.log (n : ℝ)) =
          C3 * ((Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 3) *
            (n : ℝ) ^ ((θ₃ / 3 - η) + (2 * θ₃ / 3 + η₀))) := by
        rw [Real.rpow_add hn_pos (θ₃ / 3 - η), mul_pow,
          show (Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 3) =
            (Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 2) * Real.log (n : ℝ) by
              rw [show T_max₄ + T_max₂ + 3 = (T_max₄ + T_max₂ + 2) + 1 by omega, pow_succ]]
        dsimp only [C3]; ring
      linarith
    have hC3_ne : C3 ≠ 0 := by positivity
    have hm := mul_lt_mul_of_pos_left h (show 0 < C3 by positivity)
    rw [show C3 * (1 / (8 * C3) * (n : ℝ) ^ θ₃) = (1 / 8) * (n : ℝ) ^ θ₃ by
      field_simp [hC3_ne]] at hm
    linarith
  have hErr_ev : ∀ᶠ n : ℕ in Filter.atTop,
      ((2 + 8 * (n : ℝ) ^ (X_sh - 2 * θ₁)) * ((n : ℝ) ^ θ₁ * ((3 / θ₂) * (n : ℝ) ^ α)) +
        (2 + 8 * (n : ℝ) ^ (X_sh - 2 * θ₂)) * (((3 / θ₁) * (n : ℝ) ^ α) * (n : ℝ) ^ θ₂) +
        2 * (((3 / θ₁) * (n : ℝ) ^ α) * ((3 / θ₂) * (n : ℝ) ^ α)) +
        (n : ℝ) ^ (θ₁ + θ₂ - δ_rk)) *
        (256 * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 2)) <
      ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
        ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)) := by
    set γ_e := max (max (max (θ₁ + α) (X_sh - θ₁ + α)) (max (θ₂ + α) (X_sh - θ₂ + α)))
      (max (2 * α) (θ₁ + θ₂ - δ_rk))
    have hγe_lt : γ_e < θ₁ + θ₂ := by
      simp only [γ_e, max_lt_iff]
      exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
        ⟨by linarith, by linarith⟩⟩
    set C_e : ℝ := (10 * (3 / θ₂) + 10 * (3 / θ₁) + 2 * (3 / θ₁) * (3 / θ₂) + 1) *
      (256 * C_log ^ (T_max₄ + T_max₂ + 2))
    have hlt := eventually_polylog_rpow_lt (T_max₄ + T_max₂ + 4) (γ₁ := γ_e) (γ₂ := θ₁ + θ₂)
      (c := 1 / (64 * C_e)) (by positivity) hγe_lt
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hlt] with n hn h
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have ha1 : (n : ℝ) ^ (θ₁ + α) ≤ (n : ℝ) ^ γ_e := Real.rpow_le_rpow_of_exponent_le h1n
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
    have ha2 : (n : ℝ) ^ (X_sh - θ₁ + α) ≤ (n : ℝ) ^ γ_e := Real.rpow_le_rpow_of_exponent_le h1n
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
    have ha3 : (n : ℝ) ^ (θ₂ + α) ≤ (n : ℝ) ^ γ_e := Real.rpow_le_rpow_of_exponent_le h1n
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
    have ha4 : (n : ℝ) ^ (X_sh - θ₂ + α) ≤ (n : ℝ) ^ γ_e := Real.rpow_le_rpow_of_exponent_le h1n
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
    have ha5 : (n : ℝ) ^ (2 * α) ≤ (n : ℝ) ^ γ_e := Real.rpow_le_rpow_of_exponent_le h1n
      (le_trans (le_max_left _ _) (le_max_right _ _))
    have ha6 : (n : ℝ) ^ (θ₁ + θ₂ - δ_rk) ≤ (n : ℝ) ^ γ_e := Real.rpow_le_rpow_of_exponent_le h1n
      (le_trans (le_max_right _ _) (le_max_right _ _))
    have hr1 : (n : ℝ) ^ (X_sh - 2 * θ₁) * (n : ℝ) ^ θ₁ * (n : ℝ) ^ α =
        (n : ℝ) ^ (X_sh - θ₁ + α) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
    have hr2 : (n : ℝ) ^ (X_sh - 2 * θ₂) * (n : ℝ) ^ α * (n : ℝ) ^ θ₂ =
        (n : ℝ) ^ (X_sh - θ₂ + α) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
    have hr3 : (n : ℝ) ^ θ₁ * (n : ℝ) ^ α = (n : ℝ) ^ (θ₁ + α) := (Real.rpow_add hn_pos _ _).symm
    have hr4 : (n : ℝ) ^ α * (n : ℝ) ^ θ₂ = (n : ℝ) ^ (θ₂ + α) := by
      rw [← Real.rpow_add hn_pos, add_comm]
    have hr5 : (n : ℝ) ^ α * (n : ℝ) ^ α = (n : ℝ) ^ (2 * α) := by
      rw [← Real.rpow_add hn_pos, two_mul]
    have hsum_le :
        (2 + 8 * (n : ℝ) ^ (X_sh - 2 * θ₁)) * ((n : ℝ) ^ θ₁ * ((3 / θ₂) * (n : ℝ) ^ α)) +
        (2 + 8 * (n : ℝ) ^ (X_sh - 2 * θ₂)) * (((3 / θ₁) * (n : ℝ) ^ α) * (n : ℝ) ^ θ₂) +
        2 * (((3 / θ₁) * (n : ℝ) ^ α) * ((3 / θ₂) * (n : ℝ) ^ α)) +
        (n : ℝ) ^ (θ₁ + θ₂ - δ_rk) ≤
        (10 * (3 / θ₂) + 10 * (3 / θ₁) + 2 * (3 / θ₁) * (3 / θ₂) + 1) * (n : ℝ) ^ γ_e := by
      have c1 : (0 : ℝ) < 3 / θ₂ := by positivity
      have c2 : (0 : ℝ) < 3 / θ₁ := by positivity
      have e1 : (2 + 8 * (n : ℝ) ^ (X_sh - 2 * θ₁)) *
          ((n : ℝ) ^ θ₁ * ((3 / θ₂) * (n : ℝ) ^ α)) =
          (3 / θ₂) * (2 * ((n : ℝ) ^ θ₁ * (n : ℝ) ^ α) +
            8 * ((n : ℝ) ^ (X_sh - 2 * θ₁) * (n : ℝ) ^ θ₁ * (n : ℝ) ^ α)) := by ring
      have e2 : (2 + 8 * (n : ℝ) ^ (X_sh - 2 * θ₂)) *
          (((3 / θ₁) * (n : ℝ) ^ α) * (n : ℝ) ^ θ₂) =
          (3 / θ₁) * (2 * ((n : ℝ) ^ α * (n : ℝ) ^ θ₂) +
            8 * ((n : ℝ) ^ (X_sh - 2 * θ₂) * (n : ℝ) ^ α * (n : ℝ) ^ θ₂)) := by ring
      have e3 : 2 * (((3 / θ₁) * (n : ℝ) ^ α) * ((3 / θ₂) * (n : ℝ) ^ α)) =
          2 * (3 / θ₁) * (3 / θ₂) * ((n : ℝ) ^ α * (n : ℝ) ^ α) := by ring
      rw [e1, e2, e3, hr1, hr2, hr3, hr4, hr5]
      have m1 : (3 / θ₂) * (2 * (n : ℝ) ^ (θ₁ + α) + 8 * (n : ℝ) ^ (X_sh - θ₁ + α)) ≤
          10 * (3 / θ₂) * (n : ℝ) ^ γ_e := by
        have := mul_le_mul_of_nonneg_left (by linarith :
          2 * (n : ℝ) ^ (θ₁ + α) + 8 * (n : ℝ) ^ (X_sh - θ₁ + α) ≤ 10 * (n : ℝ) ^ γ_e) c1.le
        linarith
      have m2 : (3 / θ₁) * (2 * (n : ℝ) ^ (θ₂ + α) + 8 * (n : ℝ) ^ (X_sh - θ₂ + α)) ≤
          10 * (3 / θ₁) * (n : ℝ) ^ γ_e := by
        have := mul_le_mul_of_nonneg_left (by linarith :
          2 * (n : ℝ) ^ (θ₂ + α) + 8 * (n : ℝ) ^ (X_sh - θ₂ + α) ≤ 10 * (n : ℝ) ^ γ_e) c2.le
        linarith
      have m3 : 2 * (3 / θ₁) * (3 / θ₂) * (n : ℝ) ^ (2 * α) ≤
          2 * (3 / θ₁) * (3 / θ₂) * (n : ℝ) ^ γ_e :=
        mul_le_mul_of_nonneg_left ha5 (by positivity)
      linarith
    rw [show ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
        ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)) =
      (1 / 64) * (n : ℝ) ^ (θ₁ + θ₂) / (Real.log (n : ℝ)) ^ 2 by
        rw [Real.rpow_add hn_pos]; ring]
    refine (lt_div_iff₀ (by positivity : 0 < (Real.log (n : ℝ)) ^ 2)).mpr ?_
    have hmul := mul_le_mul_of_nonneg_right hsum_le (show (0 : ℝ) ≤
      256 * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 2) * (Real.log (n : ℝ)) ^ 2 by
        positivity)
    have hlt2 := mul_lt_mul_of_pos_left h (show 0 < C_e by positivity)
    have hCe_ne : C_e ≠ 0 := by positivity
    rw [show C_e * (1 / (64 * C_e) * (n : ℝ) ^ (θ₁ + θ₂)) = (1 / 64) * (n : ℝ) ^ (θ₁ + θ₂) by
      field_simp [hCe_ne]] at hlt2
    have hrew : (10 * (3 / θ₂) + 10 * (3 / θ₁) + 2 * (3 / θ₁) * (3 / θ₂) + 1) * (n : ℝ) ^ γ_e *
        (256 * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 2) * (Real.log (n : ℝ)) ^ 2) =
        C_e * ((Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 4) * (n : ℝ) ^ γ_e) := by
      rw [mul_pow, show (Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 4) =
        (Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 2) * (Real.log (n : ℝ)) ^ 2 by rw [← pow_add]]
      dsimp only [C_e]; ring
    linarith
  filter_upwards [hhalt_ev, hsurv_ev, hV_ev, hErr_ev] with n h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

private theorem close_B4_3D_sub4
    {α β τ θ₁ θ₂ θ₃ θ₄ η_V η δ_rk C_log X_0 X_sh : ℝ}
    {T_max₄ T_max₂ n H D₁ D₂ D₃ D₄ A₁ A₂ V₁_sh : ℕ}
    {a₁ a₂ : ℤ} {Z_sh : Finset ℤ} {P₁ P₂ : Finset ℕ} {M_sh : Finset (ℕ × ℕ)}
    (hθ₁_pos : 0 < θ₁) (hθ₂_pos : 0 < θ₂) (hClog : 0 < C_log)
    (hn : 4 ≤ n) (hlog1 : 1 ≤ Real.log (n : ℝ))
    (hX_0_eq : X_0 = 2 * β + τ - θ₄ - 2 * θ₃ / 3 + 4 * η_V)
    (hZ_pos : 1 ≤ Z_sh.card)
    (hV1sh_Z : (n : ℝ) ^ (θ₃ / 3 - η) < (Z_sh.card : ℝ) * (V₁_sh : ℝ))
    (hZ_pow : (Z_sh.card : ℝ) ≤ (n : ℝ) ^ (τ - θ₄ / 4 + η_V))
    (hZLab_r : ((Z_sh.card * ((2 * A₁ + 1) * (2 * A₂ + 1)) : ℕ) : ℝ) ≤
      9 * (n : ℝ) ^ (2 * β - 3 * θ₄ / 4 + 3 * η_V))
    (hP₁_sub : P₁ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁))
    (hP₂_sub : P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂))
    (hP₁_nd : ∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁) (hP₂_nd : ∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁)
    (hP₁_ge : (1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ) ≤ (P₁.card : ℝ))
    (hP₁_le : (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁)
    (hP₂_ge : (1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ) ≤ (P₂.card : ℝ))
    (hP₂_le : (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂)
    (hcap₁ : ∀ m : ℕ, 0 < m → m ≤ 6 * H → (P₁.filter fun p ↦ p ∣ m).card ≤ D₁)
    (hcap₂ : ∀ m : ℕ, 0 < m → m ≤ 6 * H → (P₂.filter fun p ↦ p ∣ m).card ≤ D₂)
    (hD₁_le : (D₁ : ℝ) ≤ (3 / θ₁) * (n : ℝ) ^ α) (hD₂_le : (D₂ : ℝ) ≤ (3 / θ₂) * (n : ℝ) ^ α)
    (hl1 : ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hl2 : ((Nat.log 2 D₂ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hl3 : ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hl4 : ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hMsh_lb : P₁.card * P₂.card ≤
      256 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * (Nat.log 2 D₃ + 1) ^ (T_max₂ + 1) * M_sh.card)
    (h9_n : (n : ℝ) ^ (X_0 + 2 * η) < (1 / 9) * (n : ℝ) ^ X_sh)
    (hErr_n : ((2 + 8 * (n : ℝ) ^ (X_sh - 2 * θ₁)) * ((n : ℝ) ^ θ₁ * ((3 / θ₂) * (n : ℝ) ^ α)) +
        (2 + 8 * (n : ℝ) ^ (X_sh - 2 * θ₂)) * (((3 / θ₁) * (n : ℝ) ^ α) * (n : ℝ) ^ θ₂) +
        2 * (((3 / θ₁) * (n : ℝ) ^ α) * ((3 / θ₂) * (n : ℝ) ^ α)) +
        (n : ℝ) ^ (θ₁ + θ₂ - δ_rk)) *
        (256 * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 2)) <
      ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
        ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)))
    (hrk_n : ∀ (A B D₁ D₂ : ℕ) (a₁ a₂ : ℤ) (P₁ P₂ : Finset ℕ) (D : Finset (ℤ × ℤ)),
      P₁ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁) →
      P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂) →
      (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁ → (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂ →
      (∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁) → (∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁) →
      (D₂ : ℝ) ≤ (3 / θ₂) * (n : ℝ) ^ α →
      ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
      ((Nat.log 2 D₂ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
      ((A * B : ℕ) : ℝ) ≤ (n : ℝ) ^ X_sh →
      D ⊆ nonAxisPrimDirs A B →
      (∀ d ∈ D, (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₁) →
      (∀ d ∈ D, (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₂) →
      ((∑ d ∈ D,
        (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
        (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) <
        (n : ℝ) ^ (θ₁ + θ₂ - δ_rk))
    (hBr4 : M_sh.card ≤
      (2 + 2 * ((2 * A₁ + 1) / (V₁_sh * (⌊(1 / 2 : ℝ) * (n : ℝ) ^ θ₁⌋₊ + 1))) *
          ((2 * A₂ + 1) / (V₁_sh * (⌊(1 / 2 : ℝ) * (n : ℝ) ^ θ₁⌋₊ + 1)))) * (P₁.card * D₂) +
      (2 + 2 * ((2 * A₁ + 1) / (V₁_sh * (⌊(1 / 2 : ℝ) * (n : ℝ) ^ θ₂⌋₊ + 1))) *
          ((2 * A₂ + 1) / (V₁_sh * (⌊(1 / 2 : ℝ) * (n : ℝ) ^ θ₂⌋₊ + 1)))) * (D₁ * P₂.card) +
      2 * (D₁ * D₂) +
      ∑ d ∈ (nonAxisPrimDirs ((2 * A₁ + 1) / V₁_sh) ((2 * A₂ + 1) / V₁_sh)).filter (fun d ↦
          0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ 2 * (3 * H)),
        (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
        (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card) :
    False := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  set L_a := 2 * A₁ + 1; set L_b := 2 * A₂ + 1
  set p₁_min := ⌊(1 / 2 : ℝ) * (n : ℝ) ^ θ₁⌋₊ + 1
  set p₂_min := ⌊(1 / 2 : ℝ) * (n : ℝ) ^ θ₂⌋₊ + 1
  have hp₁_min_gt : (1 / 2 : ℝ) * (n : ℝ) ^ θ₁ < (p₁_min : ℝ) := by
    dsimp only [p₁_min]; push_cast; exact Nat.lt_floor_add_one _
  have hp₂_min_gt : (1 / 2 : ℝ) * (n : ℝ) ^ θ₂ < (p₂_min : ℝ) := by
    dsimp only [p₂_min]; push_cast; exact Nat.lt_floor_add_one _
  have hAB_sh : (((L_a / V₁_sh) * (L_b / V₁_sh) : ℕ) : ℝ) ≤ (n : ℝ) ^ X_sh := by
    have h1 : (((L_a / V₁_sh) * (L_b / V₁_sh) : ℕ) : ℝ) ≤
        ((L_a * L_b : ℕ) : ℝ) / (V₁_sh : ℝ) ^ 2 := by
      rw [Nat.cast_mul, Nat.cast_mul]
      exact (mul_le_mul Nat.cast_div_le Nat.cast_div_le (by positivity) (by positivity)).trans_eq
        (by ring)
    have hZV_sq : (n : ℝ) ^ (2 * θ₃ / 3 - 2 * η) ≤ ((Z_sh.card : ℝ) * (V₁_sh : ℝ)) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hV1sh_Z.le 2
      rwa [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
        show (θ₃ / 3 - η) * ((2 : ℕ) : ℝ) = 2 * θ₃ / 3 - 2 * η by ring] at h
    have hZ_pos_r : (0 : ℝ) < (Z_sh.card : ℝ) := by exact_mod_cast hZ_pos
    have hV1sh_pos : (0 : ℝ) < (V₁_sh : ℝ) := by
      by_contra h0; push Not at h0
      have : (Z_sh.card : ℝ) * (V₁_sh : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hZ_pos_r.le h0
      linarith [show (0 : ℝ) < (n : ℝ) ^ (θ₃ / 3 - η) by positivity]
    have h2 : ((L_a * L_b : ℕ) : ℝ) / (V₁_sh : ℝ) ^ 2 =
        ((Z_sh.card : ℝ) ^ 2 * ((L_a * L_b : ℕ) : ℝ)) / ((Z_sh.card : ℝ) * (V₁_sh : ℝ)) ^ 2 := by
      field_simp
    have hnum : (Z_sh.card : ℝ) ^ 2 * ((L_a * L_b : ℕ) : ℝ) ≤
        9 * (n : ℝ) ^ (2 * β + τ - θ₄ + 4 * η_V) := by
      have h1' : (Z_sh.card : ℝ) * ((Z_sh.card * (L_a * L_b) : ℕ) : ℝ) ≤
          (n : ℝ) ^ (τ - θ₄ / 4 + η_V) * (9 * (n : ℝ) ^ (2 * β - 3 * θ₄ / 4 + 3 * η_V)) :=
        mul_le_mul hZ_pow hZLab_r (by positivity) (by positivity)
      have hL : (Z_sh.card : ℝ) * ((Z_sh.card * (L_a * L_b) : ℕ) : ℝ) =
          (Z_sh.card : ℝ) ^ 2 * ((L_a * L_b : ℕ) : ℝ) := by push_cast; ring
      rw [hL] at h1'
      refine h1'.trans_eq ?_
      rw [show (n : ℝ) ^ (τ - θ₄ / 4 + η_V) * (9 * (n : ℝ) ^ (2 * β - 3 * θ₄ / 4 + 3 * η_V)) =
        9 * ((n : ℝ) ^ (τ - θ₄ / 4 + η_V) * (n : ℝ) ^ (2 * β - 3 * θ₄ / 4 + 3 * η_V)) by ring,
        ← Real.rpow_add hn_pos]
      congr 2; ring
    have h3 : ((L_a * L_b : ℕ) : ℝ) / (V₁_sh : ℝ) ^ 2 ≤ 9 * (n : ℝ) ^ (X_0 + 2 * η) := by
      rw [h2]
      refine (div_le_div₀ (by positivity) hnum (by positivity) hZV_sq).trans_eq ?_
      rw [mul_div_assoc, ← Real.rpow_sub hn_pos]
      congr 2; rw [hX_0_eq]; ring
    have h9lt := mul_lt_mul_of_pos_left h9_n (by norm_num : (0 : ℝ) < 9)
    rw [show 9 * (1 / 9 * (n : ℝ) ^ X_sh) = (n : ℝ) ^ X_sh by ring] at h9lt
    exact (h1.trans h3).trans h9lt.le
  set D'_sh := (nonAxisPrimDirs (L_a / V₁_sh) (L_b / V₁_sh)).filter fun d ↦
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ 2 * (3 * H)
  have hD'_lt := hrk_n (L_a / V₁_sh) (L_b / V₁_sh) D₁ D₂ a₁ a₂ P₁ P₂ D'_sh
    hP₁_sub hP₂_sub hP₁_le hP₂_le hP₁_nd hP₂_nd hD₂_le hl1 hl2 hAB_sh
    (Finset.filter_subset _ _)
    (fun d hd ↦ by
      have heq : (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) =
          P₁.filter fun p ↦ p ∣ (a₁ * d.1 + a₂ * d.2).natAbs := by
        ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
      rw [heq]
      exact hcap₁ _ (Finset.mem_filter.mp hd).2.1
        (by have := (Finset.mem_filter.mp hd).2.2; omega))
    (fun d hd ↦ by
      have heq : (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) =
          P₂.filter fun p ↦ p ∣ (a₁ * d.1 + a₂ * d.2).natAbs := by
        ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
      rw [heq]
      exact hcap₂ _ (Finset.mem_filter.mp hd).2.1
        (by have := (Finset.mem_filter.mp hd).2.2; omega))
  clear hrk_n
  have hdiv_p : ∀ p_m : ℕ, ∀ θ_m : ℝ, (1 / 2 : ℝ) * (n : ℝ) ^ θ_m < (p_m : ℝ) →
      (((L_a / (V₁_sh * p_m)) * (L_b / (V₁_sh * p_m)) : ℕ) : ℝ) ≤
        4 * (n : ℝ) ^ (X_sh - 2 * θ_m) := by
    intro p_m θ_m hpm
    have h1 : (((L_a / (V₁_sh * p_m)) * (L_b / (V₁_sh * p_m)) : ℕ) : ℝ) ≤
        (((L_a / V₁_sh) * (L_b / V₁_sh) : ℕ) : ℝ) / (p_m : ℝ) ^ 2 := by
      rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.cast_mul, Nat.cast_mul]
      exact (mul_le_mul Nat.cast_div_le Nat.cast_div_le (by positivity) (by positivity)).trans_eq
        (by ring)
    have hpm2 : (1 / 4 : ℝ) * (n : ℝ) ^ (2 * θ_m) ≤ (p_m : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hpm.le 2
      rwa [mul_pow, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul hn_pos.le, show θ_m * ((2 : ℕ) : ℝ) = 2 * θ_m by ring] at h
    refine h1.trans ((div_le_div₀ (by positivity) hAB_sh (by positivity) hpm2).trans_eq ?_)
    rw [show (n : ℝ) ^ X_sh / ((1 / 4 : ℝ) * (n : ℝ) ^ (2 * θ_m)) =
      4 * ((n : ℝ) ^ X_sh / (n : ℝ) ^ (2 * θ_m)) by ring, ← Real.rpow_sub hn_pos]
  have hq1 := hdiv_p p₁_min θ₁ hp₁_min_gt
  have hq2 := hdiv_p p₂_min θ₂ hp₂_min_gt
  have hMsh_real : (M_sh.card : ℝ) ≤
      (2 + 8 * (n : ℝ) ^ (X_sh - 2 * θ₁)) * ((n : ℝ) ^ θ₁ * ((3 / θ₂) * (n : ℝ) ^ α)) +
      (2 + 8 * (n : ℝ) ^ (X_sh - 2 * θ₂)) * (((3 / θ₁) * (n : ℝ) ^ α) * (n : ℝ) ^ θ₂) +
      2 * (((3 / θ₁) * (n : ℝ) ^ α) * ((3 / θ₂) * (n : ℝ) ^ α)) +
      (n : ℝ) ^ (θ₁ + θ₂ - δ_rk) := by
    have hBr4_r : (M_sh.card : ℝ) ≤
        (2 + 2 * (((L_a / (V₁_sh * p₁_min)) * (L_b / (V₁_sh * p₁_min)) : ℕ) : ℝ)) *
          ((P₁.card : ℝ) * (D₂ : ℝ)) +
        (2 + 2 * (((L_a / (V₁_sh * p₂_min)) * (L_b / (V₁_sh * p₂_min)) : ℕ) : ℝ)) *
          ((D₁ : ℝ) * (P₂.card : ℝ)) +
        2 * ((D₁ : ℝ) * (D₂ : ℝ)) +
        ((∑ d ∈ D'_sh,
          (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
          (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) := by
      have h : (M_sh.card : ℝ) ≤
          (((2 + 2 * (L_a / (V₁_sh * p₁_min)) * (L_b / (V₁_sh * p₁_min))) * (P₁.card * D₂) +
            (2 + 2 * (L_a / (V₁_sh * p₂_min)) * (L_b / (V₁_sh * p₂_min))) * (D₁ * P₂.card) +
            2 * (D₁ * D₂) +
            ∑ d ∈ D'_sh,
              (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
              (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) :=
        Nat.cast_le.mpr hBr4
      refine h.trans_eq ?_
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring
    have h1 : (2 + 2 * (((L_a / (V₁_sh * p₁_min)) * (L_b / (V₁_sh * p₁_min)) : ℕ) : ℝ)) *
        ((P₁.card : ℝ) * (D₂ : ℝ)) ≤
        (2 + 8 * (n : ℝ) ^ (X_sh - 2 * θ₁)) * ((n : ℝ) ^ θ₁ * ((3 / θ₂) * (n : ℝ) ^ α)) := by
      have ha : 2 + 2 * (((L_a / (V₁_sh * p₁_min)) * (L_b / (V₁_sh * p₁_min)) : ℕ) : ℝ) ≤
          2 + 8 * (n : ℝ) ^ (X_sh - 2 * θ₁) := by linarith
      have hb : (P₁.card : ℝ) * (D₂ : ℝ) ≤ (n : ℝ) ^ θ₁ * ((3 / θ₂) * (n : ℝ) ^ α) :=
        mul_le_mul hP₁_le hD₂_le (Nat.cast_nonneg _) (by positivity)
      exact mul_le_mul ha hb (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
    have h2 : (2 + 2 * (((L_a / (V₁_sh * p₂_min)) * (L_b / (V₁_sh * p₂_min)) : ℕ) : ℝ)) *
        ((D₁ : ℝ) * (P₂.card : ℝ)) ≤
        (2 + 8 * (n : ℝ) ^ (X_sh - 2 * θ₂)) * (((3 / θ₁) * (n : ℝ) ^ α) * (n : ℝ) ^ θ₂) := by
      have ha : 2 + 2 * (((L_a / (V₁_sh * p₂_min)) * (L_b / (V₁_sh * p₂_min)) : ℕ) : ℝ) ≤
          2 + 8 * (n : ℝ) ^ (X_sh - 2 * θ₂) := by linarith
      have hb : (D₁ : ℝ) * (P₂.card : ℝ) ≤ ((3 / θ₁) * (n : ℝ) ^ α) * (n : ℝ) ^ θ₂ :=
        mul_le_mul hD₁_le hP₂_le (Nat.cast_nonneg _) (by positivity)
      exact mul_le_mul ha hb (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
    have h3 : 2 * ((D₁ : ℝ) * (D₂ : ℝ)) ≤
        2 * (((3 / θ₁) * (n : ℝ) ^ α) * ((3 / θ₂) * (n : ℝ) ^ α)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hD₁_le hD₂_le (Nat.cast_nonneg _) (by positivity))
        (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hK43 : ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ^ (T_max₄ + 1) *
      ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ^ (T_max₂ + 1) ≤
      (C_log * Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 2) := by
    have hm := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hl4 (T_max₄ + 1))
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hl3 (T_max₂ + 1)) (by positivity) (by positivity)
    rwa [← pow_add, show (T_max₄ + 1) + (T_max₂ + 1) = T_max₄ + T_max₂ + 2 by ring] at hm
  have hP12_ge := mul_le_mul hP₁_ge hP₂_ge (by positivity) (by positivity)
  have hMsh_lb_r : (P₁.card : ℝ) * (P₂.card : ℝ) ≤
      (M_sh.card : ℝ) * (256 * (((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ^ (T_max₄ + 1) *
        ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ^ (T_max₂ + 1))) := by
    have h : (P₁.card : ℝ) * (P₂.card : ℝ) ≤
        256 * ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ^ (T_max₄ + 1) *
          ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ^ (T_max₂ + 1) * (M_sh.card : ℝ) := by
      exact_mod_cast hMsh_lb
    linarith
  have hprod := mul_le_mul hMsh_real (mul_le_mul_of_nonneg_left hK43 (by norm_num :
    (0 : ℝ) ≤ 256)) (by positivity) (by positivity)
  linarith



private theorem close_B4_3D_four_way
    {α β τ θ₁ θ₂ θ₃ θ₄ η_V η δ_rk C_log X_0 X_sh γ_L γ_Z : ℝ}
    {T_max₄ T_max₂ n H D₁ D₂ D₃ D₄ A₁ A₂ A₃ V_sh : ℕ}
    {a₁ a₂ a₃ : ℤ} {Z_sh : Finset ℤ} {P₁ P₂ : Finset ℕ} {M_sh : Finset (ℕ × ℕ)}
    (hθ₁_pos : 0 < θ₁) (hθ₂_pos : 0 < θ₂) (hClog : 0 < C_log)
    (hn : 4 ≤ n) (hlog1 : 1 ≤ Real.log (n : ℝ))
    (hX_0_eq : X_0 = 2 * β + τ - θ₄ - 2 * θ₃ / 3 + 4 * η_V)
    (hA1 : 1 ≤ A₁) (hA2 : 1 ≤ A₂) (hZ_pos : 1 ≤ Z_sh.card)
    (hVsh_ge : 2 * Z_sh.card ≤ V_sh)
    (hVsh_gt : (n : ℝ) ^ (θ₃ / 3 - η) < ((V_sh - 2 * Z_sh.card : ℕ) : ℝ))
    (hZ_pow : (Z_sh.card : ℝ) ≤ (n : ℝ) ^ (τ - θ₄ / 4 + η_V))
    (hZ_γZ : (Z_sh.card : ℝ) ≤ (n : ℝ) ^ γ_Z)
    (hmax_sh : ((max (2 * A₁ + 1) (2 * A₂ + 1) : ℕ) : ℝ) ≤ 3 * (n : ℝ) ^ γ_L)
    (hZLab_r : ((Z_sh.card * ((2 * A₁ + 1) * (2 * A₂ + 1)) : ℕ) : ℝ) ≤
      9 * (n : ℝ) ^ (2 * β - 3 * θ₄ / 4 + 3 * η_V))
    (hP₁_sub : P₁ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁))
    (hP₂_sub : P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂))
    (hdisj12 : Disjoint P₁ P₂)
    (hP₁_pr : ∀ p ∈ P₁, Nat.Prime p) (hP₂_pr : ∀ p ∈ P₂, Nat.Prime p)
    (hP₁_nd : ∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁) (hP₂_nd : ∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁)
    (hP₁_ge : (1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ) ≤ (P₁.card : ℝ))
    (hP₁_le : (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁)
    (hP₂_ge : (1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ) ≤ (P₂.card : ℝ))
    (hP₂_le : (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂)
    (hsh_val : ∀ z ∈ Z_sh, ∀ u ∈ Finset.range (2 * A₁ + 1) ×ˢ Finset.range (2 * A₂ + 1),
      0 < (z + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).natAbs ∧
        (z + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).natAbs ≤ 3 * H)
    (hcap₁ : ∀ m : ℕ, 0 < m → m ≤ 6 * H → (P₁.filter fun p ↦ p ∣ m).card ≤ D₁)
    (hcap₂ : ∀ m : ℕ, 0 < m → m ≤ 6 * H → (P₂.filter fun p ↦ p ∣ m).card ≤ D₂)
    (hD₁_le : (D₁ : ℝ) ≤ (3 / θ₁) * (n : ℝ) ^ α) (hD₂_le : (D₂ : ℝ) ≤ (3 / θ₂) * (n : ℝ) ^ α)
    (hl1 : ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hl2 : ((Nat.log 2 D₂ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hl3 : ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hl4 : ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hno_ker : ∀ w : ℤ × ℤ × ℤ, w ≠ (0, 0, 0) →
      w.1.natAbs ≤ A₁ → w.2.1.natAbs ≤ A₂ → w.2.2.natAbs ≤ A₃ →
      a₁ * w.1 + a₂ * w.2.1 + a₃ * w.2.2 ≠ 0)
    (hMsh_sub : M_sh ⊆ P₁ ×ˢ P₂)
    (hMsh_sol : ∀ pq ∈ M_sh, V_sh ≤ ((Z_sh ×ˢ
        (Finset.range (2 * A₁ + 1) ×ˢ Finset.range (2 * A₂ + 1))).filter fun zu ↦
      (pq.1 : ℤ) ∣ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ) ∧
      (pq.2 : ℤ) ∣ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ)).card)
    (hMsh_lb : P₁.card * P₂.card ≤
      256 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * (Nat.log 2 D₃ + 1) ^ (T_max₂ + 1) * M_sh.card)
    (hV13_n : (n : ℝ) ^ γ_Z < (1 / 6) * (n : ℝ) ^ (θ₃ / 3 - η))
    (hPack_n : (n : ℝ) ^ (2 * β - 3 * θ₄ / 4 + 3 * η_V) <
      (1 / 144) * (n : ℝ) ^ (θ₁ + θ₂ + θ₃ / 3 - η))
    (hStep_n : (n : ℝ) ^ (γ_L + γ_Z) < (1 / 12) * (n : ℝ) ^ (θ₁ + θ₂ + θ₃ / 3 - η))
    (h9_n : (n : ℝ) ^ (X_0 + 2 * η) < (1 / 9) * (n : ℝ) ^ X_sh)
    (hErr_n : ((2 + 8 * (n : ℝ) ^ (X_sh - 2 * θ₁)) * ((n : ℝ) ^ θ₁ * ((3 / θ₂) * (n : ℝ) ^ α)) +
        (2 + 8 * (n : ℝ) ^ (X_sh - 2 * θ₂)) * (((3 / θ₁) * (n : ℝ) ^ α) * (n : ℝ) ^ θ₂) +
        2 * (((3 / θ₁) * (n : ℝ) ^ α) * ((3 / θ₂) * (n : ℝ) ^ α)) +
        (n : ℝ) ^ (θ₁ + θ₂ - δ_rk)) *
        (256 * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 2)) <
      ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
        ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)))
    (hrk_n : ∀ (A B D₁ D₂ : ℕ) (a₁ a₂ : ℤ) (P₁ P₂ : Finset ℕ) (D : Finset (ℤ × ℤ)),
      P₁ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁) →
      P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂) →
      (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁ → (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂ →
      (∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁) → (∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁) →
      (D₂ : ℝ) ≤ (3 / θ₂) * (n : ℝ) ^ α →
      ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
      ((Nat.log 2 D₂ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
      ((A * B : ℕ) : ℝ) ≤ (n : ℝ) ^ X_sh →
      D ⊆ nonAxisPrimDirs A B →
      (∀ d ∈ D, (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₁) →
      (∀ d ∈ D, (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₂) →
      ((∑ d ∈ D,
        (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
        (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) <
        (n : ℝ) ^ (θ₁ + θ₂ - δ_rk)) :
    False := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  set L_a := 2 * A₁ + 1; set L_b := 2 * A₂ + 1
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
  -- Apply `sliced_four_way_pair_classification_nonzero` to M_sh on Z_sh ×ˢ B₂_sh!
  have h4way := sliced_four_way_pair_classification_nonzero (H := 3 * H)
    (by omega : 1 ≤ L_a) (by omega : 1 ≤ L_b) hZ_pos hVsh_ge (Nat.succ_pos _) (Nat.succ_pos _)
    hdisj12 hP₁_pr hP₂_pr hP₁_min hP₂_min hP₁_nd hP₂_nd hsh_val
    (fun m hm0 hmle ↦ hcap₁ m hm0 (by omega)) (fun m hm0 hmle ↦ hcap₂ m hm0 (by omega))
    hMsh_sub hMsh_sol
  dsimp only at h4way
  set V_sl := (V_sh + Z_sh.card - 1) / Z_sh.card
  set V₁_sh := V_sl - 1
  have hV1sh_Z : (n : ℝ) ^ (θ₃ / 3 - η) < (Z_sh.card : ℝ) * (V₁_sh : ℝ) := by
    have hnat : V_sh - 2 * Z_sh.card < Z_sh.card * V₁_sh := by
      have hdm := Nat.div_add_mod (V_sh + Z_sh.card - 1) Z_sh.card
      change Z_sh.card * V_sl + (V_sh + Z_sh.card - 1) % Z_sh.card = V_sh + Z_sh.card - 1 at hdm
      have hml := Nat.mod_lt (V_sh + Z_sh.card - 1) (by omega : 0 < Z_sh.card)
      have hVsl : 2 ≤ V_sl := by
        have h1 : V_sh ≤ V_sl * Z_sh.card := by rw [mul_comm] at hdm; omega
        by_contra hlt; have : V_sl ≤ 1 := by omega
        have := Nat.mul_le_mul_right Z_sh.card this; omega
      have hsub : Z_sh.card * V_sl = Z_sh.card * V₁_sh + Z_sh.card := by
        rw [show V_sl = V₁_sh + 1 by omega, mul_add, mul_one]
      omega
    exact hVsh_gt.trans (by exact_mod_cast hnat)
  rcases h4way with hBr1 | hBr2 | hBr3 | hBr4
  · -- Subbranch 1: non-collinear packing V_sh * (p₁_min * p₂_min) ≤ 4 * (Z_sh.card * (L_a * L_b))
    have hLHS : (1 / 4 : ℝ) * (n : ℝ) ^ (θ₁ + θ₂ + θ₃ / 3 - η) <
        (V_sh : ℝ) * ((p₁_min : ℝ) * (p₂_min : ℝ)) := by
      have hVsh_gt0 : (n : ℝ) ^ (θ₃ / 3 - η) < (V_sh : ℝ) :=
        hVsh_gt.trans_le (Nat.cast_le.mpr (Nat.sub_le _ _))
      have hm := mul_lt_mul'' hVsh_gt0
        (mul_lt_mul'' hp₁_min_gt hp₂_min_gt (by positivity) (by positivity))
        (by positivity) (by positivity)
      rwa [show (n : ℝ) ^ (θ₃ / 3 - η) *
          ((1 / 2 : ℝ) * (n : ℝ) ^ θ₁ * ((1 / 2 : ℝ) * (n : ℝ) ^ θ₂)) =
        (1 / 4 : ℝ) * ((n : ℝ) ^ (θ₃ / 3 - η) * (n : ℝ) ^ θ₁ * (n : ℝ) ^ θ₂) by ring,
        ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
        show θ₃ / 3 - η + θ₁ + θ₂ = θ₁ + θ₂ + θ₃ / 3 - η by ring] at hm
    have hRHS : (V_sh : ℝ) * ((p₁_min : ℝ) * (p₂_min : ℝ)) ≤
        36 * (n : ℝ) ^ (2 * β - 3 * θ₄ / 4 + 3 * η_V) := by
      have h1 : (V_sh : ℝ) * ((p₁_min : ℝ) * (p₂_min : ℝ)) ≤
          4 * ((Z_sh.card * (L_a * L_b) : ℕ) : ℝ) := by exact_mod_cast hBr1
      linarith
    have hlt := mul_lt_mul_of_pos_left hPack_n (by norm_num : (0 : ℝ) < 36)
    rw [show 36 * (1 / 144 * (n : ℝ) ^ (θ₁ + θ₂ + θ₃ / 3 - η)) =
      (1 / 4) * (n : ℝ) ^ (θ₁ + θ₂ + θ₃ / 3 - η) by ring] at hlt
    linarith
  · -- Subbranch 2: 2D kernel in B₂_sh / V₁_sh contradicts hno_ker since 3 ≤ V₁_sh!
    rcases hBr2 with ⟨dk, hprim_d, hdk1, hdk2, hker_eq⟩
    have hV1sh_ge3 : 3 ≤ V₁_sh := by
      have h3 : 3 * (Z_sh.card : ℝ) < (Z_sh.card : ℝ) * (V₁_sh : ℝ) := by
        have hlt := mul_lt_mul_of_pos_left hV13_n (by norm_num : (0 : ℝ) < 6)
        rw [show 6 * (1 / 6 * (n : ℝ) ^ (θ₃ / 3 - η)) = (n : ℝ) ^ (θ₃ / 3 - η) by ring] at hlt
        linarith
      have h3' : (3 : ℝ) < (V₁_sh : ℝ) := by
        have : (0 : ℝ) < (Z_sh.card : ℝ) := by exact_mod_cast hZ_pos
        nlinarith
      have : 3 < V₁_sh := by exact_mod_cast h3'
      omega
    have hw1 : dk.1.natAbs ≤ A₁ := by
      have : 3 * dk.1.natAbs ≤ V₁_sh * dk.1.natAbs := Nat.mul_le_mul_right _ hV1sh_ge3
      omega
    have hw2 : dk.2.natAbs ≤ A₂ := by
      have : 3 * dk.2.natAbs ≤ V₁_sh * dk.2.natAbs := Nat.mul_le_mul_right _ hV1sh_ge3
      omega
    have hw_ne : (dk.1, dk.2, (0 : ℤ)) ≠ (0, 0, 0) := fun h0 ↦ by
      have e1 : dk.1 = 0 := congrArg Prod.fst h0
      have e2 : dk.2 = 0 := congrArg (fun p ↦ p.2.1) h0
      rcases hprim_d.2 with h | ⟨_, h⟩ <;> omega
    exact hno_ker (dk.1, dk.2, 0) hw_ne hw1 hw2 (by simp) (by dsimp only; linarith)
  · -- Subbranch 3: V₁_sh * (p₁_min * p₂_min) < max L_a L_b
    have hmul : (Z_sh.card : ℝ) * ((V₁_sh : ℝ) * ((p₁_min : ℝ) * (p₂_min : ℝ))) <
        (Z_sh.card : ℝ) * ((max L_a L_b : ℕ) : ℝ) :=
      mul_lt_mul_of_pos_left (by exact_mod_cast hBr3) (by exact_mod_cast hZ_pos)
    have hLHS : (1 / 4 : ℝ) * (n : ℝ) ^ (θ₁ + θ₂ + θ₃ / 3 - η) <
        (Z_sh.card : ℝ) * ((V₁_sh : ℝ) * ((p₁_min : ℝ) * (p₂_min : ℝ))) := by
      have hm := mul_lt_mul'' hV1sh_Z
        (mul_lt_mul'' hp₁_min_gt hp₂_min_gt (by positivity) (by positivity))
        (by positivity) (by positivity)
      rw [show (n : ℝ) ^ (θ₃ / 3 - η) *
          ((1 / 2 : ℝ) * (n : ℝ) ^ θ₁ * ((1 / 2 : ℝ) * (n : ℝ) ^ θ₂)) =
          (1 / 4 : ℝ) * ((n : ℝ) ^ (θ₃ / 3 - η) * (n : ℝ) ^ θ₁ * (n : ℝ) ^ θ₂) by ring,
        ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
        show θ₃ / 3 - η + θ₁ + θ₂ = θ₁ + θ₂ + θ₃ / 3 - η by ring] at hm
      linarith
    have hRHS : (Z_sh.card : ℝ) * ((max L_a L_b : ℕ) : ℝ) ≤ 3 * (n : ℝ) ^ (γ_L + γ_Z) := by
      have hm := mul_le_mul hZ_γZ hmax_sh (by positivity) (by positivity)
      rwa [show (n : ℝ) ^ γ_Z * (3 * (n : ℝ) ^ γ_L) = 3 * ((n : ℝ) ^ γ_L * (n : ℝ) ^ γ_Z) by ring,
        ← Real.rpow_add hn_pos] at hm
    have hlt := mul_lt_mul_of_pos_left hStep_n (by norm_num : (0 : ℝ) < 3)
    rw [show 3 * (1 / 12 * (n : ℝ) ^ (θ₁ + θ₂ + θ₃ / 3 - η)) =
      (1 / 4) * (n : ℝ) ^ (θ₁ + θ₂ + θ₃ / 3 - η) by ring] at hlt
    linarith
  · exact close_B4_3D_sub4 hθ₁_pos hθ₂_pos hClog hn hlog1 hX_0_eq hZ_pos hV1sh_Z hZ_pow hZLab_r
      hP₁_sub hP₂_sub hP₁_nd hP₂_nd hP₁_ge hP₁_le hP₂_ge hP₂_le hcap₁ hcap₂ hD₁_le hD₂_le
      hl1 hl2 hl3 hl4 hMsh_lb h9_n hErr_n hrk_n hBr4

private theorem close_B4_3D_body
    {α β τ θ₁ θ₂ θ₃ θ₄ η_V η η₀ δ_rk C_log X_0 X_sh γ_L γ_Z γ_cap C_cap : ℝ}
    {T_max₄ T_max₂ s₃ r₁ n L₁ L₂ L₃ H D₁ D₂ D₃ D₄ V : ℕ}
    {a₁ a₂ a₃ : ℤ} {P₁ P₂ P₃ : Finset ℕ} {M₁_3D : Finset (ℕ × ℕ × ℕ)}
    (hθ₁_pos : 0 < θ₁) (hθ₂_pos : 0 < θ₂) (_hθ₃_pos : 0 < θ₃) (_hβ : 0 < β) (hClog : 0 < C_log)
    (hCcap_pos : 0 < C_cap)
    (hn : 4 ≤ n) (hlog1 : 1 ≤ Real.log (n : ℝ))
    (hX_0_eq : X_0 = 2 * β + τ - θ₄ - 2 * θ₃ / 3 + 4 * η_V)
    (hγ_L_eq : γ_L = max (β - θ₄ / 4 + η_V) 0)
    (hγ_Z_eq : γ_Z = max (τ - θ₄ / 4 + η_V) 0)
    (hγ_cap_eq : γ_cap = max (max (2 * α + γ_L) (θ₁ + α)) (max (θ₁ / 2 + θ₂) (θ₁ / 2 + γ_L)))
    (hC_cap_eq : C_cap = (1 + 2 * 3) * (3 / θ₁) * (3 / θ₂) +
      C_log * (4 * (3 / θ₂) + (2 + 4 * 3) * Real.sqrt (2 * (r₁ : ℝ))))
    (hA1 : 1 ≤ (L₁ - 1) / (V - 1)) (hA2 : 1 ≤ (L₂ - 1) / (V - 1)) (hA3 : 1 ≤ (L₃ - 1) / (V - 1))
    (hV2 : 2 ≤ V) (hV1_gt : (n : ℝ) ^ (θ₄ / 4 - η_V) < ((V - 1 : ℕ) : ℝ))
    (hL₁_le : (L₁ : ℝ) ≤ (n : ℝ) ^ β) (hL₂_le : (L₂ : ℝ) ≤ (n : ℝ) ^ β)
    (hL₃_le : (L₃ : ℝ) ≤ (n : ℝ) ^ τ)
    (hL123_le : ((L₁ * L₂ * L₃ : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β))
    (hP₁_sub : P₁ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁))
    (hP₂_sub : P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂))
    (hP₃_sub : P₃ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₃))
    (hdisj12 : Disjoint P₁ P₂)
    (hP₁_nd : ∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁) (hP₂_nd : ∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁)
    (hP₃_nd : ∀ p ∈ P₃, ¬ (p : ℤ) ∣ a₁)
    (hP₁_ge : (1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ) ≤ (P₁.card : ℝ))
    (hP₁_le : (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁)
    (hP₂_ge : (1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ) ≤ (P₂.card : ℝ))
    (hP₂_le : (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂)
    (hP₃_ge : (1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ) ≤ (P₃.card : ℝ))
    (hP₃_le : (P₃.card : ℝ) ≤ (n : ℝ) ^ θ₃)
    (hsh_val : ∀ z ∈ (Finset.Icc 1 ((L₃ - 1) / (V - 1))).image
        fun z : ℕ ↦ a₃ * (z : ℤ) - a₁ * (((L₁ - 1) / (V - 1) : ℕ) : ℤ) -
          a₂ * (((L₂ - 1) / (V - 1) : ℕ) : ℤ),
      ∀ u ∈ Finset.range (2 * ((L₁ - 1) / (V - 1)) + 1) ×ˢ
        Finset.range (2 * ((L₂ - 1) / (V - 1)) + 1),
      0 < (z + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).natAbs ∧
        (z + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).natAbs ≤ 3 * H)
    (hcap₁ : ∀ m : ℕ, 0 < m → m ≤ 6 * H → (P₁.filter fun p ↦ p ∣ m).card ≤ D₁)
    (hcap₂ : ∀ m : ℕ, 0 < m → m ≤ 6 * H → (P₂.filter fun p ↦ p ∣ m).card ≤ D₂)
    (hcap₃ : ∀ m : ℕ, 0 < m → m ≤ 6 * H → (P₃.filter fun p ↦ p ∣ m).card ≤ D₃)
    (hD₁_le : (D₁ : ℝ) ≤ (3 / θ₁) * (n : ℝ) ^ α) (hD₂_le : (D₂ : ℝ) ≤ (3 / θ₂) * (n : ℝ) ^ α)
    (hD₃_le : (D₃ : ℝ) ≤ (3 / θ₃) * (n : ℝ) ^ α)
    (hl1 : ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hl2 : ((Nat.log 2 D₂ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hl3 : ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hl4 : ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hno_ker : ∀ w : ℤ × ℤ × ℤ, w ≠ (0, 0, 0) →
      w.1.natAbs ≤ (L₁ - 1) / (V - 1) → w.2.1.natAbs ≤ (L₂ - 1) / (V - 1) →
      w.2.2.natAbs ≤ (L₃ - 1) / (V - 1) → a₁ * w.1 + a₂ * w.2.1 + a₃ * w.2.2 ≠ 0)
    (hM_sub : M₁_3D ⊆ P₁ ×ˢ (P₂ ×ˢ P₃))
    (hM_cov : ∀ e ∈ M₁_3D, ∃ zu ∈ ((Finset.Icc 1 ((L₃ - 1) / (V - 1))).image
        fun z : ℕ ↦ a₃ * (z : ℤ) - a₁ * (((L₁ - 1) / (V - 1) : ℕ) : ℤ) -
          a₂ * (((L₂ - 1) / (V - 1) : ℕ) : ℤ)) ×ˢ
        (Finset.range (2 * ((L₁ - 1) / (V - 1)) + 1) ×ˢ
          Finset.range (2 * ((L₂ - 1) / (V - 1)) + 1)),
      (e.1 : ℤ) ∣ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ) ∧
      (e.2.1 : ℤ) ∣ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ) ∧
      (e.2.2 : ℤ) ∣ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ))
    (hM_lb : P₁.card * P₂.card * P₃.card ≤ 64 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * M₁_3D.card)
    (hhalt_n : 9 * (n : ℝ) ^ (2 * β) * ((3 / θ₃) * (n : ℝ) ^ α) * ((n : ℝ) ^ (-η₀)) ^ T_max₂ < 1)
    (hsurv_n : 2 * (n : ℝ) ^ γ_Z * (C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap + 1) *
        (T_max₂ : ℝ) * (C_log * Real.log (n : ℝ)) ^ T_max₂ *
        (64 * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + 1)) <
      ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
        ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)))
    (hV_n : ((n : ℝ) ^ (θ₃ / 3 - η) + 2 * (n : ℝ) ^ γ_Z + 2) *
        (512 * ((s₃ : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (2 * θ₃ / 3 + η₀)) *
          (C_log * Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 2)) <
      (1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ))
    (hErr_n : ((2 + 8 * (n : ℝ) ^ (X_sh - 2 * θ₁)) * ((n : ℝ) ^ θ₁ * ((3 / θ₂) * (n : ℝ) ^ α)) +
        (2 + 8 * (n : ℝ) ^ (X_sh - 2 * θ₂)) * (((3 / θ₁) * (n : ℝ) ^ α) * (n : ℝ) ^ θ₂) +
        2 * (((3 / θ₁) * (n : ℝ) ^ α) * ((3 / θ₂) * (n : ℝ) ^ α)) +
        (n : ℝ) ^ (θ₁ + θ₂ - δ_rk)) *
        (256 * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 2)) <
      ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
        ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)))
    (hV13_n : (n : ℝ) ^ γ_Z < (1 / 6) * (n : ℝ) ^ (θ₃ / 3 - η))
    (hPack_n : (n : ℝ) ^ (2 * β - 3 * θ₄ / 4 + 3 * η_V) <
      (1 / 144) * (n : ℝ) ^ (θ₁ + θ₂ + θ₃ / 3 - η))
    (hStep_n : (n : ℝ) ^ (γ_L + γ_Z) < (1 / 12) * (n : ℝ) ^ (θ₁ + θ₂ + θ₃ / 3 - η))
    (h9_n : (n : ℝ) ^ (X_0 + 2 * η) < (1 / 9) * (n : ℝ) ^ X_sh)
    (hs3_n : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ 18 * (n : ℝ) ^ (2 * β) →
      ((scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₃)).filter fun p ↦ p ∣ m).card ≤ s₃)
    (hr1_n : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ 3 * (n : ℝ) ^ β →
      ((scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁)).filter fun p ↦ p ∣ m).card ≤ r₁)
    (hrk_n : ∀ (A B D₁ D₂ : ℕ) (a₁ a₂ : ℤ) (P₁ P₂ : Finset ℕ) (D : Finset (ℤ × ℤ)),
      P₁ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁) →
      P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂) →
      (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁ → (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂ →
      (∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁) → (∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁) →
      (D₂ : ℝ) ≤ (3 / θ₂) * (n : ℝ) ^ α →
      ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
      ((Nat.log 2 D₂ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
      ((A * B : ℕ) : ℝ) ≤ (n : ℝ) ^ X_sh →
      D ⊆ nonAxisPrimDirs A B →
      (∀ d ∈ D, (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₁) →
      (∀ d ∈ D, (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₂) →
      ((∑ d ∈ D,
        (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
        (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) <
        (n : ℝ) ^ (θ₁ + θ₂ - δ_rk)) :
    False := by
  set V₁ := V - 1; set A₁ := (L₁ - 1) / V₁; set A₂ := (L₂ - 1) / V₁; set A₃ := (L₃ - 1) / V₁
  set Z_sh : Finset ℤ :=
    (Finset.Icc 1 A₃).image fun z : ℕ ↦ a₃ * (z : ℤ) - a₁ * (A₁ : ℤ) - a₂ * (A₂ : ℤ)
  set B₂_sh := Finset.range (2 * A₁ + 1) ×ˢ Finset.range (2 * A₂ + 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  set L_a := 2 * A₁ + 1; set L_b := 2 * A₂ + 1
  let f_sh : ℤ × (ℕ × ℕ) → ℤ := fun zu ↦ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ)
  have hZ_pos : 1 ≤ Z_sh.card :=
    Finset.card_pos.mpr ⟨_, Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hA3⟩, rfl⟩⟩
  have hZ_le_A3 : Z_sh.card ≤ A₃ :=
    Finset.card_image_le.trans (by rw [Nat.card_Icc]; omega)
  have hLa_le : L_a ≤ 3 * A₁ := by omega
  have hLb_le : L_b ≤ 3 * A₂ := by omega
  have hA1_r : (A₁ : ℝ) ≤ (L₁ : ℝ) / (V₁ : ℝ) :=
    (Nat.cast_div_le : ((L₁ - 1) / V₁ : ℕ) ≤ ((L₁ - 1 : ℕ) : ℝ) / (V₁ : ℝ)).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le L₁ 1)) (Nat.cast_nonneg _))
  have hA2_r : (A₂ : ℝ) ≤ (L₂ : ℝ) / (V₁ : ℝ) :=
    (Nat.cast_div_le : ((L₂ - 1) / V₁ : ℕ) ≤ ((L₂ - 1 : ℕ) : ℝ) / (V₁ : ℝ)).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le L₂ 1)) (Nat.cast_nonneg _))
  have hA3_r : (A₃ : ℝ) ≤ (L₃ : ℝ) / (V₁ : ℝ) :=
    (Nat.cast_div_le : ((L₃ - 1) / V₁ : ℕ) ≤ ((L₃ - 1 : ℕ) : ℝ) / (V₁ : ℝ)).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le L₃ 1)) (Nat.cast_nonneg _))
  have hV1_pos : (0 : ℝ) < (V₁ : ℝ) := lt_trans (by positivity) hV1_gt
  have hZ_r : (Z_sh.card : ℝ) ≤ (L₃ : ℝ) / (V₁ : ℝ) := (Nat.cast_le.mpr hZ_le_A3).trans hA3_r
  have hZ_pow : (Z_sh.card : ℝ) ≤ (n : ℝ) ^ (τ - θ₄ / 4 + η_V) :=
    hZ_r.trans ((div_le_div₀ (by positivity) hL₃_le (by positivity) hV1_gt.le).trans_eq
      (by rw [← Real.rpow_sub hn_pos]; congr 1; ring))
  have hZ_γZ : (Z_sh.card : ℝ) ≤ (n : ℝ) ^ γ_Z :=
    hZ_pow.trans (Real.rpow_le_rpow_of_exponent_le h1n (by rw [hγ_Z_eq]; exact le_max_left _ _))
  have hLa_r : (L_a : ℝ) ≤ 3 * (L₁ : ℝ) / (V₁ : ℝ) :=
    ((by exact_mod_cast hLa_le : (L_a : ℝ) ≤ 3 * (A₁ : ℝ)).trans
      (mul_le_mul_of_nonneg_left hA1_r (by norm_num))).trans_eq (by ring)
  have hLb_r : (L_b : ℝ) ≤ 3 * (L₂ : ℝ) / (V₁ : ℝ) :=
    ((by exact_mod_cast hLb_le : (L_b : ℝ) ≤ 3 * (A₂ : ℝ)).trans
      (mul_le_mul_of_nonneg_left hA2_r (by norm_num))).trans_eq (by ring)
  have hmax_sh : ((max L_a L_b : ℕ) : ℝ) ≤ 3 * (n : ℝ) ^ γ_L := by
    have hγ_le : (n : ℝ) ^ (β - θ₄ / 4 + η_V) ≤ (n : ℝ) ^ γ_L :=
      Real.rpow_le_rpow_of_exponent_le h1n (by rw [hγ_L_eq]; exact le_max_left _ _)
    have h1 : (L_a : ℝ) ≤ 3 * (n : ℝ) ^ γ_L := by
      have ha : (L₁ : ℝ) / (V₁ : ℝ) ≤ (n : ℝ) ^ (β - θ₄ / 4 + η_V) :=
        (div_le_div₀ (by positivity) hL₁_le (by positivity) hV1_gt.le).trans_eq
          (by rw [← Real.rpow_sub hn_pos]; congr 1; ring)
      have hb := ha.trans hγ_le
      linarith [show 3 * (L₁ : ℝ) / (V₁ : ℝ) = 3 * ((L₁ : ℝ) / (V₁ : ℝ)) by ring]
    have h2 : (L_b : ℝ) ≤ 3 * (n : ℝ) ^ γ_L := by
      have ha : (L₂ : ℝ) / (V₁ : ℝ) ≤ (n : ℝ) ^ (β - θ₄ / 4 + η_V) :=
        (div_le_div₀ (by positivity) hL₂_le (by positivity) hV1_gt.le).trans_eq
          (by rw [← Real.rpow_sub hn_pos]; congr 1; ring)
      have hb := ha.trans hγ_le
      linarith [show 3 * (L₂ : ℝ) / (V₁ : ℝ) = 3 * ((L₂ : ℝ) / (V₁ : ℝ)) by ring]
    rw [Nat.cast_max]; exact max_le h1 h2
  have hL12_le : ((L₁ * L₂ : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β) := by
    have : 1 ≤ L₃ := by
      by_contra h0; have : L₃ = 0 := by omega
      have : A₃ = 0 := by dsimp only [A₃]; rw [this]; simp
      omega
    exact (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ this)).trans hL123_le
  have hLab_r : ((L_a * L_b : ℕ) : ℝ) ≤ 9 * ((L₁ * L₂ : ℕ) : ℝ) / (V₁ : ℝ) ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_mul]
    exact (mul_le_mul hLa_r hLb_r (by positivity) (by positivity)).trans_eq (by ring)
  have hV1_ge1 : (1 : ℝ) ≤ (V₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ V₁)
  have hLab_2β : ((L_a * L_b : ℕ) : ℝ) ≤ 9 * (n : ℝ) ^ (2 * β) := by
    have h1 : 9 * ((L₁ * L₂ : ℕ) : ℝ) / (V₁ : ℝ) ^ 2 ≤ 9 * ((L₁ * L₂ : ℕ) : ℝ) :=
      div_le_self (by positivity) (one_le_pow₀ hV1_ge1)
    exact hLab_r.trans (h1.trans (mul_le_mul_of_nonneg_left hL12_le (by norm_num)))
  have hZLab_r : ((Z_sh.card * (L_a * L_b) : ℕ) : ℝ) ≤
      9 * (n : ℝ) ^ (2 * β - 3 * θ₄ / 4 + 3 * η_V) := by
    rw [Nat.cast_mul]
    have h1 := mul_le_mul hZ_r hLab_r (by positivity) (by positivity)
    have hrew : (L₃ : ℝ) / (V₁ : ℝ) * (9 * ((L₁ * L₂ : ℕ) : ℝ) / (V₁ : ℝ) ^ 2) =
        9 * ((L₁ * L₂ * L₃ : ℕ) : ℝ) / (V₁ : ℝ) ^ 3 := by push_cast; ring
    rw [hrew] at h1
    have hV3 : (n : ℝ) ^ (3 * θ₄ / 4 - 3 * η_V) ≤ (V₁ : ℝ) ^ 3 := by
      have h := pow_le_pow_left₀ (by positivity) hV1_gt.le 3
      rwa [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
        show (θ₄ / 4 - η_V) * ((3 : ℕ) : ℝ) = 3 * θ₄ / 4 - 3 * η_V by ring] at h
    exact h1.trans ((div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hL123_le (by norm_num)) (by positivity) hV3).trans_eq
      (by rw [mul_div_assoc, ← Real.rpow_sub hn_pos]; congr 2; ring))
  have hP₁_pr : ∀ p ∈ P₁, Nat.Prime p := fun p hp ↦ mem_scaledPrimeBand_prime (hP₁_sub hp)
  have hP₂_pr : ∀ p ∈ P₂, Nat.Prime p := fun p hp ↦ mem_scaledPrimeBand_prime (hP₂_sub hp)
  have hP₃_pr : ∀ p ∈ P₃, Nat.Prime p := fun p hp ↦ mem_scaledPrimeBand_prime (hP₃_sub hp)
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
  have hline_sh : ∀ z ∈ Z_sh, ∀ ℓ : (ℤ × ℤ) × ℤ, IsPrimDir ℓ.1 →
      ((P₁ ×ˢ P₂).filter fun pq ↦
        ∃ u ∈ B₂_sh.filter (onLine ℓ), (pq.1 : ℤ) ∣ f_sh (z, u) ∧ (pq.2 : ℤ) ∣ f_sh (z, u)).card ≤
        C_line := by
    intro z hz ℓ hprimℓ
    have hr1_t : ∀ t : ℕ, 0 < t → t < max L_a L_b → (P₁.filter fun p ↦ p ∣ t).card ≤ r₁ := by
      intro t ht0 htlt
      have hmax_β : ((max L_a L_b : ℕ) : ℝ) ≤ 3 * (n : ℝ) ^ β := by
        have ha : (L_a : ℝ) ≤ 3 * (n : ℝ) ^ β :=
          hLa_r.trans ((div_le_self (by positivity) hV1_ge1).trans
            (mul_le_mul_of_nonneg_left hL₁_le (by norm_num)))
        have hb : (L_b : ℝ) ≤ 3 * (n : ℝ) ^ β :=
          hLb_r.trans ((div_le_self (by positivity) hV1_ge1).trans
            (mul_le_mul_of_nonneg_left hL₂_le (by norm_num)))
        rw [Nat.cast_max]; exact max_le ha hb
      exact (Finset.card_le_card (Finset.filter_subset_filter _ hP₁_sub)).trans
        (hr1_n t ht0 ((Nat.cast_le.mpr htlt.le).trans hmax_β))
    have hlc := line_pair_capacity_bound_nonzero (H := 3 * H) (by omega : 1 ≤ L_a)
      (by omega : 1 ≤ L_b) (Nat.succ_pos _) hprimℓ hP₁_pr hP₂_pr hP₂_min (hsh_val z hz)
      (fun m hm0 hmle ↦ hcap₁ m hm0 (by omega)) (fun m hm0 hmle ↦ hcap₂ m hm0 (by omega)) hr1_t
    have hreal := line_cap_nz_real_bound (r₁ := r₁) (C_d := 3) (C_L := 3) (γ_L := γ_L) hn hlog1
      hθ₁_pos hθ₂_pos (by norm_num) (by norm_num) (by rw [hγ_L_eq]; exact le_max_right _ _)
      hP₁_le hP₂_le hD₁_le hD₂_le hmax_sh hp₂_min_gt hl1
    rw [← hC_cap_eq, ← hγ_cap_eq] at hreal
    exact Nat.le_floor (hlc.trans hreal)
  have htriple_sh : ∀ z ∈ Z_sh, ∀ u ∈ B₂_sh, ∀ v ∈ B₂_sh, ∀ w ∈ B₂_sh, det2 u v w ≠ 0 →
      (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f_sh (z, u) ∧ (p : ℤ) ∣ f_sh (z, v) ∧
        (p : ℤ) ∣ f_sh (z, w)).card ≤ s₃ := fun z _ u hu v hv w hw hdet ↦
    noncollinear_det2_divisors_le hP₃_pr hP₃_nd
      (fun m hm0 hmle ↦ (Finset.card_le_card (Finset.filter_subset_filter _ hP₃_sub)).trans
        (hs3_n m hm0 ((Nat.cast_le.mpr hmle).trans (by
          rw [Nat.cast_mul, Nat.cast_ofNat]
          have := mul_le_mul_of_nonneg_left hLab_2β (by norm_num : (0 : ℝ) ≤ 2); linarith))))
      hu hv hw hdet
  have hcap3_sh : ∀ z ∈ Z_sh, ∀ u ∈ B₂_sh,
      (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f_sh (z, u)).card ≤ D₃ := fun z hz u hu ↦ by
    have hv : 0 < (f_sh (z, u)).natAbs ∧ (f_sh (z, u)).natAbs ≤ 3 * H := hsh_val z hz u hu
    have heq : (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f_sh (z, u)) =
        P₃.filter fun p ↦ p ∣ (f_sh (z, u)).natAbs := by
      ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
    rw [heq]; exact hcap₃ _ hv.1 (by omega)
  have hhalt_sh : (((Z_sh ×ˢ B₂_sh).card * D₃ : ℕ) : ℝ) * ((n : ℝ) ^ (-η₀)) ^ T_max₂ < 1 := by
    have hcard : ((Z_sh ×ˢ B₂_sh).card : ℝ) ≤ 9 * (n : ℝ) ^ (2 * β) := by
      have hA1_L : A₁ ≤ L₁ := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
      have hA2_L : A₂ ≤ L₂ := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
      have hA3_L : A₃ ≤ L₃ := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
      have hnat : (Z_sh ×ˢ B₂_sh).card ≤ 9 * (L₁ * L₂ * L₃) := by
        rw [Finset.card_product]
        have hB : B₂_sh.card = L_a * L_b := by
          simp only [B₂_sh, L_a, L_b, Finset.card_product, Finset.card_range]
        rw [hB]
        calc Z_sh.card * (L_a * L_b)
            ≤ L₃ * ((3 * L₁) * (3 * L₂)) :=
              Nat.mul_le_mul (hZ_le_A3.trans hA3_L)
                (Nat.mul_le_mul (hLa_le.trans (Nat.mul_le_mul_left 3 hA1_L))
                  (hLb_le.trans (Nat.mul_le_mul_left 3 hA2_L)))
          _ = 9 * (L₁ * L₂ * L₃) := by ring
      exact (Nat.cast_le.mpr hnat).trans (by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        exact mul_le_mul_of_nonneg_left hL123_le (by norm_num))
    have hmul := mul_le_mul hcard hD₃_le (by positivity) (by positivity)
    rw [← Nat.cast_mul] at hmul
    exact (mul_le_mul_of_nonneg_right hmul (by positivity)).trans_lt hhalt_n
  have hP₃_pos : 0 < P₃.card := by
    have : (0 : ℝ) < (P₃.card : ℝ) := lt_of_lt_of_le (by positivity) hP₃_ge
    exact_mod_cast this
  have hsurv_sh_2 : 2 * (Z_sh.card * P₃.card * C_line * T_max₂ * (Nat.log 2 D₃ + 1) ^ T_max₂) <
      M₁_3D.card := by
    have hreal : 2 * (Z_sh.card : ℝ) * (C_line : ℝ) * (T_max₂ : ℝ) *
        ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ^ T_max₂ *
        (64 * ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ^ (T_max₄ + 1)) <
        (P₁.card : ℝ) * (P₂.card : ℝ) := by
      have hCl : (C_line : ℝ) ≤ C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap + 1 :=
        (Nat.floor_le (by positivity)).trans (by linarith)
      have hK3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hl3 T_max₂
      have hK4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hl4 (T_max₄ + 1)
      have hLHS : 2 * (Z_sh.card : ℝ) * (C_line : ℝ) * (T_max₂ : ℝ) *
          ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ^ T_max₂ *
          (64 * ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ^ (T_max₄ + 1)) ≤
          2 * (n : ℝ) ^ γ_Z * (C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap + 1) * (T_max₂ : ℝ) *
          (C_log * Real.log (n : ℝ)) ^ T_max₂ * (64 * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + 1)) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hZ_γZ (by norm_num)) hCl (by positivity)
            (by positivity)) (Nat.cast_nonneg _)) hK3 (by positivity) (by positivity))
          (mul_le_mul_of_nonneg_left hK4 (by norm_num)) (by positivity) (by positivity)
      have hRHS := mul_le_mul hP₁_ge hP₂_ge (by positivity) (by positivity)
      linarith
    have h1 : 2 * (Z_sh.card * P₃.card * C_line * T_max₂ * (Nat.log 2 D₃ + 1) ^ T_max₂) *
        (64 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1)) < P₁.card * P₂.card * P₃.card := by
      have hr := mul_lt_mul_of_pos_right hreal (by exact_mod_cast hP₃_pos : (0 : ℝ) < P₃.card)
      have hcast : ((2 * (Z_sh.card * P₃.card * C_line * T_max₂ * (Nat.log 2 D₃ + 1) ^ T_max₂) *
          (64 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1)) : ℕ) : ℝ) <
          ((P₁.card * P₂.card * P₃.card : ℕ) : ℝ) := by
        convert hr using 1 <;> push_cast <;> ring
      exact_mod_cast hcast
    have hlt2 := lt_of_lt_of_le h1 hM_lb
    rw [mul_comm] at hlt2
    exact Nat.lt_of_mul_lt_mul_left hlt2
  obtain ⟨U', G', T', Δ, hU'_sub, _, hT'_sub, _, hdegU, hTwit, hΔ3, hM_T'⟩ :=
    sliced_potential_drop_iteration_subset (Z := Z_sh) (B₂ := B₂_sh) (f := f_sh)
      (lam := (n : ℝ) ^ (-η₀)) (D₃ := D₃) (s₃ := s₃) (C_line := C_line) (T_max := T_max₂)
      (by positivity) hM_sub hcap3_sh htriple_sh hline_sh hM_cov hhalt_sh (by omega)
  have hT'_lb : M₁_3D.card ≤ 2 * (Nat.log 2 D₃ + 1) ^ (T_max₂ + 1) * T'.card := by
    rw [mul_assoc]; omega
  have hP123_T' : P₁.card * P₂.card * P₃.card ≤
      128 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * (Nat.log 2 D₃ + 1) ^ (T_max₂ + 1) * T'.card := by
    calc P₁.card * P₂.card * P₃.card
        ≤ 64 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * M₁_3D.card := hM_lb
      _ ≤ 64 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) *
          (2 * (Nat.log 2 D₃ + 1) ^ (T_max₂ + 1) * T'.card) := Nat.mul_le_mul_left _ hT'_lb
      _ = _ := by ring
  obtain ⟨hMsh_card, hMsh_sol_U'⟩ := sliced_heavy_pairs_extract hT'_sub hdegU hTwit
  set m_sh : ℕ × ℕ → ℕ := fun pq ↦ (P₃.filter fun p₃ ↦ (pq.1, (pq.2, p₃)) ∈ T').card
  set M_sh := (P₁ ×ˢ P₂).filter fun pq ↦ T'.card ≤ 2 * (P₁.card * P₂.card) * m_sh pq
  have hMsh_sub : M_sh ⊆ P₁ ×ˢ P₂ := Finset.filter_subset _ _
  have hMsh_lb : P₁.card * P₂.card ≤
      256 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * (Nat.log 2 D₃ + 1) ^ (T_max₂ + 1) * M_sh.card := by
    have h1 : P₁.card * P₂.card * P₃.card ≤
        (256 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * (Nat.log 2 D₃ + 1) ^ (T_max₂ + 1) * M_sh.card) *
          P₃.card := by
      calc P₁.card * P₂.card * P₃.card
          ≤ 128 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * (Nat.log 2 D₃ + 1) ^ (T_max₂ + 1) *
              (2 * P₃.card * M_sh.card) := hP123_T'.trans (Nat.mul_le_mul_left _ hMsh_card)
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right h1 hP₃_pos
  set V_sh := ⌊(n : ℝ) ^ (θ₃ / 3 - η)⌋₊ + 2 * Z_sh.card + 1
  have hVsh_ge : 2 * Z_sh.card ≤ V_sh := by omega
  have hVsh_gt : (n : ℝ) ^ (θ₃ / 3 - η) < ((V_sh - 2 * Z_sh.card : ℕ) : ℝ) := by
    have : V_sh - 2 * Z_sh.card = ⌊(n : ℝ) ^ (θ₃ / 3 - η)⌋₊ + 1 := by omega
    rw [this]; push_cast; exact Nat.lt_floor_add_one _
  have hΔ_r : (Δ : ℝ) ≤ (s₃ : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (2 * θ₃ / 3 + η₀) := by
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
  have hMsh_sol : ∀ pq ∈ M_sh, V_sh ≤ ((Z_sh ×ˢ B₂_sh).filter fun zu ↦
      (pq.1 : ℤ) ∣ f_sh zu ∧ (pq.2 : ℤ) ∣ f_sh zu).card := by
    intro pq hpq
    set S_pq := (Z_sh ×ˢ B₂_sh).filter fun zu ↦ (pq.1 : ℤ) ∣ f_sh zu ∧ (pq.2 : ℤ) ∣ f_sh zu
    have hcard_le : (U'.filter fun zu ↦ (pq.1 : ℤ) ∣ f_sh zu ∧ (pq.2 : ℤ) ∣ f_sh zu).card ≤
        S_pq.card := Finset.card_le_card (Finset.filter_subset_filter _ hU'_sub)
    have hP3_le_mul : P₃.card ≤
        512 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * (Nat.log 2 D₃ + 1) ^ (T_max₂ + 1) * Δ *
          S_pq.card := by
      have h1 : P₁.card * P₂.card * P₃.card ≤
          (512 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * (Nat.log 2 D₃ + 1) ^ (T_max₂ + 1) * Δ *
            S_pq.card) * (P₁.card * P₂.card) := by
        calc P₁.card * P₂.card * P₃.card
            ≤ 128 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * (Nat.log 2 D₃ + 1) ^ (T_max₂ + 1) *
                (4 * (P₁.card * P₂.card) * Δ * S_pq.card) :=
                hP123_T'.trans (Nat.mul_le_mul_left _
                  ((hMsh_sol_U' pq hpq).trans (Nat.mul_le_mul_left _ hcard_le)))
          _ = _ := by ring
      have hP12_pos : 0 < P₁.card * P₂.card := by
        have : (0 : ℝ) < (P₁.card : ℝ) * (P₂.card : ℝ) :=
          mul_pos (lt_of_lt_of_le (by positivity) hP₁_ge) (lt_of_lt_of_le (by positivity) hP₂_ge)
        exact_mod_cast this
      rw [mul_comm (P₁.card * P₂.card) P₃.card] at h1
      exact Nat.le_of_mul_le_mul_right h1 hP12_pos
    by_contra hlt; push Not at hlt
    have hS_le : (S_pq.card : ℝ) ≤ (n : ℝ) ^ (θ₃ / 3 - η) + 2 * (n : ℝ) ^ γ_Z + 2 := by
      have hVr : (V_sh : ℝ) ≤ (n : ℝ) ^ (θ₃ / 3 - η) + 2 * (Z_sh.card : ℝ) + 1 := by
        dsimp only [V_sh]; push_cast
        linarith [Nat.floor_le (by positivity : 0 ≤ (n : ℝ) ^ (θ₃ / 3 - η))]
      have : (S_pq.card : ℝ) ≤ (V_sh : ℝ) := by exact_mod_cast hlt.le
      linarith
    have hK43 : ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ^ (T_max₄ + 1) *
        ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ^ (T_max₂ + 1) ≤
        (C_log * Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 2) := by
      have hm := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hl4 (T_max₄ + 1))
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hl3 (T_max₂ + 1)) (by positivity) (by positivity)
      rwa [← pow_add, show (T_max₄ + 1) + (T_max₂ + 1) = T_max₄ + T_max₂ + 2 by ring] at hm
    have hP3_r : (P₃.card : ℝ) ≤
        (S_pq.card : ℝ) * (512 * (Δ : ℝ) * (((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ^ (T_max₄ + 1) *
          ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ^ (T_max₂ + 1))) := by
      have : (P₃.card : ℝ) ≤ 512 * ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ^ (T_max₄ + 1) *
          ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ^ (T_max₂ + 1) * (Δ : ℝ) * (S_pq.card : ℝ) := by
        exact_mod_cast hP3_le_mul
      linarith
    have hRHS_le : (S_pq.card : ℝ) * (512 * (Δ : ℝ) *
        (((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ^ (T_max₄ + 1) *
          ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ^ (T_max₂ + 1))) ≤
        ((n : ℝ) ^ (θ₃ / 3 - η) + 2 * (n : ℝ) ^ γ_Z + 2) *
          (512 * ((s₃ : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (2 * θ₃ / 3 + η₀)) *
            (C_log * Real.log (n : ℝ)) ^ (T_max₄ + T_max₂ + 2)) :=
      mul_le_mul hS_le (mul_le_mul (mul_le_mul_of_nonneg_left hΔ_r (by norm_num)) hK43
        (by positivity) (by positivity)) (by positivity) (by positivity)
    linarith
  exact close_B4_3D_four_way (A₃ := A₃) hθ₁_pos hθ₂_pos hClog hn hlog1 hX_0_eq hA1 hA2 hZ_pos
    hVsh_ge hVsh_gt hZ_pow hZ_γZ hmax_sh hZLab_r hP₁_sub hP₂_sub hdisj12 hP₁_pr hP₂_pr
    hP₁_nd hP₂_nd hP₁_ge hP₁_le hP₂_ge hP₂_le hsh_val hcap₁ hcap₂ hD₁_le hD₂_le
    hl1 hl2 hl3 hl4 hno_ker hMsh_sub hMsh_sol hMsh_lb hV13_n hPack_n hStep_n h9_n hErr_n hrk_n

/-- Complete asymptotic closure of the true-3D shrunken-box subbranch `M₁_3D` of Branch B4 when
all three shrunken side lengths `A₁, A₂, A₃` are positive. -/
theorem eventually_close_B4_3D
    {α β τ θ₁ θ₂ θ₃ θ₄ η_V C_log : ℝ} {k T_max₄ : ℕ}
    (hk : 2 ≤ k) (hα : 0 < α) (hτ : 0 ≤ τ) (hβ : 0 < β) (hηV : 0 < η_V) (hClog : 0 < C_log)
    (hθ₄ : α < θ₄) (hθ₁ : θ₄ < θ₁) (hθ₃ : θ₁ < θ₃) (hθ₂ : θ₃ < θ₂)
    (hsum : θ₁ + θ₂ + θ₃ + θ₄ = 1)
    (hτ_lt : τ < θ₄ / 4 + θ₃ / 3 - η_V)
    (hB4_line1 : β + τ + 2 * α - θ₄ / 2 + 2 * η_V < θ₁ + θ₂)
    (hB4_line1_z : β + 2 * α - θ₄ / 4 + η_V < θ₁ + θ₂)
    (hB4_line2 : τ + α - θ₄ / 4 + η_V < θ₂)
    (hB4_line3 : τ - θ₄ / 4 + η_V < θ₁ / 2)
    (hB4_line4 : β + τ - θ₄ / 2 + 2 * η_V < θ₁ / 2 + θ₂)
    (hB4_line4_z : β - θ₄ / 4 + η_V < θ₁ / 2 + θ₂)
    (hB4_pack : 2 * β - 3 * θ₄ / 4 + 3 * η_V < 1 - θ₄ - 2 * θ₃ / 3)
    (hB4_step : β + τ - θ₄ / 2 + 2 * η_V < θ₁ + θ₂ + θ₃ / 3)
    (hM1_1 : 2 * β + τ - θ₄ - 2 * θ₃ / 3 + 4 * η_V < θ₁ + θ₂)
    (hM1_2 : ((k - 1 : ℕ) : ℝ) * (2 * β + τ - θ₄ - 2 * θ₃ / 3 + 4 * η_V) + α < (k : ℝ) * θ₂)
    (hM1_k : 2 * β + τ - θ₄ - 2 * θ₃ / 3 + 4 * η_V < (k : ℝ) * θ₁) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (L₁ L₂ L₃ H D₁ D₂ D₃ D₄ V : ℕ) (a₁ a₂ a₃ : ℤ) (P₁ P₂ P₃ : Finset ℕ)
        (M₁_3D : Finset (ℕ × ℕ × ℕ)),
        let V₁ := V - 1
        let A₁ := (L₁ - 1) / V₁
        let A₂ := (L₂ - 1) / V₁
        let A₃ := (L₃ - 1) / V₁
        let Z_sh : Finset ℤ :=
          (Finset.Icc 1 A₃).image fun z : ℕ ↦ a₃ * (z : ℤ) - a₁ * (A₁ : ℤ) - a₂ * (A₂ : ℤ)
        let B₂_sh := Finset.range (2 * A₁ + 1) ×ˢ Finset.range (2 * A₂ + 1)
        1 ≤ A₁ → 1 ≤ A₂ → 1 ≤ A₃ → 2 ≤ V →
        (n : ℝ) ^ (θ₄ / 4 - η_V) < (V₁ : ℝ) →
        (L₁ : ℝ) ≤ (n : ℝ) ^ β → (L₂ : ℝ) ≤ (n : ℝ) ^ β → (L₃ : ℝ) ≤ (n : ℝ) ^ τ →
        ((L₁ * L₂ * L₃ : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β) →
        P₁ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁) →
        P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂) →
        P₃ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₃) →
        Disjoint P₁ P₂ →
        (∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁) → (∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁) →
        (∀ p ∈ P₃, ¬ (p : ℤ) ∣ a₁) →
        (1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ) ≤ (P₁.card : ℝ) → (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁ →
        (1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ) ≤ (P₂.card : ℝ) → (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂ →
        (1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ) ≤ (P₃.card : ℝ) → (P₃.card : ℝ) ≤ (n : ℝ) ^ θ₃ →
        (∀ z ∈ Z_sh, ∀ u ∈ B₂_sh,
          0 < (z + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).natAbs ∧
            (z + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).natAbs ≤ 3 * H) →
        (∀ m : ℕ, 0 < m → m ≤ 6 * H → (P₁.filter fun p ↦ p ∣ m).card ≤ D₁) →
        (∀ m : ℕ, 0 < m → m ≤ 6 * H → (P₂.filter fun p ↦ p ∣ m).card ≤ D₂) →
        (∀ m : ℕ, 0 < m → m ≤ 6 * H → (P₃.filter fun p ↦ p ∣ m).card ≤ D₃) →
        (D₁ : ℝ) ≤ (3 / θ₁) * (n : ℝ) ^ α → (D₂ : ℝ) ≤ (3 / θ₂) * (n : ℝ) ^ α →
        (D₃ : ℝ) ≤ (3 / θ₃) * (n : ℝ) ^ α →
        ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
        ((Nat.log 2 D₂ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
        ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
        ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
        (∀ w : ℤ × ℤ × ℤ, w ≠ (0, 0, 0) →
          w.1.natAbs ≤ A₁ → w.2.1.natAbs ≤ A₂ → w.2.2.natAbs ≤ A₃ →
          a₁ * w.1 + a₂ * w.2.1 + a₃ * w.2.2 ≠ 0) →
        M₁_3D ⊆ P₁ ×ˢ (P₂ ×ˢ P₃) →
        (∀ e ∈ M₁_3D, ∃ zu ∈ Z_sh ×ˢ B₂_sh,
          (e.1 : ℤ) ∣ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ) ∧
          (e.2.1 : ℤ) ∣ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ) ∧
          (e.2.2 : ℤ) ∣ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ)) →
        P₁.card * P₂.card * P₃.card ≤ 64 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * M₁_3D.card →
        False := by
  have hθ₁_pos : 0 < θ₁ := by linarith
  have hθ₂_pos : 0 < θ₂ := by linarith
  have hθ₃_pos : 0 < θ₃ := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set X_0 := 2 * β + τ - θ₄ - 2 * θ₃ / 3 + 4 * η_V
  obtain ⟨η, hη_pos, hη_1, hη_2, hη_3, hη_4, hη_5, hη_6, hη_7⟩ :
      ∃ η : ℝ, 0 < η ∧ η ≤ θ₃ / 6 ∧ η ≤ (θ₄ / 4 + θ₃ / 3 - η_V - τ) / 4 ∧
        η ≤ (1 - θ₄ - 2 * θ₃ / 3 - (2 * β - 3 * θ₄ / 4 + 3 * η_V)) / 4 ∧
        η ≤ (θ₁ + θ₂ + θ₃ / 3 - (β + τ - θ₄ / 2 + 2 * η_V)) / 4 ∧
        η ≤ (θ₁ + θ₂ - X_0) / 8 ∧ η ≤ ((k : ℝ) * θ₁ - X_0) / 8 ∧
        η ≤ ((k : ℝ) * θ₂ - (((k - 1 : ℕ) : ℝ) * X_0 + α)) / (8 * (k : ℝ)) := by
    refine ⟨min (min (min (θ₃ / 6) ((θ₄ / 4 + θ₃ / 3 - η_V - τ) / 4))
        (min ((1 - θ₄ - 2 * θ₃ / 3 - (2 * β - 3 * θ₄ / 4 + 3 * η_V)) / 4)
          ((θ₁ + θ₂ + θ₃ / 3 - (β + τ - θ₄ / 2 + 2 * η_V)) / 4)))
      (min (min ((θ₁ + θ₂ - X_0) / 8) (((k : ℝ) * θ₁ - X_0) / 8))
        (((k : ℝ) * θ₂ - (((k - 1 : ℕ) : ℝ) * X_0 + α)) / (8 * (k : ℝ)))), ?_,
      le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)),
      le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _)),
      le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)),
      le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)),
      le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)),
      le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)),
      le_trans (min_le_right _ _) (min_le_right _ _)⟩
    have : 0 < θ₄ / 4 + θ₃ / 3 - η_V - τ := by linarith
    have : 0 < 1 - θ₄ - 2 * θ₃ / 3 - (2 * β - 3 * θ₄ / 4 + 3 * η_V) := by linarith
    have : 0 < θ₁ + θ₂ + θ₃ / 3 - (β + τ - θ₄ / 2 + 2 * η_V) := by linarith
    have : 0 < θ₁ + θ₂ - X_0 := sub_pos.mpr hM1_1
    have : 0 < (k : ℝ) * θ₁ - X_0 := sub_pos.mpr hM1_k
    have : 0 < (k : ℝ) * θ₂ - (((k - 1 : ℕ) : ℝ) * X_0 + α) := sub_pos.mpr hM1_2
    positivity
  set X_sh := X_0 + 3 * η
  have hXsh_sum : X_sh < θ₁ + θ₂ := by dsimp only [X_sh]; linarith
  have hXsh_k : X_sh < (k : ℝ) * θ₁ := by dsimp only [X_sh]; linarith
  have hXsh_2 : ((k - 1 : ℕ) : ℝ) * X_sh + α < (k : ℝ) * θ₂ := by
    have hmul : η * (8 * (k : ℝ)) ≤ (k : ℝ) * θ₂ - (((k - 1 : ℕ) : ℝ) * X_0 + α) :=
      (le_div_iff₀ (by positivity)).mp hη_7
    have hkm : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    dsimp only [X_sh]; nlinarith
  obtain ⟨δ_rk, hδ_rk_pos, hrk_ev⟩ := exists_twoBand_reverseKST_lt (C_d := 3) (C_log := C_log)
    hk hα (by linarith) (by linarith) (by norm_num) hClog hXsh_k hXsh_sum hXsh_2
  set η₀ := η / 2; have hη₀_pos : 0 < η₀ := by dsimp only [η₀]; linarith
  set T_max₂ : ℕ := ⌊(2 * β + α + 2) / η₀⌋₊ + 1
  set s₃ : ℕ := ⌊2 * β / θ₃⌋₊ + 1
  set r₁ : ℕ := ⌊β / θ₁⌋₊ + 1
  have hs₃_gt : 2 * β < ((s₃ + 1 : ℕ) : ℝ) * θ₃ := by
    have := (div_lt_iff₀ hθ₃_pos).mp (Nat.lt_floor_add_one (2 * β / θ₃)); push_cast [s₃]; linarith
  have hr₁_gt : β < ((r₁ + 1 : ℕ) : ℝ) * θ₁ := by
    have := (div_lt_iff₀ hθ₁_pos).mp (Nat.lt_floor_add_one (β / θ₁)); push_cast [r₁]; linarith
  set γ_L : ℝ := max (β - θ₄ / 4 + η_V) 0
  set γ_Z : ℝ := max (τ - θ₄ / 4 + η_V) 0
  set γ_cap : ℝ := max (max (2 * α + γ_L) (θ₁ + α)) (max (θ₁ / 2 + θ₂) (θ₁ / 2 + γ_L))
  have hγ_cap_lt : γ_Z + γ_cap < θ₁ + θ₂ := by
    have hZ_lt : γ_Z + (2 * α + γ_L) < θ₁ + θ₂ := by
      dsimp only [γ_Z, γ_L]
      rcases max_cases (τ - θ₄ / 4 + η_V) 0 with ⟨hz, _⟩ | ⟨hz, _⟩ <;>
        rcases max_cases (β - θ₄ / 4 + η_V) 0 with ⟨hl, _⟩ | ⟨hl, _⟩ <;>
        rw [hz, hl] <;> linarith
    have hZ2 : γ_Z + (θ₁ + α) < θ₁ + θ₂ := by
      dsimp only [γ_Z]
      rcases max_cases (τ - θ₄ / 4 + η_V) 0 with ⟨hz, _⟩ | ⟨hz, _⟩ <;> rw [hz] <;> linarith
    have hZ3 : γ_Z + (θ₁ / 2 + θ₂) < θ₁ + θ₂ := by
      dsimp only [γ_Z]
      rcases max_cases (τ - θ₄ / 4 + η_V) 0 with ⟨hz, _⟩ | ⟨hz, _⟩ <;> rw [hz] <;> linarith
    have hZ4 : γ_Z + (θ₁ / 2 + γ_L) < θ₁ + θ₂ := by
      dsimp only [γ_Z, γ_L]
      rcases max_cases (τ - θ₄ / 4 + η_V) 0 with ⟨hz, _⟩ | ⟨hz, _⟩ <;>
        rcases max_cases (β - θ₄ / 4 + η_V) 0 with ⟨hl, _⟩ | ⟨hl, _⟩ <;>
        rw [hz, hl] <;> linarith
    have hmax : γ_cap < θ₁ + θ₂ - γ_Z := by
      simp only [γ_cap, max_lt_iff]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    linarith
  have hγ_cap_nn : 0 ≤ γ_cap := le_trans (by positivity : (0 : ℝ) ≤ θ₁ + α)
    (le_trans (le_max_right _ _) (le_max_left _ _))
  set C_cap : ℝ := (1 + 2 * 3) * (3 / θ₁) * (3 / θ₂) +
    C_log * (4 * (3 / θ₂) + (2 + 4 * 3) * Real.sqrt (2 * (r₁ : ℝ)))
  have hCcap_pos : 0 < C_cap := by dsimp only [C_cap]; positivity
  have hTmax2_gt : (2 * β + α + 2) / η₀ < (T_max₂ : ℝ) := by
    push_cast [T_max₂]; exact Nat.lt_floor_add_one _
  have hγZ_lt : γ_Z < θ₃ / 3 - η := by
    dsimp only [γ_Z]
    rcases max_cases (τ - θ₄ / 4 + η_V) 0 with ⟨hz, _⟩ | ⟨hz, _⟩ <;> rw [hz] <;> linarith
  have hpack4_ev := eventually_B4_3D_asymptotics (T_max₄ := T_max₄) (T_max₂ := T_max₂) (s₃ := s₃)
    hα hβ hClog hη₀_pos hδ_rk_pos hθ₁_pos hθ₂_pos hθ₃_pos (by linarith) (by linarith)
    hXsh_sum hTmax2_gt hγ_cap_lt hγ_cap_nn hCcap_pos hγZ_lt hη_1 rfl
  have hV1_ge3_ev := eventually_rpow_lt_const_mul_rpow (γ₁ := γ_Z) (γ₂ := θ₃ / 3 - η)
    (c := 1 / 6) (by norm_num) (by
      dsimp only [γ_Z]
      rcases max_cases (τ - θ₄ / 4 + η_V) 0 with ⟨hz, _⟩ | ⟨hz, _⟩ <;> rw [hz] <;> linarith)
  have hPack_ev := eventually_rpow_lt_const_mul_rpow (γ₁ := 2 * β - 3 * θ₄ / 4 + 3 * η_V)
    (γ₂ := θ₁ + θ₂ + θ₃ / 3 - η) (c := 1 / 144) (by norm_num) (by linarith)
  have hStep_ev := eventually_rpow_lt_const_mul_rpow (γ₁ := γ_L + γ_Z)
    (γ₂ := θ₁ + θ₂ + θ₃ / 3 - η) (c := 1 / 12) (by norm_num) (by
      dsimp only [γ_L, γ_Z]
      rcases max_cases (β - θ₄ / 4 + η_V) 0 with ⟨hl, _⟩ | ⟨hl, _⟩ <;>
        rcases max_cases (τ - θ₄ / 4 + η_V) 0 with ⟨hz, _⟩ | ⟨hz, _⟩ <;>
        rw [hl, hz] <;> linarith)
  have h9_abs := eventually_rpow_lt_const_mul_rpow (γ₁ := X_0 + 2 * η) (γ₂ := X_sh)
    (c := 1 / 9) (by norm_num) (by dsimp only [X_sh]; linarith)
  have hs3_ev := eventually_band_divisors_const_le (θ := θ₃) (γ_m := 2 * β) (s := s₃) (C_m := 18)
    (by norm_num) hs₃_gt
  have hr1_ev := eventually_band_divisors_const_le (θ := θ₁) (γ_m := β) (s := r₁) (C_m := 3)
    (by norm_num) hr₁_gt
  have hlog1_ev := tendsto_natCast_atTop_atTop.eventually
    (Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ))
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hlog1_ev, hpack4_ev,
    hV1_ge3_ev, hPack_ev, hStep_ev, h9_abs, hs3_ev, hr1_ev, hrk_ev]
    with n hn hlog1 ⟨hhalt_n, hsurv_n, hV_n, hErr_n⟩ hV13_n hPack_n hStep_n h9_n hs3_n hr1_n hrk_n
    L₁ L₂ L₃ H D₁ D₂ D₃ D₄ V a₁ a₂ a₃ P₁ P₂ P₃ M₁_3D V₁ A₁ A₂ A₃ Z_sh B₂_sh
    hA1 hA2 hA3 hV2 hV1_gt hL₁_le hL₂_le hL₃_le hL123_le
    hP₁_sub hP₂_sub hP₃_sub hdisj12 hP₁_nd hP₂_nd hP₃_nd
    hP₁_ge hP₁_le hP₂_ge hP₂_le hP₃_ge hP₃_le
    hsh_val hcap₁ hcap₂ hcap₃ hD₁_le hD₂_le hD₃_le hl1 hl2 hl3 hl4 hno_ker hM_sub hM_cov hM_lb
  exact close_B4_3D_body hθ₁_pos hθ₂_pos hθ₃_pos hβ hClog hCcap_pos hn hlog1 rfl rfl rfl rfl rfl
    hA1 hA2 hA3 hV2 hV1_gt hL₁_le hL₂_le hL₃_le hL123_le
    hP₁_sub hP₂_sub hP₃_sub hdisj12 hP₁_nd hP₂_nd hP₃_nd
    hP₁_ge hP₁_le hP₂_ge hP₂_le hP₃_ge hP₃_le hsh_val hcap₁ hcap₂ hcap₃
    hD₁_le hD₂_le hD₃_le hl1 hl2 hl3 hl4 hno_ker hM_sub hM_cov hM_lb
    hhalt_n hsurv_n hV_n hErr_n hV13_n hPack_n hStep_n h9_n hs3_n hr1_n hrk_n
end Papers.rank2_umans_wang_refutation

end
