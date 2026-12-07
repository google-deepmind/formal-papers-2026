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
public import Mathlib.Order.Filter.AtTopBot.Basic

import Papers.rank2_umans_wang_refutation.Rank2LatticeGeometry
import Papers.rank2_umans_wang_refutation.Rank3BranchM1
import Papers.rank2_umans_wang_refutation.Rank3BranchM2
import Papers.rank2_umans_wang_refutation.Rank3DualBoxAsymptotics
import Papers.rank2_umans_wang_refutation.SuperChebyshevRank2Classification
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Closure of Branch `M₂` Non-Horizontal Coplanar Heavy Triples

This internal helper module provides `eventually_close_branch_M2_nonhoriz`, closing non-horizontal
coplanar heavy triples for both thin-box rank-3 (`F = 1, τ_rest = 0`) and unbounded-rank sliced
(`1 ≤ F ≤ n ^ τ_rest`, per-triple offset `cOf`) refutations with independent dual-box exponents
`(k₁, k₃)` and arbitrary multiplicity threshold `v₄`.
-/

public section

namespace Papers.rank2_umans_wang_refutation

open scoped BigOperators

/-! ### 1. Asymptotic Sum Bound and Kernel / Dual Projection Helpers -/

private theorem eventually_M2_sum_lt
    {α θ₁ θ₂ θ₃ X_du δ_du δ_ker C_log : ℝ} {T_max₄ : ℕ}
    (hα : 0 < α) (hClog : 0 < C_log) (hδ_du_pos : 0 < δ_du) (hδ_ker_pos : 0 < δ_ker)
    (hθ₁_pos : 0 < θ₁) (hθ₂_pos : 0 < θ₂) (hθ₃_pos : 0 < θ₃)
    (hθ₁_gt_α : α < θ₁) (hθ₃_gt_α : α < θ₃) (hθ₂_gt_α : α < θ₂)
    (hXdu_lt_sum : X_du < θ₁ + θ₂ + θ₃) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (32 * (n : ℝ) ^ (X_du - θ₁ - θ₃ + α) * (3 / θ₂) +
        (3 / θ₃) * (2 * (n : ℝ) ^ (θ₁ + θ₂ + α) + 64 * (n : ℝ) ^ (X_du - θ₁ + α)) +
        (3 / θ₁) * (2 * (n : ℝ) ^ (θ₃ + θ₂ + α) + 64 * (n : ℝ) ^ (X_du - θ₃ + α)) +
        (n : ℝ) ^ (θ₁ + θ₂ + θ₃ - δ_du) +
        (5 / θ₁) * (5 / θ₂) * (5 / θ₃) * (n : ℝ) ^ (3 * α) +
        (n : ℝ) ^ (θ₁ + θ₂ + θ₃ - δ_ker)) *
        (16 * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + 1)) <
      ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
      ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)) *
      ((1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ)) := by
  set γ_s := max (max (max (X_du - θ₁ - θ₃ + α) (θ₁ + θ₂ + α))
      (max (X_du - θ₁ + α) (θ₃ + θ₂ + α)))
    (max (max (X_du - θ₃ + α) (θ₁ + θ₂ + θ₃ - δ_du))
      (max (3 * α) (θ₁ + θ₂ + θ₃ - δ_ker)))
  have hγs_lt : γ_s < θ₁ + θ₂ + θ₃ := by
    simp only [γ_s, max_lt_iff]
    exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  set Cs : ℝ := (32 * (3 / θ₂) + 66 * (3 / θ₃) + 66 * (3 / θ₁) + 2 +
    (5 / θ₁) * (5 / θ₂) * (5 / θ₃)) * (16 * C_log ^ (T_max₄ + 1))
  have hlt := eventually_polylog_rpow_lt (T_max₄ + 4) (γ₁ := γ_s) (γ₂ := θ₁ + θ₂ + θ₃)
    (c := 1 / (512 * Cs)) (by positivity) hγs_lt
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hlt] with n hn h
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have ha1 : (n : ℝ) ^ (X_du - θ₁ - θ₃ + α) ≤ (n : ℝ) ^ γ_s :=
    Real.rpow_le_rpow_of_exponent_le h1n
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have ha2 : (n : ℝ) ^ (θ₁ + θ₂ + α) ≤ (n : ℝ) ^ γ_s := Real.rpow_le_rpow_of_exponent_le h1n
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have ha3 : (n : ℝ) ^ (X_du - θ₁ + α) ≤ (n : ℝ) ^ γ_s := Real.rpow_le_rpow_of_exponent_le h1n
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
  have ha4 : (n : ℝ) ^ (θ₃ + θ₂ + α) ≤ (n : ℝ) ^ γ_s := Real.rpow_le_rpow_of_exponent_le h1n
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
  have ha5 : (n : ℝ) ^ (X_du - θ₃ + α) ≤ (n : ℝ) ^ γ_s := Real.rpow_le_rpow_of_exponent_le h1n
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have ha6 : (n : ℝ) ^ (θ₁ + θ₂ + θ₃ - δ_du) ≤ (n : ℝ) ^ γ_s :=
    Real.rpow_le_rpow_of_exponent_le h1n
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have ha7 : (n : ℝ) ^ (3 * α) ≤ (n : ℝ) ^ γ_s := Real.rpow_le_rpow_of_exponent_le h1n
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have ha8 : (n : ℝ) ^ (θ₁ + θ₂ + θ₃ - δ_ker) ≤ (n : ℝ) ^ γ_s :=
    Real.rpow_le_rpow_of_exponent_le h1n
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hbr : 32 * (n : ℝ) ^ (X_du - θ₁ - θ₃ + α) * (3 / θ₂) +
      (3 / θ₃) * (2 * (n : ℝ) ^ (θ₁ + θ₂ + α) + 64 * (n : ℝ) ^ (X_du - θ₁ + α)) +
      (3 / θ₁) * (2 * (n : ℝ) ^ (θ₃ + θ₂ + α) + 64 * (n : ℝ) ^ (X_du - θ₃ + α)) +
      (n : ℝ) ^ (θ₁ + θ₂ + θ₃ - δ_du) +
      (5 / θ₁) * (5 / θ₂) * (5 / θ₃) * (n : ℝ) ^ (3 * α) +
      (n : ℝ) ^ (θ₁ + θ₂ + θ₃ - δ_ker) ≤
      (32 * (3 / θ₂) + 66 * (3 / θ₃) + 66 * (3 / θ₁) + 2 +
        (5 / θ₁) * (5 / θ₂) * (5 / θ₃)) * (n : ℝ) ^ γ_s := by
    have c1 : (0 : ℝ) < 3 / θ₁ := by positivity
    have c2 : (0 : ℝ) < 3 / θ₂ := by positivity
    have c3 : (0 : ℝ) < 3 / θ₃ := by positivity
    have c5 : (0 : ℝ) < (5 / θ₁) * (5 / θ₂) * (5 / θ₃) := by positivity
    have m1 : 32 * (n : ℝ) ^ (X_du - θ₁ - θ₃ + α) * (3 / θ₂) ≤
        32 * (3 / θ₂) * (n : ℝ) ^ γ_s := by
      have := mul_le_mul_of_nonneg_right ha1 (show (0 : ℝ) ≤ 32 * (3 / θ₂) by positivity)
      linarith
    have m2 : (3 / θ₃) * (2 * (n : ℝ) ^ (θ₁ + θ₂ + α) + 64 * (n : ℝ) ^ (X_du - θ₁ + α)) ≤
        66 * (3 / θ₃) * (n : ℝ) ^ γ_s := by
      have := mul_le_mul_of_nonneg_left (by linarith :
        2 * (n : ℝ) ^ (θ₁ + θ₂ + α) + 64 * (n : ℝ) ^ (X_du - θ₁ + α) ≤ 66 * (n : ℝ) ^ γ_s) c3.le
      linarith
    have m3 : (3 / θ₁) * (2 * (n : ℝ) ^ (θ₃ + θ₂ + α) + 64 * (n : ℝ) ^ (X_du - θ₃ + α)) ≤
        66 * (3 / θ₁) * (n : ℝ) ^ γ_s := by
      have := mul_le_mul_of_nonneg_left (by linarith :
        2 * (n : ℝ) ^ (θ₃ + θ₂ + α) + 64 * (n : ℝ) ^ (X_du - θ₃ + α) ≤ 66 * (n : ℝ) ^ γ_s) c1.le
      linarith
    have m4 : (5 / θ₁) * (5 / θ₂) * (5 / θ₃) * (n : ℝ) ^ (3 * α) ≤
        (5 / θ₁) * (5 / θ₂) * (5 / θ₃) * (n : ℝ) ^ γ_s :=
      mul_le_mul_of_nonneg_left ha7 c5.le
    linarith
  rw [show ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
      ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)) *
      ((1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ)) =
    (1 / 512) * (n : ℝ) ^ (θ₁ + θ₂ + θ₃) / (Real.log (n : ℝ)) ^ 3 by
      rw [Real.rpow_add hn_pos, Real.rpow_add hn_pos]; ring]
  refine (lt_div_iff₀ (by positivity : 0 < (Real.log (n : ℝ)) ^ 3)).mpr ?_
  have hmul := mul_le_mul_of_nonneg_right hbr (show (0 : ℝ) ≤
    16 * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + 1) * (Real.log (n : ℝ)) ^ 3 by positivity)
  have hm := mul_lt_mul_of_pos_left h (show 0 < Cs by positivity)
  have hCs_ne : Cs ≠ 0 := by positivity
  rw [show Cs * (1 / (512 * Cs) * (n : ℝ) ^ (θ₁ + θ₂ + θ₃)) =
    (1 / 512) * (n : ℝ) ^ (θ₁ + θ₂ + θ₃) by field_simp [hCs_ne]] at hm
  have hrew : (32 * (3 / θ₂) + 66 * (3 / θ₃) + 66 * (3 / θ₁) + 2 +
      (5 / θ₁) * (5 / θ₂) * (5 / θ₃)) * (n : ℝ) ^ γ_s *
      (16 * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + 1) * (Real.log (n : ℝ)) ^ 3) =
      Cs * ((Real.log (n : ℝ)) ^ (T_max₄ + 4) * (n : ℝ) ^ γ_s) := by
    rw [mul_pow, show (Real.log (n : ℝ)) ^ (T_max₄ + 4) =
      (Real.log (n : ℝ)) ^ (T_max₄ + 1) * (Real.log (n : ℝ)) ^ 3 by rw [← pow_add]]
    dsimp only [Cs]; ring
  linarith

private theorem m2_ker_sum_lt
    {α β τ₃ τ_rest θ₁ θ₂ θ₃ v₄ η_V δ_ker X_ker C_log : ℝ}
    {n L₁ L₂ L₃ F H D₁k D₂k D₃k V Im : ℕ}
    {a₁ a₂ a₃ : ℤ} {P₁ P₂ P₃ : Finset ℕ}
    (_hα : 0 < α) (h2β_le2 : 2 * β ≤ 2) (h2βτ_le3 : 2 * β + τ₃ ≤ 3)
    (hn : 4 ≤ n) (hL₃ : 1 ≤ L₃) (hF1 : 1 ≤ F)
    (hF_le : (F : ℝ) ≤ (n : ℝ) ^ τ_rest)
    (hVF_gt : (n : ℝ) ^ (v₄ - η_V) < (V : ℝ) * (F : ℝ))
    (ha₁_H : a₁.natAbs ≤ H) (hH_exp : (H : ℝ) ≤ Real.exp ((n : ℝ) ^ α))
    (hL₃_le : (L₃ : ℝ) ≤ (n : ℝ) ^ τ₃)
    (hL123F_le : ((L₁ * L₂ * L₃ * F : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β))
    (hImF_ge : (1 / 12 : ℝ) * (n : ℝ) ^ (1 - α) ≤ (Im : ℝ) * (F : ℝ))
    (hP₁_sub : P₁ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁))
    (hP₂_sub : P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂))
    (hP₃_sub : P₃ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₃))
    (hP₁_nd : ∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁)
    (hP₂_nd1 : ∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁) (hP₃_nd : ∀ p ∈ P₃, ¬ (p : ℤ) ∣ a₁)
    (hP₁_le : (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁) (hP₂_le : (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂)
    (hP₃_le : (P₃.card : ℝ) ≤ (n : ℝ) ^ θ₃)
    (hcap_ker : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ 16 * (n : ℝ) ^ (3 : ℕ) * Real.exp (2 * (n : ℝ) ^ α) →
      (P₁.filter fun p ↦ p ∣ m).card ≤ D₁k ∧ (P₂.filter fun p ↦ p ∣ m).card ≤ D₂k ∧
      (P₃.filter fun p ↦ p ∣ m).card ≤ D₃k)
    (hD₂k_le : (D₂k : ℝ) ≤ (5 / θ₂) * (n : ℝ) ^ α)
    (hl1k : ((Nat.log 2 D₁k + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hl2k : ((Nat.log 2 D₂k + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hl3k : ((Nat.log 2 D₃k + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hHker_vert : (a₃ * (a₁ / (Int.gcd a₁ a₂ : ℤ))).natAbs ≤ H * H)
    (h384_n : (n : ℝ) ^ (4 * β + τ_rest - 1 + α - 2 * v₄ + 2 * η_V) < (1 / 384) * (n : ℝ) ^ X_ker)
    (hker_n : ∀ (A B D₁ D₂ D₃ : ℕ) (a₁ a₂ : ℤ) (P₁ P₂ P₃ : Finset ℕ) (D : Finset (ℤ × ℤ)),
      P₁ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁) →
      P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂) →
      P₃ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₃) →
      (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁ → (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂ →
      (P₃.card : ℝ) ≤ (n : ℝ) ^ θ₃ →
      (∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁) → (∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁) → (∀ p ∈ P₃, ¬ (p : ℤ) ∣ a₁) →
      (D₂ : ℝ) ≤ (5 / θ₂) * (n : ℝ) ^ α →
      ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
      ((Nat.log 2 D₂ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
      ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
      ((A * B : ℕ) : ℝ) ≤ (n : ℝ) ^ X_ker → D ⊆ nonAxisPrimDirs A B →
      (∀ d ∈ D, (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₁) →
      (∀ d ∈ D, (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₂) →
      (∀ d ∈ D, (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₃) →
      ((∑ d ∈ D,
        (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
        (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
        (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) <
        (n : ℝ) ^ (θ₁ + θ₂ + θ₃ - δ_ker)) :
    let Q₃ := (4 * (L₁ * L₂)) / V
    let G_max := (8 * (L₁ * L₂ * L₃) * L₃) / (V * Im)
    let b_ker : ℤ := a₃ * (a₁ / (Int.gcd a₁ a₂ : ℤ))
    let D_ker := (nonAxisPrimDirs Q₃ G_max).filter fun d ↦ 0 < (a₁ * d.1 + b_ker * d.2).natAbs
    ((∑ d ∈ D_ker,
      (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + b_ker * d.2).card *
      (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + b_ker * d.2).card *
      (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + b_ker * d.2).card : ℕ) : ℝ) <
      (n : ℝ) ^ (θ₁ + θ₂ + θ₃ - δ_ker) := by
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hF_pos : (0 : ℝ) < (F : ℝ) := by exact_mod_cast (by omega : 0 < F)
  have hL123_le : ((L₁ * L₂ * L₃ : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β) :=
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (by omega : 0 < F))).trans hL123F_le
  set Q₃ := (4 * (L₁ * L₂)) / V
  set G_max := (8 * (L₁ * L₂ * L₃) * L₃) / (V * Im)
  set b_ker : ℤ := a₃ * (a₁ / (Int.gcd a₁ a₂ : ℤ))
  set D_ker := (nonAxisPrimDirs Q₃ G_max).filter fun d ↦ 0 < (a₁ * d.1 + b_ker * d.2).natAbs
  have hQ3G_le : ((Q₃ * G_max : ℕ) : ℝ) ≤ (n : ℝ) ^ X_ker := by
    have h1 : ((Q₃ * G_max : ℕ) : ℝ) ≤
        32 * (((L₁ * L₂ * L₃ * F : ℕ) : ℝ) ^ 2 * (F : ℝ)) /
          (((V : ℝ) * (F : ℝ)) ^ 2 * ((Im : ℝ) * (F : ℝ))) := by
      rw [Nat.cast_mul]
      have ha : (Q₃ : ℝ) ≤ ((4 * (L₁ * L₂) : ℕ) : ℝ) / (V : ℝ) := Nat.cast_div_le
      have hb : (G_max : ℝ) ≤ ((8 * (L₁ * L₂ * L₃) * L₃ : ℕ) : ℝ) / ((V * Im : ℕ) : ℝ) :=
        Nat.cast_div_le
      refine (mul_le_mul ha hb (by positivity) (by positivity)).trans_eq ?_
      push_cast; field_simp [hF_pos.ne']; ring
    have hnum2 : ((L₁ * L₂ * L₃ * F : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ (4 * β) := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hL123F_le 2
      rwa [← Real.rpow_natCast ((n : ℝ) ^ (2 * β)), ← Real.rpow_mul hn_pos.le,
        show 2 * β * ((2 : ℕ) : ℝ) = 4 * β by ring] at h
    have hnum : ((L₁ * L₂ * L₃ * F : ℕ) : ℝ) ^ 2 * (F : ℝ) ≤ (n : ℝ) ^ (4 * β + τ_rest) := by
      have hm := mul_le_mul hnum2 hF_le (Nat.cast_nonneg _) (by positivity)
      rwa [← Real.rpow_add hn_pos] at hm
    have hden : (1 / 12 : ℝ) * (n : ℝ) ^ (1 - α + 2 * v₄ - 2 * η_V) ≤
        ((V : ℝ) * (F : ℝ)) ^ 2 * ((Im : ℝ) * (F : ℝ)) := by
      have hVF2 : (n : ℝ) ^ (2 * v₄ - 2 * η_V) ≤ ((V : ℝ) * (F : ℝ)) ^ 2 := by
        have h := pow_le_pow_left₀ (by positivity) hVF_gt.le 2
        rwa [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
          show (v₄ - η_V) * ((2 : ℕ) : ℝ) = 2 * v₄ - 2 * η_V by ring] at h
      have hm := mul_le_mul hVF2 hImF_ge (by positivity) (by positivity)
      rwa [show (n : ℝ) ^ (2 * v₄ - 2 * η_V) * ((1 / 12 : ℝ) * (n : ℝ) ^ (1 - α)) =
        (1 / 12 : ℝ) * ((n : ℝ) ^ (1 - α) * (n : ℝ) ^ (2 * v₄ - 2 * η_V)) by ring,
        ← Real.rpow_add hn_pos,
        show (1 - α) + (2 * v₄ - 2 * η_V) = 1 - α + 2 * v₄ - 2 * η_V by ring] at hm
    have h2 : 32 * (((L₁ * L₂ * L₃ * F : ℕ) : ℝ) ^ 2 * (F : ℝ)) /
          (((V : ℝ) * (F : ℝ)) ^ 2 * ((Im : ℝ) * (F : ℝ))) ≤
        384 * (n : ℝ) ^ (4 * β + τ_rest - 1 + α - 2 * v₄ + 2 * η_V) := by
      refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by norm_num))
        (by positivity) hden).trans_eq ?_
      rw [show 32 * (n : ℝ) ^ (4 * β + τ_rest) /
          ((1 / 12 : ℝ) * (n : ℝ) ^ (1 - α + 2 * v₄ - 2 * η_V)) =
        384 * ((n : ℝ) ^ (4 * β + τ_rest) / (n : ℝ) ^ (1 - α + 2 * v₄ - 2 * η_V)) by ring,
        ← Real.rpow_sub hn_pos]
      congr 2; ring
    have h384lt := mul_lt_mul_of_pos_left h384_n (by norm_num : (0 : ℝ) < 384)
    rw [show 384 * (1 / 384 * (n : ℝ) ^ X_ker) = (n : ℝ) ^ X_ker by ring] at h384lt
    exact (h1.trans h2).trans h384lt.le
  have hker_val : ∀ d ∈ D_ker,
      ((a₁ * d.1 + b_ker * d.2).natAbs : ℝ) ≤
        16 * (n : ℝ) ^ (3 : ℕ) * Real.exp (2 * (n : ℝ) ^ α) := by
    intro d hd
    have hmem := Finset.mem_filter.mp (Finset.mem_filter.mp hd).1
    rcases Finset.mem_product.mp hmem.1 with ⟨hx, hy⟩
    rcases Finset.mem_Icc.mp hx with ⟨hx1, hx2⟩
    have hd1 : d.1.natAbs ≤ Q₃ := by omega
    have hd2 : d.2.natAbs ≤ G_max := by
      rcases Finset.mem_union.mp hy with hyl | hyr
      · rcases Finset.mem_Icc.mp hyl with ⟨ha, hb⟩; omega
      · rcases Finset.mem_Icc.mp hyr with ⟨ha, hb⟩; omega
    have hQ3_le : (Q₃ : ℝ) ≤ 4 * (n : ℝ) ^ (2 : ℕ) := by
      have h1 : Q₃ ≤ 4 * (L₁ * L₂ * L₃) := (Nat.div_le_self _ _).trans
        (Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_right _ (by omega : 0 < L₃)))
      exact (Nat.cast_le.mpr h1).trans (by
        rw [Nat.cast_mul, Nat.cast_ofNat, ← Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_left
          (hL123_le.trans (Real.rpow_le_rpow_of_exponent_le h1n (by push_cast; linarith)))
          (by norm_num))
    have hGm_le : (G_max : ℝ) ≤ 8 * (n : ℝ) ^ (3 : ℕ) := by
      have h1 : G_max ≤ 8 * ((L₁ * L₂ * L₃) * L₃) :=
        (Nat.div_le_self _ _).trans_eq (mul_assoc _ _ _)
      have hm : ((L₁ * L₂ * L₃ : ℕ) : ℝ) * (L₃ : ℝ) ≤ (n : ℝ) ^ (3 : ℕ) := by
        have hmul := mul_le_mul hL123_le hL₃_le (Nat.cast_nonneg _) (by positivity)
        rw [← Real.rpow_add hn_pos] at hmul
        refine hmul.trans ?_
        rw [← Real.rpow_natCast (n : ℝ) 3]
        exact Real.rpow_le_rpow_of_exponent_le h1n (by push_cast; linarith)
      refine (Nat.cast_le.mpr h1).trans ?_
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left hm (by norm_num)
    have htri := Int.natAbs_add_le (a₁ * d.1) (b_ker * d.2)
    rw [Int.natAbs_mul, Int.natAbs_mul] at htri
    have htri_r : ((a₁ * d.1 + b_ker * d.2).natAbs : ℝ) ≤
        (a₁.natAbs : ℝ) * (d.1.natAbs : ℝ) + (b_ker.natAbs : ℝ) * (d.2.natAbs : ℝ) := by
      exact_mod_cast htri
    have ha1_e : (a₁.natAbs : ℝ) ≤ Real.exp (2 * (n : ℝ) ^ α) :=
      ((Nat.cast_le.mpr ha₁_H).trans hH_exp).trans
        (Real.exp_le_exp.mpr (by linarith [show (0 : ℝ) ≤ (n : ℝ) ^ α by positivity]))
    have hbker_e : (b_ker.natAbs : ℝ) ≤ Real.exp (2 * (n : ℝ) ^ α) := by
      have h1 : (b_ker.natAbs : ℝ) ≤ (H : ℝ) * (H : ℝ) := by exact_mod_cast hHker_vert
      have hm := mul_le_mul hH_exp hH_exp (Nat.cast_nonneg _) (Real.exp_nonneg _)
      rw [← Real.exp_add, ← two_mul] at hm
      exact h1.trans hm
    have h1n3 : (n : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) ^ (3 : ℕ) :=
      pow_le_pow_right₀ h1n (by decide : 2 ≤ 3)
    have ht1 : (a₁.natAbs : ℝ) * (d.1.natAbs : ℝ) ≤
        4 * (n : ℝ) ^ (3 : ℕ) * Real.exp (2 * (n : ℝ) ^ α) := by
      have hQ3' : (Q₃ : ℝ) ≤ 4 * (n : ℝ) ^ (3 : ℕ) :=
        hQ3_le.trans (mul_le_mul_of_nonneg_left h1n3 (by norm_num))
      have hm := mul_le_mul ha1_e ((Nat.cast_le.mpr hd1).trans hQ3')
        (Nat.cast_nonneg _) (Real.exp_nonneg _)
      linarith
    have ht2 : (b_ker.natAbs : ℝ) * (d.2.natAbs : ℝ) ≤
        8 * (n : ℝ) ^ (3 : ℕ) * Real.exp (2 * (n : ℝ) ^ α) := by
      have hm := mul_le_mul hbker_e ((Nat.cast_le.mpr hd2).trans hGm_le)
        (Nat.cast_nonneg _) (Real.exp_nonneg _)
      linarith
    have hpos_e : (0 : ℝ) ≤ (n : ℝ) ^ (3 : ℕ) * Real.exp (2 * (n : ℝ) ^ α) := by positivity
    linarith
  exact hker_n Q₃ G_max D₁k D₂k D₃k a₁ b_ker P₁ P₂ P₃ D_ker hP₁_sub hP₂_sub hP₃_sub
    hP₁_le hP₂_le hP₃_le hP₁_nd hP₂_nd1 hP₃_nd hD₂k_le hl1k hl2k hl3k hQ3G_le
    (Finset.filter_subset _ _)
    (fun d hd ↦ by
      have heq : (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + b_ker * d.2) =
          P₁.filter fun p ↦ p ∣ (a₁ * d.1 + b_ker * d.2).natAbs := by
        ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
      rw [heq]; exact (hcap_ker _ (Finset.mem_filter.mp hd).2 (hker_val d hd)).1)
    (fun d hd ↦ by
      have heq : (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + b_ker * d.2) =
          P₂.filter fun p ↦ p ∣ (a₁ * d.1 + b_ker * d.2).natAbs := by
        ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
      rw [heq]; exact (hcap_ker _ (Finset.mem_filter.mp hd).2 (hker_val d hd)).2.1)
    (fun d hd ↦ by
      have heq : (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + b_ker * d.2) =
          P₃.filter fun p ↦ p ∣ (a₁ * d.1 + b_ker * d.2).natAbs := by
        ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
      rw [heq]; exact (hcap_ker _ (Finset.mem_filter.mp hd).2 (hker_val d hd)).2.2)

private theorem m2_du_T1_T2_T3_bounds
    {α β τ₃ τ_rest θ₁ θ₂ θ₃ v₄ η_V X_du : ℝ}
    {n L₁ L₂ L₃ F H D₁ D₂ D₃ V : ℕ}
    {a₁ a₂ : ℤ} {P₁ P₂ P₃ : Finset ℕ}
    (hθ₁_pos : 0 < θ₁) (hθ₂_pos : 0 < θ₂) (hθ₃_pos : 0 < θ₃)
    (hn : 4 ≤ n) (hF1 : 1 ≤ F)
    (hF_le : (F : ℝ) ≤ (n : ℝ) ^ τ_rest)
    (hVF_gt : (n : ℝ) ^ (v₄ - η_V) < (V : ℝ) * (F : ℝ))
    (hL₃_le : (L₃ : ℝ) ≤ (n : ℝ) ^ τ₃)
    (hL123F_le : ((L₁ * L₂ * L₃ * F : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β))
    (hP₂_sub : P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂))
    (hP₂_nd1 : ∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁)
    (hP₁_le : (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁)
    (hP₂_le : (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂)
    (hP₃_le : (P₃.card : ℝ) ≤ (n : ℝ) ^ θ₃)
    (hD₁_le : (D₁ : ℝ) ≤ (3 / θ₁) * (n : ℝ) ^ α) (hD₂_le : (D₂ : ℝ) ≤ (3 / θ₂) * (n : ℝ) ^ α)
    (hD₃_le : (D₃ : ℝ) ≤ (3 / θ₃) * (n : ℝ) ^ α)
    (h16_n : (n : ℝ) ^ (2 * β + τ₃ + τ_rest - 2 * v₄ + 2 * η_V) < (1 / 16) * (n : ℝ) ^ X_du) :
    let p₁_min := ⌊(1 / 2 : ℝ) * (n : ℝ) ^ θ₁⌋₊ + 1
    let p₃_min := ⌊(1 / 2 : ℝ) * (n : ℝ) ^ θ₃⌋₊ + 1
    let H_du := 8 * n ^ 2 * H
    let Q₁ := (4 * (L₂ * L₃)) / V
    let Q₂ := (4 * (L₁ * L₃)) / V
    let D_1 := (nonAxisPrimDirs ((4 * (L₁ * L₃)) / (V * p₁_min))
        ((4 * (L₂ * L₃)) / (V * p₁_min))).filter fun d ↦
      0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H_du
    let D_3 := (nonAxisPrimDirs ((4 * (L₁ * L₃)) / (V * p₃_min))
        ((4 * (L₂ * L₃)) / (V * p₃_min))).filter fun d ↦
      0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H_du
    ((Q₂ * Q₁ : ℕ) : ℝ) ≤ (n : ℝ) ^ X_du ∧
    ((2 * ((4 * (L₁ * L₃)) / (V * p₁_min * p₃_min)) *
        ((4 * (L₂ * L₃)) / (V * p₁_min * p₃_min)) * (P₁.card * D₂ * P₃.card) : ℕ) : ℝ) ≤
      32 * (n : ℝ) ^ (X_du - θ₁ - θ₃ + α) * (3 / θ₂) ∧
    ((P₁.card * D₃ *
        ∑ d ∈ D_1, (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) ≤
      (3 / θ₃) * (2 * (n : ℝ) ^ (θ₁ + θ₂ + α) + 64 * (n : ℝ) ^ (X_du - θ₁ + α)) ∧
    ((P₃.card * D₁ *
        ∑ d ∈ D_3, (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) ≤
      (3 / θ₁) * (2 * (n : ℝ) ^ (θ₃ + θ₂ + α) + 64 * (n : ℝ) ^ (X_du - θ₃ + α)) := by
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hF_pos : (0 : ℝ) < (F : ℝ) := by exact_mod_cast (by omega : 0 < F)
  set H_du := 8 * (n ^ 2) * H
  set p₁_min := ⌊(1 / 2 : ℝ) * (n : ℝ) ^ θ₁⌋₊ + 1
  set p₂_min := ⌊(1 / 2 : ℝ) * (n : ℝ) ^ θ₂⌋₊ + 1
  set p₃_min := ⌊(1 / 2 : ℝ) * (n : ℝ) ^ θ₃⌋₊ + 1
  have hp₁_gt : (1 / 2 : ℝ) * (n : ℝ) ^ θ₁ < (p₁_min : ℝ) := by
    dsimp only [p₁_min]; push_cast; exact Nat.lt_floor_add_one _
  have hp₂_gt : (1 / 2 : ℝ) * (n : ℝ) ^ θ₂ < (p₂_min : ℝ) := by
    dsimp only [p₂_min]; push_cast; exact Nat.lt_floor_add_one _
  have hp₃_gt : (1 / 2 : ℝ) * (n : ℝ) ^ θ₃ < (p₃_min : ℝ) := by
    dsimp only [p₃_min]; push_cast; exact Nat.lt_floor_add_one _
  have hP₂_pr : ∀ p ∈ P₂, Nat.Prime p := fun p hp ↦ mem_scaledPrimeBand_prime (hP₂_sub hp)
  have hP₂_min : ∀ p ∈ P₂, p₂_min ≤ p := fun p hp ↦
    Nat.succ_le_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hP₂_sub hp)).1).1
  set Q₁ := (4 * (L₂ * L₃)) / V; set Q₂ := (4 * (L₁ * L₃)) / V
  set Q₁₃ := V * p₁_min * p₃_min; set R₁ := V * p₁_min; set R₃ := V * p₃_min
  set D_1 := (nonAxisPrimDirs ((4 * (L₁ * L₃)) / R₁) ((4 * (L₂ * L₃)) / R₁)).filter fun d ↦
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H_du
  set D_3 := (nonAxisPrimDirs ((4 * (L₁ * L₃)) / R₃) ((4 * (L₂ * L₃)) / R₃)).filter fun d ↦
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H_du
  have hQ2Q1_le : ((Q₂ * Q₁ : ℕ) : ℝ) ≤ (n : ℝ) ^ X_du := by
    have h1 : ((Q₂ * Q₁ : ℕ) : ℝ) ≤
        16 * (((L₁ * L₂ * L₃ * F : ℕ) : ℝ) * (L₃ : ℝ) * (F : ℝ)) / ((V : ℝ) * (F : ℝ)) ^ 2 := by
      rw [Nat.cast_mul]
      have ha : (Q₂ : ℝ) ≤ (4 * (L₁ * L₃) : ℕ) / (V : ℝ) := Nat.cast_div_le
      have hb : (Q₁ : ℝ) ≤ (4 * (L₂ * L₃) : ℕ) / (V : ℝ) := Nat.cast_div_le
      refine (mul_le_mul ha hb (by positivity) (by positivity)).trans_eq ?_
      push_cast; field_simp [hF_pos.ne']; ring
    have hnum : ((L₁ * L₂ * L₃ * F : ℕ) : ℝ) * (L₃ : ℝ) * (F : ℝ) ≤
        (n : ℝ) ^ (2 * β + τ₃ + τ_rest) := by
      have hm1 := mul_le_mul hL123F_le hL₃_le (by positivity) (by positivity)
      have hm2 := mul_le_mul hm1 hF_le (by positivity) (by positivity)
      rwa [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos] at hm2
    have hVF2 : (n : ℝ) ^ (2 * v₄ - 2 * η_V) ≤ ((V : ℝ) * (F : ℝ)) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hVF_gt.le 2
      rwa [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
        show (v₄ - η_V) * ((2 : ℕ) : ℝ) = 2 * v₄ - 2 * η_V by ring] at h
    have h2 : 16 * (((L₁ * L₂ * L₃ * F : ℕ) : ℝ) * (L₃ : ℝ) * (F : ℝ)) /
          ((V : ℝ) * (F : ℝ)) ^ 2 ≤
        16 * (n : ℝ) ^ (2 * β + τ₃ + τ_rest - 2 * v₄ + 2 * η_V) := by
      refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by norm_num))
        (by positivity) hVF2).trans_eq ?_
      rw [mul_div_assoc, ← Real.rpow_sub hn_pos]; congr 2; ring
    have h16lt := mul_lt_mul_of_pos_left h16_n (by norm_num : (0 : ℝ) < 16)
    rw [show 16 * (1 / 16 * (n : ℝ) ^ X_du) = (n : ℝ) ^ X_du by ring] at h16lt
    exact (h1.trans h2).trans h16lt.le
  have hdiv_r : ∀ p_m : ℕ, ∀ c_p γ_p : ℝ, 0 < c_p → c_p * (n : ℝ) ^ γ_p < (p_m : ℝ) →
      (((4 * (L₁ * L₃)) / (V * p_m) * ((4 * (L₂ * L₃)) / (V * p_m)) : ℕ) : ℝ) ≤
        (1 / c_p ^ 2) * (n : ℝ) ^ (X_du - 2 * γ_p) := by
    intro p_m c_p γ_p hcp hpm
    have h1 : (((4 * (L₁ * L₃)) / (V * p_m) * ((4 * (L₂ * L₃)) / (V * p_m)) : ℕ) : ℝ) ≤
        ((Q₂ * Q₁ : ℕ) : ℝ) / (p_m : ℝ) ^ 2 := by
      rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.cast_mul, Nat.cast_mul]
      exact (mul_le_mul Nat.cast_div_le Nat.cast_div_le (by positivity) (by positivity)).trans_eq
        (by ring)
    have hpm2 : c_p ^ 2 * (n : ℝ) ^ (2 * γ_p) ≤ (p_m : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hpm.le 2
      rwa [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ γ_p), ← Real.rpow_mul hn_pos.le,
        show γ_p * ((2 : ℕ) : ℝ) = 2 * γ_p by ring] at h
    refine h1.trans ((div_le_div₀ (by positivity) hQ2Q1_le (by positivity) hpm2).trans_eq ?_)
    rw [show (n : ℝ) ^ X_du / (c_p ^ 2 * (n : ℝ) ^ (2 * γ_p)) =
      (1 / c_p ^ 2) * ((n : ℝ) ^ X_du / (n : ℝ) ^ (2 * γ_p)) by ring,
      ← Real.rpow_sub hn_pos]
  have hT1 : ((2 * ((4 * (L₁ * L₃)) / Q₁₃) * ((4 * (L₂ * L₃)) / Q₁₃) *
      (P₁.card * D₂ * P₃.card) : ℕ) : ℝ) ≤ 32 * (n : ℝ) ^ (X_du - θ₁ - θ₃ + α) * (3 / θ₂) := by
    have hgt : (1 / 4 : ℝ) * (n : ℝ) ^ (θ₁ + θ₃) < ((p₁_min * p₃_min : ℕ) : ℝ) := by
      push_cast
      have hm := mul_lt_mul'' hp₁_gt hp₃_gt (by positivity) (by positivity)
      rwa [show (1 / 2 : ℝ) * (n : ℝ) ^ θ₁ * ((1 / 2 : ℝ) * (n : ℝ) ^ θ₃) =
        (1 / 4 : ℝ) * ((n : ℝ) ^ θ₁ * (n : ℝ) ^ θ₃) by ring, ← Real.rpow_add hn_pos] at hm
    have hq : (((4 * (L₁ * L₃)) / (V * (p₁_min * p₃_min)) *
        ((4 * (L₂ * L₃)) / (V * (p₁_min * p₃_min))) : ℕ) : ℝ) ≤
        16 * (n : ℝ) ^ (X_du - 2 * θ₁ - 2 * θ₃) :=
      (hdiv_r (p₁_min * p₃_min) (1 / 4) (θ₁ + θ₃) (by norm_num) hgt).trans_eq (by
        rw [show (1 : ℝ) / (1 / 4 : ℝ) ^ 2 = 16 by norm_num]; congr 2; ring)
    have hQ13_eq : Q₁₃ = V * (p₁_min * p₃_min) := by dsimp only [Q₁₃]; ring
    rw [← hQ13_eq] at hq
    have hP13 : (P₁.card : ℝ) * (D₂ : ℝ) * (P₃.card : ℝ) ≤ (3 / θ₂) * (n : ℝ) ^ (θ₁ + θ₃ + α) := by
      have hm := mul_le_mul (mul_le_mul hP₁_le hD₂_le (by positivity) (by positivity)) hP₃_le
        (by positivity) (by positivity)
      refine hm.trans_eq ?_
      rw [show (n : ℝ) ^ θ₁ * ((3 / θ₂) * (n : ℝ) ^ α) * (n : ℝ) ^ θ₃ =
        (3 / θ₂) * ((n : ℝ) ^ θ₁ * (n : ℝ) ^ θ₃ * (n : ℝ) ^ α) by ring,
        ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    have hL : ((2 * ((4 * (L₁ * L₃)) / Q₁₃) * ((4 * (L₂ * L₃)) / Q₁₃) *
        (P₁.card * D₂ * P₃.card) : ℕ) : ℝ) =
        2 * (((4 * (L₁ * L₃)) / Q₁₃ * ((4 * (L₂ * L₃)) / Q₁₃) : ℕ) : ℝ) *
          ((P₁.card : ℝ) * (D₂ : ℝ) * (P₃.card : ℝ)) := by push_cast; ring
    rw [hL]
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 2)) hP13
      (by positivity) (by positivity)
    refine hm.trans_eq ?_
    rw [show 2 * (16 * (n : ℝ) ^ (X_du - 2 * θ₁ - 2 * θ₃)) *
        ((3 / θ₂) * (n : ℝ) ^ (θ₁ + θ₃ + α)) =
        32 * ((n : ℝ) ^ (X_du - 2 * θ₁ - 2 * θ₃) * (n : ℝ) ^ (θ₁ + θ₃ + α)) * (3 / θ₂) by ring,
      ← Real.rpow_add hn_pos]
    congr 3; ring
  have hP₂_q : (P₂.card : ℝ) / (p₂_min : ℝ) ≤ 2 :=
    (div_le_iff₀ (lt_trans (by positivity) hp₂_gt)).mpr (by linarith)
  have hT2 : ((P₁.card * D₃ *
      ∑ d ∈ D_1, (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) ≤
      (3 / θ₃) * (2 * (n : ℝ) ^ (θ₁ + θ₂ + α) + 64 * (n : ℝ) ^ (X_du - θ₁ + α)) := by
    have hs := primDir_sum_deg_le_nat (a₂ := a₂) (Nat.succ_pos _) hP₂_pr hP₂_min hP₂_nd1
      (show D_1 ⊆ nonAxisPrimDirs ((4 * (L₁ * L₃)) / R₁) ((4 * (L₂ * L₃)) / R₁) from
        Finset.filter_subset _ _)
    have hq := (hdiv_r p₁_min (1 / 2) θ₁ (by norm_num) hp₁_gt).trans_eq (by
      rw [show (1 : ℝ) / (1 / 2 : ℝ) ^ 2 = 4 by norm_num])
    set N_R1 := (4 * (L₁ * L₃)) / R₁ * ((4 * (L₂ * L₃)) / R₁)
    have hs_r : ((∑ d ∈ D_1,
          (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) ≤
        2 * (n : ℝ) ^ θ₂ + 64 * (n : ℝ) ^ (X_du - 2 * θ₁) := by
      have h1 : ((∑ d ∈ D_1,
            (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) ≤
          (P₂.card : ℝ) * (2 + 8 * (N_R1 : ℝ) / (p₂_min : ℝ)) := by
        have hn1 : ((∑ d ∈ D_1,
              (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) ≤
            (P₂.card : ℝ) * (2 + ((8 * N_R1 / p₂_min : ℕ) : ℝ)) := by
          exact_mod_cast hs
        have hd : ((8 * N_R1 / p₂_min : ℕ) : ℝ) ≤ 8 * (N_R1 : ℝ) / (p₂_min : ℝ) := by
          have := (Nat.cast_div_le : ((8 * N_R1 / p₂_min : ℕ) : ℝ) ≤
            ((8 * N_R1 : ℕ) : ℝ) / (p₂_min : ℝ))
          push_cast at this ⊢; exact this
        exact hn1.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
      have h2 : (P₂.card : ℝ) * (8 * (N_R1 : ℝ) / (p₂_min : ℝ)) ≤
          64 * (n : ℝ) ^ (X_du - 2 * θ₁) := by
        rw [show (P₂.card : ℝ) * (8 * (N_R1 : ℝ) / (p₂_min : ℝ)) =
          8 * ((P₂.card : ℝ) / (p₂_min : ℝ)) * (N_R1 : ℝ) by ring]
        have hm := mul_le_mul (mul_le_mul_of_nonneg_left hP₂_q (by norm_num : (0 : ℝ) ≤ 8)) hq
          (by positivity) (by positivity)
        linarith
      linarith [show (P₂.card : ℝ) * (2 + 8 * (N_R1 : ℝ) / (p₂_min : ℝ)) =
        2 * (P₂.card : ℝ) + (P₂.card : ℝ) * (8 * (N_R1 : ℝ) / (p₂_min : ℝ)) by ring]
    have hP1D3 : ((P₁.card * D₃ : ℕ) : ℝ) ≤ (3 / θ₃) * (n : ℝ) ^ (θ₁ + α) := by
      rw [Nat.cast_mul]
      have hm := mul_le_mul hP₁_le hD₃_le (by positivity) (by positivity)
      rwa [show (n : ℝ) ^ θ₁ * ((3 / θ₃) * (n : ℝ) ^ α) =
        (3 / θ₃) * (n : ℝ) ^ (θ₁ + α) by rw [Real.rpow_add hn_pos]; ring] at hm
    rw [Nat.cast_mul]
    have hm := mul_le_mul hP1D3 hs_r (Nat.cast_nonneg _) (by positivity)
    refine hm.trans_eq ?_
    rw [show (3 / θ₃) * (n : ℝ) ^ (θ₁ + α) * (2 * (n : ℝ) ^ θ₂ + 64 * (n : ℝ) ^ (X_du - 2 * θ₁)) =
      (3 / θ₃) * (2 * ((n : ℝ) ^ (θ₁ + α) * (n : ℝ) ^ θ₂) +
        64 * ((n : ℝ) ^ (θ₁ + α) * (n : ℝ) ^ (X_du - 2 * θ₁))) by ring,
      ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    congr 2; · congr 2; ring
    · congr 2; ring
  have hT3 : ((P₃.card * D₁ *
      ∑ d ∈ D_3, (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) ≤
      (3 / θ₁) * (2 * (n : ℝ) ^ (θ₃ + θ₂ + α) + 64 * (n : ℝ) ^ (X_du - θ₃ + α)) := by
    have hs := primDir_sum_deg_le_nat (a₂ := a₂) (Nat.succ_pos _) hP₂_pr hP₂_min hP₂_nd1
      (show D_3 ⊆ nonAxisPrimDirs ((4 * (L₁ * L₃)) / R₃) ((4 * (L₂ * L₃)) / R₃) from
        Finset.filter_subset _ _)
    have hq := (hdiv_r p₃_min (1 / 2) θ₃ (by norm_num) hp₃_gt).trans_eq (by
      rw [show (1 : ℝ) / (1 / 2 : ℝ) ^ 2 = 4 by norm_num])
    set N_R3 := (4 * (L₁ * L₃)) / R₃ * ((4 * (L₂ * L₃)) / R₃)
    have hs_r : ((∑ d ∈ D_3,
          (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) ≤
        2 * (n : ℝ) ^ θ₂ + 64 * (n : ℝ) ^ (X_du - 2 * θ₃) := by
      have h1 : ((∑ d ∈ D_3,
            (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) ≤
          (P₂.card : ℝ) * (2 + 8 * (N_R3 : ℝ) / (p₂_min : ℝ)) := by
        have hn1 : ((∑ d ∈ D_3,
              (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) ≤
            (P₂.card : ℝ) * (2 + ((8 * N_R3 / p₂_min : ℕ) : ℝ)) := by
          exact_mod_cast hs
        have hd : ((8 * N_R3 / p₂_min : ℕ) : ℝ) ≤ 8 * (N_R3 : ℝ) / (p₂_min : ℝ) := by
          have := (Nat.cast_div_le : ((8 * N_R3 / p₂_min : ℕ) : ℝ) ≤
            ((8 * N_R3 : ℕ) : ℝ) / (p₂_min : ℝ))
          push_cast at this ⊢; exact this
        exact hn1.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
      have h2 : (P₂.card : ℝ) * (8 * (N_R3 : ℝ) / (p₂_min : ℝ)) ≤
          64 * (n : ℝ) ^ (X_du - 2 * θ₃) := by
        rw [show (P₂.card : ℝ) * (8 * (N_R3 : ℝ) / (p₂_min : ℝ)) =
          8 * ((P₂.card : ℝ) / (p₂_min : ℝ)) * (N_R3 : ℝ) by ring]
        have hm := mul_le_mul (mul_le_mul_of_nonneg_left hP₂_q (by norm_num : (0 : ℝ) ≤ 8)) hq
          (by positivity) (by positivity)
        linarith
      linarith [show (P₂.card : ℝ) * (2 + 8 * (N_R3 : ℝ) / (p₂_min : ℝ)) =
        2 * (P₂.card : ℝ) + (P₂.card : ℝ) * (8 * (N_R3 : ℝ) / (p₂_min : ℝ)) by ring]
    have hP3D1 : ((P₃.card * D₁ : ℕ) : ℝ) ≤ (3 / θ₁) * (n : ℝ) ^ (θ₃ + α) := by
      rw [Nat.cast_mul]
      have hm := mul_le_mul hP₃_le hD₁_le (by positivity) (by positivity)
      rwa [show (n : ℝ) ^ θ₃ * ((3 / θ₁) * (n : ℝ) ^ α) =
        (3 / θ₁) * (n : ℝ) ^ (θ₃ + α) by rw [Real.rpow_add hn_pos]; ring] at hm
    rw [Nat.cast_mul]
    have hm := mul_le_mul hP3D1 hs_r (Nat.cast_nonneg _) (by positivity)
    refine hm.trans_eq ?_
    rw [show (3 / θ₁) * (n : ℝ) ^ (θ₃ + α) * (2 * (n : ℝ) ^ θ₂ + 64 * (n : ℝ) ^ (X_du - 2 * θ₃)) =
      (3 / θ₁) * (2 * ((n : ℝ) ^ (θ₃ + α) * (n : ℝ) ^ θ₂) +
        64 * ((n : ℝ) ^ (θ₃ + α) * (n : ℝ) ^ (X_du - 2 * θ₃))) by ring,
      ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    congr 2; · congr 2; ring
    · congr 2; ring
  exact ⟨hQ2Q1_le, hT1, hT2, hT3⟩

private theorem close_M2_nonhoriz_six_terms
    {α β τ₃ τ_rest θ₁ θ₂ θ₃ v₄ η_V δ_du δ_ker X_du X_ker C_log : ℝ}
    {T_max₄ n L₁ L₂ L₃ F H D₁ D₂ D₃ D₁k D₂k D₃k D₄ V Im : ℕ}
    {a₁ a₂ a₃ : ℤ} {P₁ P₂ P₃ : Finset ℕ} {M₂ : Finset (ℕ × ℕ × ℕ)}
    (hα : 0 < α) (hθ₁_pos : 0 < θ₁) (hθ₂_pos : 0 < θ₂) (hθ₃_pos : 0 < θ₃)
    (h2β_le2 : 2 * β ≤ 2) (h2βτ_le3 : 2 * β + τ₃ ≤ 3)
    (hn : 4 ≤ n) (hL₃ : 1 ≤ L₃) (hF1 : 1 ≤ F)
    (hF_le : (F : ℝ) ≤ (n : ℝ) ^ τ_rest)
    (hVF_gt : (n : ℝ) ^ (v₄ - η_V) < (V : ℝ) * (F : ℝ))
    (ha₁_H : a₁.natAbs ≤ H) (hH_exp : (H : ℝ) ≤ Real.exp ((n : ℝ) ^ α))
    (hL₃_le : (L₃ : ℝ) ≤ (n : ℝ) ^ τ₃)
    (hL123F_le : ((L₁ * L₂ * L₃ * F : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β))
    (hImF_ge : (1 / 12 : ℝ) * (n : ℝ) ^ (1 - α) ≤ (Im : ℝ) * (F : ℝ))
    (hP₁_sub : P₁ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁))
    (hP₂_sub : P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂))
    (hP₃_sub : P₃ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₃))
    (hP₁_nd : ∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁)
    (hP₂_nd1 : ∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁) (hP₃_nd : ∀ p ∈ P₃, ¬ (p : ℤ) ∣ a₁)
    (hP₁_ge : (1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ) ≤ (P₁.card : ℝ))
    (hP₁_le : (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁)
    (hP₂_ge : (1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ) ≤ (P₂.card : ℝ))
    (hP₂_le : (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂)
    (hP₃_ge : (1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ) ≤ (P₃.card : ℝ))
    (hP₃_le : (P₃.card : ℝ) ≤ (n : ℝ) ^ θ₃)
    (hcap_du : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ 8 * (n : ℝ) ^ (2 : ℕ) * Real.exp ((n : ℝ) ^ α) →
      (P₁.filter fun p ↦ p ∣ m).card ≤ D₁ ∧ (P₂.filter fun p ↦ p ∣ m).card ≤ D₂ ∧
      (P₃.filter fun p ↦ p ∣ m).card ≤ D₃)
    (hcap_ker : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ 16 * (n : ℝ) ^ (3 : ℕ) * Real.exp (2 * (n : ℝ) ^ α) →
      (P₁.filter fun p ↦ p ∣ m).card ≤ D₁k ∧ (P₂.filter fun p ↦ p ∣ m).card ≤ D₂k ∧
      (P₃.filter fun p ↦ p ∣ m).card ≤ D₃k)
    (hD₁_le : (D₁ : ℝ) ≤ (3 / θ₁) * (n : ℝ) ^ α) (hD₂_le : (D₂ : ℝ) ≤ (3 / θ₂) * (n : ℝ) ^ α)
    (hD₃_le : (D₃ : ℝ) ≤ (3 / θ₃) * (n : ℝ) ^ α)
    (hD₁k_le : (D₁k : ℝ) ≤ (5 / θ₁) * (n : ℝ) ^ α)
    (hD₂k_le : (D₂k : ℝ) ≤ (5 / θ₂) * (n : ℝ) ^ α)
    (hD₃k_le : (D₃k : ℝ) ≤ (5 / θ₃) * (n : ℝ) ^ α)
    (hl1 : ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hl2 : ((Nat.log 2 D₂ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hl3 : ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hl1k : ((Nat.log 2 D₁k + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hl2k : ((Nat.log 2 D₂k + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hl3k : ((Nat.log 2 D₃k + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hl4 : ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hM_lb : P₁.card * P₂.card * P₃.card ≤ 16 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * M₂.card)
    (hHdu_real : ((8 * n ^ 2 * H : ℕ) : ℝ) ≤ 8 * (n : ℝ) ^ (2 : ℕ) * Real.exp ((n : ℝ) ^ α))
    (hHker_vert : (a₃ * (a₁ / (Int.gcd a₁ a₂ : ℤ))).natAbs ≤ H * H)
    (h16_n : (n : ℝ) ^ (2 * β + τ₃ + τ_rest - 2 * v₄ + 2 * η_V) < (1 / 16) * (n : ℝ) ^ X_du)
    (h384_n : (n : ℝ) ^ (4 * β + τ_rest - 1 + α - 2 * v₄ + 2 * η_V) < (1 / 384) * (n : ℝ) ^ X_ker)
    (hSum_n : (32 * (n : ℝ) ^ (X_du - θ₁ - θ₃ + α) * (3 / θ₂) +
        (3 / θ₃) * (2 * (n : ℝ) ^ (θ₁ + θ₂ + α) + 64 * (n : ℝ) ^ (X_du - θ₁ + α)) +
        (3 / θ₁) * (2 * (n : ℝ) ^ (θ₃ + θ₂ + α) + 64 * (n : ℝ) ^ (X_du - θ₃ + α)) +
        (n : ℝ) ^ (θ₁ + θ₂ + θ₃ - δ_du) +
        (5 / θ₁) * (5 / θ₂) * (5 / θ₃) * (n : ℝ) ^ (3 * α) +
        (n : ℝ) ^ (θ₁ + θ₂ + θ₃ - δ_ker)) *
        (16 * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + 1)) <
      ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
      ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)) *
      ((1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ)))
    (hdu_n : ∀ (A B D₁ D₂ D₃ : ℕ) (a₁ a₂ : ℤ) (P₁ P₂ P₃ : Finset ℕ) (D : Finset (ℤ × ℤ)),
      P₁ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁) →
      P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂) →
      P₃ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₃) →
      (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁ → (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂ →
      (P₃.card : ℝ) ≤ (n : ℝ) ^ θ₃ →
      (∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁) → (∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁) → (∀ p ∈ P₃, ¬ (p : ℤ) ∣ a₁) →
      (D₂ : ℝ) ≤ (3 / θ₂) * (n : ℝ) ^ α →
      ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
      ((Nat.log 2 D₂ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
      ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
      ((A * B : ℕ) : ℝ) ≤ (n : ℝ) ^ X_du → D ⊆ nonAxisPrimDirs A B →
      (∀ d ∈ D, (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₁) →
      (∀ d ∈ D, (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₂) →
      (∀ d ∈ D, (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₃) →
      ((∑ d ∈ D,
        (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
        (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
        (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) <
        (n : ℝ) ^ (θ₁ + θ₂ + θ₃ - δ_du))
    (hker_n : ∀ (A B D₁ D₂ D₃ : ℕ) (a₁ a₂ : ℤ) (P₁ P₂ P₃ : Finset ℕ) (D : Finset (ℤ × ℤ)),
      P₁ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁) →
      P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂) →
      P₃ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₃) →
      (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁ → (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂ →
      (P₃.card : ℝ) ≤ (n : ℝ) ^ θ₃ →
      (∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁) → (∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁) → (∀ p ∈ P₃, ¬ (p : ℤ) ∣ a₁) →
      (D₂ : ℝ) ≤ (5 / θ₂) * (n : ℝ) ^ α →
      ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
      ((Nat.log 2 D₂ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
      ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
      ((A * B : ℕ) : ℝ) ≤ (n : ℝ) ^ X_ker → D ⊆ nonAxisPrimDirs A B →
      (∀ d ∈ D, (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₁) →
      (∀ d ∈ D, (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₂) →
      (∀ d ∈ D, (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₃) →
      ((∑ d ∈ D,
        (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
        (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
        (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) <
        (n : ℝ) ^ (θ₁ + θ₂ + θ₃ - δ_ker))
    (hM2_bd : let p₁_min := ⌊(1 / 2 : ℝ) * (n : ℝ) ^ θ₁⌋₊ + 1
      let p₃_min := ⌊(1 / 2 : ℝ) * (n : ℝ) ^ θ₃⌋₊ + 1
      let H_du := 8 * n ^ 2 * H
      let Q₁ := (4 * (L₂ * L₃)) / V
      let Q₂ := (4 * (L₁ * L₃)) / V
      let Q₃ := (4 * (L₁ * L₂)) / V
      let G_max := (8 * (L₁ * L₂ * L₃) * L₃) / (V * Im)
      let b_ker : ℤ := a₃ * (a₁ / (Int.gcd a₁ a₂ : ℤ))
      M₂.card ≤
        2 * ((4 * (L₁ * L₃)) / (V * p₁_min * p₃_min)) *
            ((4 * (L₂ * L₃)) / (V * p₁_min * p₃_min)) * (P₁.card * D₂ * P₃.card) +
        P₁.card * D₃ * (∑ d ∈ (nonAxisPrimDirs ((4 * (L₁ * L₃)) / (V * p₁_min))
            ((4 * (L₂ * L₃)) / (V * p₁_min))).filter (fun d ↦
            0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H_du),
          (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card) +
        P₃.card * D₁ * (∑ d ∈ (nonAxisPrimDirs ((4 * (L₁ * L₃)) / (V * p₃_min))
            ((4 * (L₂ * L₃)) / (V * p₃_min))).filter (fun d ↦
            0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H_du),
          (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card) +
        (∑ d ∈ (nonAxisPrimDirs Q₂ Q₁).filter (fun d ↦
            0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H_du),
          (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
          (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
          (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card) +
        D₁k * D₂k * D₃k +
        (∑ d ∈ (nonAxisPrimDirs Q₃ G_max).filter (fun d ↦ 0 < (a₁ * d.1 + b_ker * d.2).natAbs),
          (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + b_ker * d.2).card *
          (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + b_ker * d.2).card *
          (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + b_ker * d.2).card)) :
    False := by
  dsimp only at hM2_bd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set H_du := 8 * (n ^ 2) * H
  set Q₁ := (4 * (L₂ * L₃)) / V; set Q₂ := (4 * (L₁ * L₃)) / V
  set D_du := (nonAxisPrimDirs Q₂ Q₁).filter fun d ↦
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H_du
  obtain ⟨hQ2Q1_le, hT1, hT2, hT3⟩ := m2_du_T1_T2_T3_bounds hθ₁_pos hθ₂_pos hθ₃_pos hn hF1 hF_le
    hVF_gt hL₃_le hL123F_le hP₂_sub hP₂_nd1 hP₁_le hP₂_le hP₃_le hD₁_le hD₂_le hD₃_le h16_n
  have hT4 := hdu_n Q₂ Q₁ D₁ D₂ D₃ a₁ a₂ P₁ P₂ P₃ D_du hP₁_sub hP₂_sub hP₃_sub
    hP₁_le hP₂_le hP₃_le hP₁_nd hP₂_nd1 hP₃_nd hD₂_le hl1 hl2 hl3 hQ2Q1_le
    (Finset.filter_subset _ _)
    (fun d hd ↦ by
      have heq : (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) =
          P₁.filter fun p ↦ p ∣ (a₁ * d.1 + a₂ * d.2).natAbs := by
        ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
      rw [heq]
      exact (hcap_du _ (Finset.mem_filter.mp hd).2.1
        ((Nat.cast_le.mpr (Finset.mem_filter.mp hd).2.2).trans hHdu_real)).1)
    (fun d hd ↦ by
      have heq : (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) =
          P₂.filter fun p ↦ p ∣ (a₁ * d.1 + a₂ * d.2).natAbs := by
        ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
      rw [heq]
      exact (hcap_du _ (Finset.mem_filter.mp hd).2.1
        ((Nat.cast_le.mpr (Finset.mem_filter.mp hd).2.2).trans hHdu_real)).2.1)
    (fun d hd ↦ by
      have heq : (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) =
          P₃.filter fun p ↦ p ∣ (a₁ * d.1 + a₂ * d.2).natAbs := by
        ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
      rw [heq]
      exact (hcap_du _ (Finset.mem_filter.mp hd).2.1
        ((Nat.cast_le.mpr (Finset.mem_filter.mp hd).2.2).trans hHdu_real)).2.2)
  have hT5 : ((D₁k * D₂k * D₃k : ℕ) : ℝ) ≤ (5 / θ₁) * (5 / θ₂) * (5 / θ₃) * (n : ℝ) ^ (3 * α) := by
    push_cast
    have hm := mul_le_mul (mul_le_mul hD₁k_le hD₂k_le (by positivity) (by positivity)) hD₃k_le
      (by positivity) (by positivity)
    rwa [show (5 / θ₁) * (n : ℝ) ^ α * ((5 / θ₂) * (n : ℝ) ^ α) * ((5 / θ₃) * (n : ℝ) ^ α) =
      (5 / θ₁) * (5 / θ₂) * (5 / θ₃) * (n : ℝ) ^ (3 * α) by
        rw [show (3 * α : ℝ) = α + α + α by ring, Real.rpow_add hn_pos, Real.rpow_add hn_pos]
        ring] at hm
  have hT6 := m2_ker_sum_lt hα h2β_le2 h2βτ_le3 hn hL₃ hF1 hF_le hVF_gt ha₁_H hH_exp hL₃_le
    hL123F_le hImF_ge hP₁_sub hP₂_sub hP₃_sub hP₁_nd hP₂_nd1 hP₃_nd hP₁_le hP₂_le hP₃_le hcap_ker
    hD₂k_le hl1k hl2k hl3k hHker_vert h384_n hker_n
  have hM2_r : (M₂.card : ℝ) ≤
      32 * (n : ℝ) ^ (X_du - θ₁ - θ₃ + α) * (3 / θ₂) +
      (3 / θ₃) * (2 * (n : ℝ) ^ (θ₁ + θ₂ + α) + 64 * (n : ℝ) ^ (X_du - θ₁ + α)) +
      (3 / θ₁) * (2 * (n : ℝ) ^ (θ₃ + θ₂ + α) + 64 * (n : ℝ) ^ (X_du - θ₃ + α)) +
      (n : ℝ) ^ (θ₁ + θ₂ + θ₃ - δ_du) +
      (5 / θ₁) * (5 / θ₂) * (5 / θ₃) * (n : ℝ) ^ (3 * α) +
      (n : ℝ) ^ (θ₁ + θ₂ + θ₃ - δ_ker) := by
    have hbd_r : (M₂.card : ℝ) ≤ _ := (Nat.cast_le (α := ℝ)).mpr hM2_bd
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add] at hbd_r
    exact hbd_r.trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      hT1 hT2) hT3) hT4.le) hT5) hT6.le)
  have hK4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hl4 (T_max₄ + 1)
  have hP123_ge : ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
      ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)) *
      ((1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ)) ≤
      (P₁.card : ℝ) * (P₂.card : ℝ) * (P₃.card : ℝ) :=
    mul_le_mul (mul_le_mul hP₁_ge hP₂_ge (by positivity) (Nat.cast_nonneg _)) hP₃_ge
      (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hlb_r : (P₁.card : ℝ) * (P₂.card : ℝ) * (P₃.card : ℝ) ≤
      (M₂.card : ℝ) * (16 * ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ^ (T_max₄ + 1)) := by
    have h : (P₁.card : ℝ) * (P₂.card : ℝ) * (P₃.card : ℝ) ≤
        16 * ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ^ (T_max₄ + 1) * (M₂.card : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
        (Nat.cast_le (α := ℝ)).mpr hM_lb
    linarith
  have hprod := mul_le_mul hM2_r (mul_le_mul_of_nonneg_left hK4 (by norm_num : (0 : ℝ) ≤ 16))
    (by positivity) (by positivity)
  linarith

/-! ### 2. Complete Asymptotic Closure of Non-Horizontal Coplanar Triples `M₂` -/

/-- **Complete Asymptotic Closure of Branch `M₂` (Non-Horizontal Coplanar Heavy Triples):**
Closes every dense set `M₂ ⊆ P₁ × (P₂ × P₃)` of non-horizontal coplanar heavy triples with
per-triple offsets `cOf` and outer-fiber multiplicity `1 ≤ F ≤ n ^ τ_rest`, using independent
dual-box exponents `(k₁, k₃)` on both `D_du` and `D_ker`. -/
theorem eventually_close_branch_M2_nonhoriz
    {α β τ₃ τ_rest θ₁ θ₂ θ₃ v₄ η_V C_log : ℝ} {k₁ k₃ T_max₄ : ℕ}
    (hk₁ : 2 ≤ k₁) (hk₃ : 2 ≤ k₃) (hα : 0 < α) (_hτ₃ : 0 ≤ τ₃) (hτr : 0 ≤ τ_rest)
    (_hβ : 0 < β) (hηV : 0 < η_V) (hClog : 0 < C_log)
    (hθ₁ : α < θ₁) (hθ₂ : α < θ₂) (hθ₃ : α < θ₃)
    (hθ₂_le1 : θ₂ ≤ 1) (hv₄_le1 : v₄ ≤ 1)
    (hPar : 2 * β + τ_rest < 1 - α + v₄ - η_V)
    (hQ2 : β + τ₃ + τ_rest < v₄ - η_V + θ₂)
    (hGmax : 2 * β + τ₃ + τ_rest - 1 + α - v₄ + η_V < min θ₁ (min θ₂ θ₃))
    (hDu_1 : 2 * β + τ₃ + τ_rest - 2 * v₄ + 3 * η_V < (k₁ : ℝ) * θ₁)
    (hDu_3 : 2 * β + τ₃ + τ_rest - 2 * v₄ + 3 * η_V < (k₃ : ℝ) * θ₃)
    (hDu_2 : (((k₁ - 1) * (k₃ - 1) - 1 : ℕ) : ℝ) *
        (2 * β + τ₃ + τ_rest - 2 * v₄ + 3 * η_V) + ((k₁ + k₃ : ℕ) : ℝ) * α <
      ((k₁ * k₃ : ℕ) : ℝ) * θ₂)
    (hKer_1 : 4 * β + τ_rest - 1 + α - 2 * v₄ + 3 * η_V < (k₁ : ℝ) * θ₁)
    (hKer_3 : 4 * β + τ_rest - 1 + α - 2 * v₄ + 3 * η_V < (k₃ : ℝ) * θ₃)
    (hKer_2 : (((k₁ - 1) * (k₃ - 1) - 1 : ℕ) : ℝ) *
        (4 * β + τ_rest - 1 + α - 2 * v₄ + 3 * η_V) + ((k₁ + k₃ : ℕ) : ℝ) * α <
      ((k₁ * k₃ : ℕ) : ℝ) * θ₂) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (L₁ L₂ L₃ F H D₁ D₂ D₃ D₁k D₂k D₃k D₄ V : ℕ) (a₁ a₂ a₃ : ℤ)
        (cOf : ℕ × ℕ × ℕ → ℤ) (P₁ P₂ P₃ : Finset ℕ) (M₂ : Finset (ℕ × ℕ × ℕ)),
        1 ≤ L₁ → 1 ≤ L₂ → 1 ≤ L₃ → 1 ≤ V → 1 ≤ F →
        (F : ℝ) ≤ (n : ℝ) ^ τ_rest →
        (n : ℝ) ^ (v₄ - η_V) < (V : ℝ) * (F : ℝ) →
        0 < a₁ → a₁.natAbs ≤ H → a₂ < 0 → a₂.natAbs ≤ H → a₃ ≠ 0 → a₃.natAbs ≤ H →
        (H : ℝ) ≤ Real.exp ((n : ℝ) ^ α) →
        (L₁ : ℝ) ≤ (n : ℝ) ^ β → (L₂ : ℝ) ≤ (n : ℝ) ^ β → (L₃ : ℝ) ≤ (n : ℝ) ^ τ₃ →
        ((L₁ * L₂ * L₃ * F : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β) →
        (1 / 12 : ℝ) * (n : ℝ) ^ (1 - α) ≤
          (((box3 L₁ L₂ L₃).image fun u ↦
            a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)).card : ℝ) * (F : ℝ) →
        P₁ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁) →
        P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂) →
        P₃ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₃) →
        Disjoint P₁ P₃ →
        (∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁) →
        (∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁) → (∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₂) →
        (∀ p ∈ P₃, ¬ (p : ℤ) ∣ a₁) →
        (1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ) ≤ (P₁.card : ℝ) → (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁ →
        (1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ) ≤ (P₂.card : ℝ) → (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂ →
        (1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ) ≤ (P₃.card : ℝ) → (P₃.card : ℝ) ≤ (n : ℝ) ^ θ₃ →
        (∀ m : ℕ, 0 < m → (m : ℝ) ≤ 8 * (n : ℝ) ^ (2 : ℕ) * Real.exp ((n : ℝ) ^ α) →
          (P₁.filter fun p ↦ p ∣ m).card ≤ D₁ ∧ (P₂.filter fun p ↦ p ∣ m).card ≤ D₂ ∧
          (P₃.filter fun p ↦ p ∣ m).card ≤ D₃) →
        (∀ m : ℕ, 0 < m → (m : ℝ) ≤ 16 * (n : ℝ) ^ (3 : ℕ) * Real.exp (2 * (n : ℝ) ^ α) →
          (P₁.filter fun p ↦ p ∣ m).card ≤ D₁k ∧ (P₂.filter fun p ↦ p ∣ m).card ≤ D₂k ∧
          (P₃.filter fun p ↦ p ∣ m).card ≤ D₃k) →
        (D₁ : ℝ) ≤ (3 / θ₁) * (n : ℝ) ^ α → (D₂ : ℝ) ≤ (3 / θ₂) * (n : ℝ) ^ α →
        (D₃ : ℝ) ≤ (3 / θ₃) * (n : ℝ) ^ α →
        (D₁k : ℝ) ≤ (5 / θ₁) * (n : ℝ) ^ α → (D₂k : ℝ) ≤ (5 / θ₂) * (n : ℝ) ^ α →
        (D₃k : ℝ) ≤ (5 / θ₃) * (n : ℝ) ^ α →
        ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
        ((Nat.log 2 D₂ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
        ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
        ((Nat.log 2 D₁k + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
        ((Nat.log 2 D₂k + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
        ((Nat.log 2 D₃k + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
        ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
        M₂ ⊆ P₁ ×ˢ (P₂ ×ˢ P₃) →
        (∀ e ∈ M₂,
          let Se := (box3 L₁ L₂ L₃).filter fun u ↦
            (e.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
            (e.2.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
            (e.2.2 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)
          V ≤ Se.card ∧ IsNonCollinear3 Se ∧
          ∃ (nv : ℤ × ℤ × ℤ) (dv : ℤ), IsPrimVec3 nv ∧ (nv.1 ≠ 0 ∨ nv.2.1 ≠ 0) ∧
            ∀ u ∈ Se, onPlane3 nv dv u) →
        P₁.card * P₂.card * P₃.card ≤ 16 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * M₂.card →
        False := by
  have hθ₁_pos : 0 < θ₁ := by linarith
  have hθ₂_pos : 0 < θ₂ := by linarith
  have hθ₃_pos : 0 < θ₃ := by linarith
  set X_du := 2 * β + τ₃ + τ_rest - 2 * v₄ + 3 * η_V
  set X_ker := 4 * β + τ_rest - 1 + α - 2 * v₄ + 3 * η_V
  obtain ⟨δ_du, hδ_du_pos, hdu_ev⟩ := exists_dual_box_3band_twoK_lt (C_d := 3) (C_log := C_log)
    hk₁ hk₃ hα hθ₁ hθ₃ hθ₂ (by norm_num) hClog hDu_1 hDu_3 hDu_2
  obtain ⟨δ_ker, hδ_ker_pos, hker_ev⟩ := exists_dual_box_3band_twoK_lt (C_d := 5) (C_log := C_log)
    hk₁ hk₃ hα hθ₁ hθ₃ hθ₂ (by norm_num) hClog hKer_1 hKer_3 hKer_2
  have hXdu_lt_sum : X_du < θ₁ + θ₂ + θ₃ := by
    have hk1_pos : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast (by omega : 0 < k₁)
    have hk3_pos : (0 : ℝ) < (k₃ : ℝ) := by exact_mod_cast (by omega : 0 < k₃)
    have hcoeff : (((k₁ - 1) * (k₃ - 1) - 1 : ℕ) : ℝ) + (k₃ : ℝ) + (k₁ : ℝ) =
        ((k₁ * k₃ : ℕ) : ℝ) := by
      have hnat : ((k₁ - 1) * (k₃ - 1) - 1) + k₃ + k₁ = k₁ * k₃ := by
        have h1 : 1 ≤ (k₁ - 1) * (k₃ - 1) := Nat.mul_pos (by omega) (by omega)
        have h2 : (k₁ - 1) * (k₃ - 1) + k₁ + k₃ = k₁ * k₃ + 1 := by
          zify [show 1 ≤ k₁ by omega, show 1 ≤ k₃ by omega]; ring
        omega
      exact_mod_cast hnat
    have h1 := mul_lt_mul_of_pos_left hDu_1 hk3_pos
    have h3 := mul_lt_mul_of_pos_left hDu_3 hk1_pos
    have hprod_pos : (0 : ℝ) < ((k₁ * k₃ : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; exact mul_pos hk1_pos hk3_pos
    have hsum_lt : ((k₁ * k₃ : ℕ) : ℝ) * X_du < ((k₁ * k₃ : ℕ) : ℝ) * (θ₁ + θ₂ + θ₃) := by
      have hα_pos : (0 : ℝ) < ((k₁ + k₃ : ℕ) : ℝ) * α := by
        rw [Nat.cast_add]; positivity
      have hmul_cast : ((k₁ * k₃ : ℕ) : ℝ) = (k₁ : ℝ) * (k₃ : ℝ) := Nat.cast_mul _ _
      have h1' : (k₃ : ℝ) * X_du < ((k₁ * k₃ : ℕ) : ℝ) * θ₁ := by
        rw [hmul_cast]; linarith only [h1]
      have h3' : (k₁ : ℝ) * X_du < ((k₁ * k₃ : ℕ) : ℝ) * θ₃ := by
        rw [hmul_cast]; linarith only [h3]
      have hlin : ((k₁ * k₃ : ℕ) : ℝ) * X_du =
          (((k₁ - 1) * (k₃ - 1) - 1 : ℕ) : ℝ) * X_du + (k₃ : ℝ) * X_du + (k₁ : ℝ) * X_du := by
        rw [← hcoeff]; ring
      linarith only [h1', h3', hDu_2, hlin, hα_pos]
    exact lt_of_mul_lt_mul_left hsum_lt hprod_pos.le
  have hPar_ev := eventually_rpow_lt_const_mul_rpow (γ₁ := 2 * β + τ_rest)
    (γ₂ := 1 - α + v₄ - η_V) (c := 1 / 156) (by norm_num) hPar
  have hQ2_ev := eventually_rpow_lt_const_mul_rpow (γ₁ := β + τ₃ + τ_rest)
    (γ₂ := v₄ - η_V + θ₂) (c := 1 / 8) (by norm_num) hQ2
  have hGmax_ev := eventually_rpow_lt_const_mul_rpow (γ₁ := 2 * β + τ₃ + τ_rest - 1 + α - v₄ + η_V)
    (γ₂ := min θ₁ (min θ₂ θ₃)) (c := 1 / 192) (by norm_num) hGmax
  have h16_abs := eventually_rpow_lt_const_mul_rpow (γ₁ := 2 * β + τ₃ + τ_rest - 2 * v₄ + 2 * η_V)
    (γ₂ := X_du) (c := 1 / 16) (by norm_num) (by dsimp only [X_du]; linarith)
  have h384_abs := eventually_rpow_lt_const_mul_rpow
    (γ₁ := 4 * β + τ_rest - 1 + α - 2 * v₄ + 2 * η_V)
    (γ₂ := X_ker) (c := 1 / 384) (by norm_num) (by dsimp only [X_ker]; linarith)
  have h2β_le2 : 2 * β ≤ 2 := by linarith
  have hβτ_le2 : β + τ₃ ≤ 2 := by linarith
  have h2βτ_le3 : 2 * β + τ₃ ≤ 3 := by linarith
  have hSum_ev := eventually_M2_sum_lt (T_max₄ := T_max₄) hα hClog hδ_du_pos hδ_ker_pos
    hθ₁_pos hθ₂_pos hθ₃_pos hθ₁ hθ₃ hθ₂ hXdu_lt_sum
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hPar_ev, hQ2_ev, hGmax_ev, h16_abs,
    h384_abs, hSum_ev, hdu_ev, hker_ev]
    with n hn hPar_n hQ2_n hGmax_n h16_n h384_n hSum_n hdu_n hker_n
    L₁ L₂ L₃ F H D₁ D₂ D₃ D₁k D₂k D₃k D₄ V a₁ a₂ a₃ cOf P₁ P₂ P₃ M₂
    hL₁ hL₂ hL₃ hV1 hF1 hF_le hVF_gt ha₁_pos ha₁_H ha₂_neg ha₂_H ha₃_ne ha₃_H hH_exp
    hL₁_le hL₂_le hL₃_le hL123F_le hImF_ge
    hP₁_sub hP₂_sub hP₃_sub hdisj13 hP₁_nd hP₂_nd1 hP₂_nd2 hP₃_nd
    hP₁_ge hP₁_le hP₂_ge hP₂_le hP₃_ge hP₃_le
    hcap_du hcap_ker hD₁_le hD₂_le hD₃_le hD₁k_le hD₂k_le hD₃k_le
    hl1 hl2 hl3 hl1k hl2k hl3k hl4 hM_sub hM_spec hM_lb
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hF_pos : (0 : ℝ) < (F : ℝ) := by exact_mod_cast (by omega : 0 < F)
  set Im := ((box3 L₁ L₂ L₃).image fun u ↦
    a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)).card
  set p₁_min := ⌊(1 / 2 : ℝ) * (n : ℝ) ^ θ₁⌋₊ + 1
  set p₂_min := ⌊(1 / 2 : ℝ) * (n : ℝ) ^ θ₂⌋₊ + 1
  set p₃_min := ⌊(1 / 2 : ℝ) * (n : ℝ) ^ θ₃⌋₊ + 1
  have hp₁_gt : (1 / 2 : ℝ) * (n : ℝ) ^ θ₁ < (p₁_min : ℝ) := by
    dsimp only [p₁_min]; push_cast; exact Nat.lt_floor_add_one _
  have hp₂_gt : (1 / 2 : ℝ) * (n : ℝ) ^ θ₂ < (p₂_min : ℝ) := by
    dsimp only [p₂_min]; push_cast; exact Nat.lt_floor_add_one _
  have hp₃_gt : (1 / 2 : ℝ) * (n : ℝ) ^ θ₃ < (p₃_min : ℝ) := by
    dsimp only [p₃_min]; push_cast; exact Nat.lt_floor_add_one _
  have hP₁_pr : ∀ p ∈ P₁, Nat.Prime p := fun p hp ↦ mem_scaledPrimeBand_prime (hP₁_sub hp)
  have hP₂_pr : ∀ p ∈ P₂, Nat.Prime p := fun p hp ↦ mem_scaledPrimeBand_prime (hP₂_sub hp)
  have hP₃_pr : ∀ p ∈ P₃, Nat.Prime p := fun p hp ↦ mem_scaledPrimeBand_prime (hP₃_sub hp)
  have hP₁_min : ∀ p ∈ P₁, p₁_min ≤ p := fun p hp ↦
    Nat.succ_le_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hP₁_sub hp)).1).1
  have hP₂_min : ∀ p ∈ P₂, p₂_min ≤ p := fun p hp ↦
    Nat.succ_le_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hP₂_sub hp)).1).1
  have hP₃_min : ∀ p ∈ P₃, p₃_min ≤ p := fun p hp ↦
    Nat.succ_le_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hP₃_sub hp)).1).1
  have hVImF2_gt : (1 / 12 : ℝ) * (n : ℝ) ^ (1 - α + v₄ - η_V) <
      ((V : ℝ) * (F : ℝ)) * ((Im : ℝ) * (F : ℝ)) := by
    have hm := mul_lt_mul_of_pos_right hVF_gt (show (0 : ℝ) < (1 / 12 : ℝ) * (n : ℝ) ^ (1 - α) by
      positivity)
    have hm2 := lt_of_lt_of_le hm (mul_le_mul_of_nonneg_left hImF_ge (by positivity))
    rwa [show (n : ℝ) ^ (v₄ - η_V) * ((1 / 12 : ℝ) * (n : ℝ) ^ (1 - α)) =
      (1 / 12 : ℝ) * ((n : ℝ) ^ (1 - α) * (n : ℝ) ^ (v₄ - η_V)) by ring,
      ← Real.rpow_add hn_pos,
      show (1 - α) + (v₄ - η_V) = 1 - α + v₄ - η_V by ring] at hm2
  have hno_par : 13 * (L₁ * L₂ * L₃) < V * Im := by
    have hlt := mul_lt_mul_of_pos_left hPar_n (by norm_num : (0 : ℝ) < 13)
    rw [show 13 * (1 / 156 * (n : ℝ) ^ (1 - α + v₄ - η_V)) =
      (1 / 12) * (n : ℝ) ^ (1 - α + v₄ - η_V) by ring] at hlt
    have hLHS : 13 * (((L₁ * L₂ * L₃ : ℕ) : ℝ) * (F : ℝ) ^ 2) ≤
        13 * (n : ℝ) ^ (2 * β + τ_rest) := by
      have hm := mul_le_mul hL123F_le hF_le (Nat.cast_nonneg _) (by positivity)
      rw [← Real.rpow_add hn_pos] at hm
      have hrew : ((L₁ * L₂ * L₃ : ℕ) : ℝ) * (F : ℝ) ^ 2 =
          ((L₁ * L₂ * L₃ * F : ℕ) : ℝ) * (F : ℝ) := by push_cast; ring
      rw [hrew]; linarith
    have hF2_lt : ((13 * (L₁ * L₂ * L₃) : ℕ) : ℝ) * (F : ℝ) ^ 2 <
        ((V * Im : ℕ) : ℝ) * (F : ℝ) ^ 2 := by
      have hR : ((V * Im : ℕ) : ℝ) * (F : ℝ) ^ 2 =
          ((V : ℝ) * (F : ℝ)) * ((Im : ℝ) * (F : ℝ)) := by push_cast; ring
      rw [hR, Nat.cast_mul (m := 13), Nat.cast_ofNat, mul_assoc]
      exact (hLHS.trans_lt hlt).trans hVImF2_gt
    have hr := lt_of_mul_lt_mul_right hF2_lt (by positivity : (0 : ℝ) ≤ (F : ℝ) ^ 2)
    exact_mod_cast hr
  have hVFp2_gt : (1 / 2 : ℝ) * (n : ℝ) ^ (v₄ - η_V + θ₂) < ((V : ℝ) * (F : ℝ)) * (p₂_min : ℝ) := by
    have hm := mul_lt_mul'' hVF_gt hp₂_gt (by positivity) (by positivity)
    rwa [show (n : ℝ) ^ (v₄ - η_V) * ((1 / 2 : ℝ) * (n : ℝ) ^ θ₂) =
      (1 / 2 : ℝ) * ((n : ℝ) ^ (v₄ - η_V) * (n : ℝ) ^ θ₂) by ring,
      ← Real.rpow_add hn_pos] at hm
  have hQ2_lt : 4 * (L₁ * L₃) < V * p₂_min := by
    have h1 : ((4 * (L₁ * L₃) : ℕ) : ℝ) * (F : ℝ) ≤ 4 * (n : ℝ) ^ (β + τ₃ + τ_rest) := by
      push_cast
      have hm1 := mul_le_mul hL₁_le hL₃_le (by positivity) (by positivity)
      have hm2 := mul_le_mul hm1 hF_le (by positivity) (by positivity)
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos] at hm2; linarith
    have hlt := mul_lt_mul_of_pos_left hQ2_n (by norm_num : (0 : ℝ) < 4)
    rw [show 4 * (1 / 8 * (n : ℝ) ^ (v₄ - η_V + θ₂)) =
      (1 / 2) * (n : ℝ) ^ (v₄ - η_V + θ₂) by ring] at hlt
    have hF_lt : ((4 * (L₁ * L₃) : ℕ) : ℝ) * (F : ℝ) < ((V * p₂_min : ℕ) : ℝ) * (F : ℝ) := by
      have hR : ((V * p₂_min : ℕ) : ℝ) * (F : ℝ) = ((V : ℝ) * (F : ℝ)) * (p₂_min : ℝ) := by
        push_cast; ring
      rw [hR]; exact (h1.trans_lt hlt).trans hVFp2_gt
    exact_mod_cast lt_of_mul_lt_mul_right hF_lt hF_pos.le
  have hQ1_lt : 4 * (L₂ * L₃) < V * p₂_min := by
    have h1 : ((4 * (L₂ * L₃) : ℕ) : ℝ) * (F : ℝ) ≤ 4 * (n : ℝ) ^ (β + τ₃ + τ_rest) := by
      push_cast
      have hm1 := mul_le_mul hL₂_le hL₃_le (by positivity) (by positivity)
      have hm2 := mul_le_mul hm1 hF_le (by positivity) (by positivity)
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos] at hm2; linarith
    have hlt := mul_lt_mul_of_pos_left hQ2_n (by norm_num : (0 : ℝ) < 4)
    rw [show 4 * (1 / 8 * (n : ℝ) ^ (v₄ - η_V + θ₂)) =
      (1 / 2) * (n : ℝ) ^ (v₄ - η_V + θ₂) by ring] at hlt
    have hF_lt : ((4 * (L₂ * L₃) : ℕ) : ℝ) * (F : ℝ) < ((V * p₂_min : ℕ) : ℝ) * (F : ℝ) := by
      have hR : ((V * p₂_min : ℕ) : ℝ) * (F : ℝ) = ((V : ℝ) * (F : ℝ)) * (p₂_min : ℝ) := by
        push_cast; ring
      rw [hR]; exact (h1.trans_lt hlt).trans hVFp2_gt
    exact_mod_cast lt_of_mul_lt_mul_right hF_lt hF_pos.le
  have hGmax_lt : (8 * (L₁ * L₂ * L₃) * L₃) / (V * Im) < min p₁_min (min p₂_min p₃_min) := by
    have hnum : ((8 * (L₁ * L₂ * L₃ * F) * L₃ * F : ℕ) : ℝ) ≤
        8 * (n : ℝ) ^ (2 * β + τ₃ + τ_rest) := by
      have hm1 := mul_le_mul hL123F_le hL₃_le (by positivity) (by positivity)
      have hm2 := mul_le_mul hm1 hF_le (by positivity) (by positivity)
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos] at hm2
      have hrew : ((8 * (L₁ * L₂ * L₃ * F) * L₃ * F : ℕ) : ℝ) =
          8 * (((L₁ * L₂ * L₃ * F : ℕ) : ℝ) * (L₃ : ℝ) * (F : ℝ)) := by push_cast; ring
      rw [hrew]; linarith
    have hdiv : (((8 * (L₁ * L₂ * L₃) * L₃) / (V * Im) : ℕ) : ℝ) ≤
        96 * (n : ℝ) ^ (2 * β + τ₃ + τ_rest - 1 + α - v₄ + η_V) := by
      have h1 : (((8 * (L₁ * L₂ * L₃) * L₃) / (V * Im) : ℕ) : ℝ) ≤
          ((8 * (L₁ * L₂ * L₃ * F) * L₃ * F : ℕ) : ℝ) /
            (((V : ℝ) * (F : ℝ)) * ((Im : ℝ) * (F : ℝ))) := by
        have h0 := (Nat.cast_div_le : (((8 * (L₁ * L₂ * L₃) * L₃) / (V * Im) : ℕ) : ℝ) ≤
          ((8 * (L₁ * L₂ * L₃) * L₃ : ℕ) : ℝ) / ((V * Im : ℕ) : ℝ))
        refine h0.trans_eq ?_
        push_cast; field_simp [hF_pos.ne']
      refine h1.trans ((div_le_div₀ (by positivity) hnum (by positivity) hVImF2_gt.le).trans_eq ?_)
      rw [show 8 * (n : ℝ) ^ (2 * β + τ₃ + τ_rest) /
          ((1 / 12 : ℝ) * (n : ℝ) ^ (1 - α + v₄ - η_V)) =
        96 * ((n : ℝ) ^ (2 * β + τ₃ + τ_rest) / (n : ℝ) ^ (1 - α + v₄ - η_V)) by ring,
        ← Real.rpow_sub hn_pos]
      congr 2; ring
    have hlt := mul_lt_mul_of_pos_left hGmax_n (by norm_num : (0 : ℝ) < 96)
    rw [show 96 * (1 / 192 * (n : ℝ) ^ (min θ₁ (min θ₂ θ₃))) =
      (1 / 2) * (n : ℝ) ^ (min θ₁ (min θ₂ θ₃)) by ring] at hlt
    have hlt_min : (((8 * (L₁ * L₂ * L₃) * L₃) / (V * Im) : ℕ) : ℝ) <
        (1 / 2 : ℝ) * (n : ℝ) ^ (min θ₁ (min θ₂ θ₃)) := hdiv.trans_lt hlt
    have hg1 : (8 * (L₁ * L₂ * L₃) * L₃) / (V * Im) < p₁_min := by
      have hm := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le h1n (min_le_left θ₁ (min θ₂ θ₃)))
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      exact_mod_cast (hlt_min.trans_le hm).trans hp₁_gt
    have hg2 : (8 * (L₁ * L₂ * L₃) * L₃) / (V * Im) < p₂_min := by
      have hm := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le h1n
          (le_trans (min_le_right θ₁ _) (min_le_left θ₂ θ₃)))
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      exact_mod_cast (hlt_min.trans_le hm).trans hp₂_gt
    have hg3 : (8 * (L₁ * L₂ * L₃) * L₃) / (V * Im) < p₃_min := by
      have hm := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le h1n
          (le_trans (min_le_right θ₁ _) (min_le_right θ₂ θ₃)))
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      exact_mod_cast (hlt_min.trans_le hm).trans hp₃_gt
    exact lt_min hg1 (lt_min hg2 hg3)
  set H_du := 8 * (n ^ 2) * H
  set H_ker := H * H
  have hHdu_real : (H_du : ℝ) ≤ 8 * (n : ℝ) ^ (2 : ℕ) * Real.exp ((n : ℝ) ^ α) := by
    dsimp only [H_du]; push_cast
    exact mul_le_mul_of_nonneg_left hH_exp (by positivity)
  have hHker_real : (H_ker : ℝ) ≤ 16 * (n : ℝ) ^ (3 : ℕ) * Real.exp (2 * (n : ℝ) ^ α) := by
    dsimp only [H_ker]; push_cast
    have h1 : (H : ℝ) * (H : ℝ) ≤ Real.exp (2 * (n : ℝ) ^ α) := by
      have hm := mul_le_mul hH_exp hH_exp (Nat.cast_nonneg _) (Real.exp_nonneg _)
      rwa [← Real.exp_add, ← two_mul] at hm
    have h16 : (1 : ℝ) ≤ 16 * (n : ℝ) ^ (3 : ℕ) := by
      have : (1 : ℝ) ≤ (n : ℝ) ^ (3 : ℕ) := one_le_pow₀ h1n; linarith
    exact h1.trans (le_mul_of_one_le_left (Real.exp_nonneg _) h16)
  have hHdu_bd : ∀ d : ℤ × ℤ, d.1.natAbs ≤ (4 * (L₁ * L₃)) / V →
      d.2.natAbs ≤ (4 * (L₂ * L₃)) / V → (a₁ * d.1 + a₂ * d.2).natAbs ≤ H_du := by
    intro d hd1 hd2
    have h1 : (L₁ * L₃ : ℕ) ≤ n ^ 2 := by
      have h1r : ((L₁ * L₃ : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
        rw [Nat.cast_mul, ← Real.rpow_natCast]
        have hm := mul_le_mul hL₁_le hL₃_le (by positivity) (by positivity)
        rw [← Real.rpow_add hn_pos] at hm
        exact hm.trans (Real.rpow_le_rpow_of_exponent_le h1n (by push_cast; linarith))
      exact_mod_cast h1r
    have h2 : (L₂ * L₃ : ℕ) ≤ n ^ 2 := by
      have h2r : ((L₂ * L₃ : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
        rw [Nat.cast_mul, ← Real.rpow_natCast]
        have hm := mul_le_mul hL₂_le hL₃_le (by positivity) (by positivity)
        rw [← Real.rpow_add hn_pos] at hm
        exact hm.trans (Real.rpow_le_rpow_of_exponent_le h1n (by push_cast; linarith))
      exact_mod_cast h2r
    have hd1' : d.1.natAbs ≤ 4 * n ^ 2 :=
      hd1.trans ((Nat.div_le_self _ _).trans (Nat.mul_le_mul_left 4 h1))
    have hd2' : d.2.natAbs ≤ 4 * n ^ 2 :=
      hd2.trans ((Nat.div_le_self _ _).trans (Nat.mul_le_mul_left 4 h2))
    have htri := Int.natAbs_add_le (a₁ * d.1) (a₂ * d.2)
    rw [Int.natAbs_mul, Int.natAbs_mul] at htri
    have p1 := Nat.mul_le_mul ha₁_H hd1'
    have p2 := Nat.mul_le_mul ha₂_H hd2'
    dsimp only [H_du]
    calc (a₁ * d.1 + a₂ * d.2).natAbs ≤ H * (4 * n ^ 2) + H * (4 * n ^ 2) :=
          htri.trans (Nat.add_le_add p1 p2)
      _ = 8 * n ^ 2 * H := by ring
  have hHker_vert : (a₃ * (a₁ / (Int.gcd a₁ a₂ : ℤ))).natAbs ≤ H_ker := by
    rw [Int.natAbs_mul]
    have hdiv : (a₁ / (Int.gcd a₁ a₂ : ℤ)).natAbs ≤ a₁.natAbs := by
      have hg : 1 ≤ Int.gcd a₁ a₂ := Int.gcd_pos_of_ne_zero_left a₂ (by omega)
      have hmul : (Int.gcd a₁ a₂) * (a₁ / (Int.gcd a₁ a₂ : ℤ)).natAbs = a₁.natAbs := by
        have h := Int.mul_ediv_cancel' (Int.gcd_dvd_left a₁ a₂)
        have h' := congrArg Int.natAbs h
        simpa [Int.natAbs_mul] using h'
      have hle : (a₁ / (Int.gcd a₁ a₂ : ℤ)).natAbs ≤
          (Int.gcd a₁ a₂) * (a₁ / (Int.gcd a₁ a₂ : ℤ)).natAbs := Nat.le_mul_of_pos_left _ hg
      omega
    exact Nat.mul_le_mul ha₃_H (hdiv.trans ha₁_H)
  have hM2_bd := branch_M2_nonhoriz_classification (H_du := H_du) (H_ker := H_ker)
    (D₁ := D₁) (D₂ := D₂) (D₃ := D₃) (D₁k := D₁k) (D₂k := D₂k) (D₃k := D₃k)
    (p₁_min := p₁_min) (p₂_min := p₂_min) (p₃_min := p₃_min) (cOf := cOf)
    hV1 (Nat.succ_pos _) (Nat.succ_pos _) ha₁_pos ha₂_neg ha₃_ne hP₁_pr hP₂_pr hP₃_pr
    hP₁_min hP₂_min hP₃_min hP₂_nd1 hP₂_nd2 hdisj13 hno_par hQ2_lt hQ1_lt hGmax_lt hHdu_bd
    hHker_vert
    (fun m hm0 hmle ↦ (hcap_du m hm0 ((Nat.cast_le.mpr hmle).trans hHdu_real)).1)
    (fun m hm0 hmle ↦ (hcap_du m hm0 ((Nat.cast_le.mpr hmle).trans hHdu_real)).2.1)
    (fun m hm0 hmle ↦ (hcap_du m hm0 ((Nat.cast_le.mpr hmle).trans hHdu_real)).2.2)
    (fun m hm0 hmle ↦ (hcap_ker m hm0 ((Nat.cast_le.mpr hmle).trans hHker_real)).1)
    (fun m hm0 hmle ↦ (hcap_ker m hm0 ((Nat.cast_le.mpr hmle).trans hHker_real)).2.1)
    (fun m hm0 hmle ↦ (hcap_ker m hm0 ((Nat.cast_le.mpr hmle).trans hHker_real)).2.2)
    hM_sub hM_spec
  dsimp only at hM2_bd
  exact close_M2_nonhoriz_six_terms (T_max₄ := T_max₄) hα hθ₁_pos hθ₂_pos hθ₃_pos
    h2β_le2 h2βτ_le3 hn hL₃ hF1 hF_le hVF_gt ha₁_H hH_exp hL₃_le hL123F_le hImF_ge
    hP₁_sub hP₂_sub hP₃_sub hP₁_nd hP₂_nd1 hP₃_nd hP₁_ge hP₁_le hP₂_ge hP₂_le hP₃_ge hP₃_le
    hcap_du hcap_ker hD₁_le hD₂_le hD₃_le hD₁k_le hD₂k_le hD₃k_le
    hl1 hl2 hl3 hl1k hl2k hl3k hl4 hM_lb hHdu_real hHker_vert h16_n h384_n hSum_n
    hdu_n hker_n hM2_bd

end Papers.rank2_umans_wang_refutation

end
