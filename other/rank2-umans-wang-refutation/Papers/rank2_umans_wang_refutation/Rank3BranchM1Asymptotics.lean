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
import Papers.rank2_umans_wang_refutation.Rank3BranchM13DAsymptotics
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
# Parameterized Asymptotic Closure of Branch `M₁` (Collinear Heavy Triples)

This internal helper module provides `eventually_close_branch_M1`, closing collinear heavy triples
`M₁ ⊆ P₁ × (P₂ × P₃)` for general multiplicity exponent `v₄` (`θ₄ / 3`), independent two-`k`
reverse-KST parameters `(k₁, k₃, k_sh)`, arbitrary ordering of `θ₁, θ₃`, per-triple offsets `cOf`,
and arbitrary outer-fiber multiplicity `1 ≤ F ≤ n ^ τ_rest`.
-/

public section

namespace Papers.rank2_umans_wang_refutation

open scoped BigOperators

private theorem m1_T1_T2_T3_AB_bounds
    {α β τ_rest θ₁ θ₂ θ₃ v₄ η_V : ℝ}
    {n L₁ L₂ F H D₁ D₂ D₃ V₁ : ℕ} {a₁ a₂ : ℤ} {P₁ P₂ P₃ : Finset ℕ}
    (hθ₁_pos : 0 < θ₁) (hθ₂_pos : 0 < θ₂) (hθ₃_pos : 0 < θ₃)
    (hn : 4 ≤ n) (hF1 : 1 ≤ F) (hF_le : (F : ℝ) ≤ (n : ℝ) ^ τ_rest)
    (hV1_gt : (n : ℝ) ^ (v₄ - η_V) < (V₁ : ℝ) * (F : ℝ))
    (hL12F_le : ((L₁ * L₂ * F : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β))
    (hP₂_sub : P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂))
    (hP₂_nd1 : ∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁)
    (hP₁_le : (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁)
    (hP₂_le : (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂)
    (hP₃_le : (P₃.card : ℝ) ≤ (n : ℝ) ^ θ₃)
    (hD₁_le : (D₁ : ℝ) ≤ (3 / θ₁) * (n : ℝ) ^ α)
    (hD₂_le : (D₂ : ℝ) ≤ (3 / θ₂) * (n : ℝ) ^ α)
    (hD₃_le : (D₃ : ℝ) ≤ (3 / θ₃) * (n : ℝ) ^ α) :
    let X_fl := 2 * β + τ_rest - 2 * v₄ + 2 * η_V
    let p₁_min := ⌊(1 / 2 : ℝ) * (n : ℝ) ^ θ₁⌋₊ + 1
    let p₃_min := ⌊(1 / 2 : ℝ) * (n : ℝ) ^ θ₃⌋₊ + 1
    let Q₁₃ := V₁ * p₁_min * p₃_min
    let Q₁ := V₁ * p₁_min
    let Q₃ := V₁ * p₃_min
    let D_1 := (nonAxisPrimDirs (L₁ / Q₁) (L₂ / Q₁)).filter fun d ↦
      0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H
    let D_3 := (nonAxisPrimDirs (L₁ / Q₃) (L₂ / Q₃)).filter fun d ↦
      0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H
    ((((L₁ - 1) / V₁) * ((L₂ - 1) / V₁) : ℕ) : ℝ) ≤ (n : ℝ) ^ X_fl ∧
    ((2 * (L₁ / Q₁₃) * (L₂ / Q₁₃) * (P₁.card * D₂ * P₃.card) : ℕ) : ℝ) ≤
      32 * (n : ℝ) ^ (X_fl - θ₁ - θ₃ + α) * (3 / θ₂) ∧
    ((P₁.card * D₃ *
        ∑ d ∈ D_1, (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) ≤
      (3 / θ₃) * (2 * (n : ℝ) ^ (θ₁ + θ₂ + α) + 64 * (n : ℝ) ^ (X_fl - θ₁ + α)) ∧
    ((P₃.card * D₁ *
        ∑ d ∈ D_3, (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) ≤
      (3 / θ₁) * (2 * (n : ℝ) ^ (θ₃ + θ₂ + α) + 64 * (n : ℝ) ^ (X_fl - θ₃ + α)) := by
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hF_pos : (0 : ℝ) < (F : ℝ) := by exact_mod_cast (by omega : 0 < F)
  set X_fl := 2 * β + τ_rest - 2 * v₄ + 2 * η_V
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
  set Q₁₃ := V₁ * p₁_min * p₃_min; set Q₁ := V₁ * p₁_min; set Q₃ := V₁ * p₃_min
  set D_1 := (nonAxisPrimDirs (L₁ / Q₁) (L₂ / Q₁)).filter fun d ↦
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H
  set D_3 := (nonAxisPrimDirs (L₁ / Q₃) (L₂ / Q₃)).filter fun d ↦
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H
  have hq_bd : ∀ q : ℕ, ∀ c_q γ_q : ℝ, 0 < c_q → c_q * (n : ℝ) ^ γ_q < (q : ℝ) * (F : ℝ) →
      (((L₁ / q) * (L₂ / q) : ℕ) : ℝ) ≤ (1 / c_q ^ 2) * (n : ℝ) ^ (2 * β + τ_rest - 2 * γ_q) := by
    intro q c_q γ_q hcq hq_gt
    have h1 : (((L₁ / q) * (L₂ / q) : ℕ) : ℝ) ≤
        (((L₁ * L₂ * F : ℕ) : ℝ) * (F : ℝ)) / ((q : ℝ) * (F : ℝ)) ^ 2 := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
      have hdiv := mul_le_mul (Nat.cast_div_le : ((L₁ / q : ℕ) : ℝ) ≤ (L₁ : ℝ) / (q : ℝ))
        (Nat.cast_div_le : ((L₂ / q : ℕ) : ℝ) ≤ (L₂ : ℝ) / (q : ℝ))
        (by positivity) (by positivity)
      refine hdiv.trans_eq ?_
      field_simp [hF_pos.ne']
    have hnum : ((L₁ * L₂ * F : ℕ) : ℝ) * (F : ℝ) ≤ (n : ℝ) ^ (2 * β + τ_rest) := by
      have hm := mul_le_mul hL12F_le hF_le (by positivity) (by positivity)
      rwa [← Real.rpow_add hn_pos] at hm
    have hq2 : c_q ^ 2 * (n : ℝ) ^ (2 * γ_q) ≤ ((q : ℝ) * (F : ℝ)) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hq_gt.le 2
      rwa [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ γ_q), ← Real.rpow_mul hn_pos.le,
        show γ_q * ((2 : ℕ) : ℝ) = 2 * γ_q by ring] at h
    refine h1.trans ((div_le_div₀ (by positivity) hnum (by positivity) hq2).trans_eq ?_)
    rw [show (n : ℝ) ^ (2 * β + τ_rest) / (c_q ^ 2 * (n : ℝ) ^ (2 * γ_q)) =
      (1 / c_q ^ 2) * ((n : ℝ) ^ (2 * β + τ_rest) / (n : ℝ) ^ (2 * γ_q)) by ring,
      ← Real.rpow_sub hn_pos]
  have hAB_fl : ((((L₁ - 1) / V₁) * ((L₂ - 1) / V₁) : ℕ) : ℝ) ≤ (n : ℝ) ^ X_fl := by
    have hle : ((L₁ - 1) / V₁) * ((L₂ - 1) / V₁) ≤ (L₁ / V₁) * (L₂ / V₁) :=
      Nat.mul_le_mul (Nat.div_le_div_right (Nat.sub_le _ _))
        (Nat.div_le_div_right (Nat.sub_le _ _))
    have hq : (((L₁ / V₁) * (L₂ / V₁) : ℕ) : ℝ) ≤ (n : ℝ) ^ X_fl :=
      (hq_bd V₁ 1 (v₄ - η_V) one_pos (by simpa using hV1_gt)).trans_eq (by
        rw [one_pow, div_one, one_mul]; congr 1; dsimp only [X_fl]; ring)
    exact (Nat.cast_le.mpr hle).trans hq
  have hT1 : ((2 * (L₁ / Q₁₃) * (L₂ / Q₁₃) * (P₁.card * D₂ * P₃.card) : ℕ) : ℝ) ≤
      32 * (n : ℝ) ^ (X_fl - θ₁ - θ₃ + α) * (3 / θ₂) := by
    have hgt : (1 / 4 : ℝ) * (n : ℝ) ^ (v₄ - η_V + θ₁ + θ₃) < (Q₁₃ : ℝ) * (F : ℝ) := by
      have hrew : (Q₁₃ : ℝ) * (F : ℝ) = ((V₁ : ℝ) * (F : ℝ)) * (p₁_min : ℝ) * (p₃_min : ℝ) := by
        dsimp only [Q₁₃]; push_cast; ring
      rw [hrew]
      have hm := mul_lt_mul'' (mul_lt_mul'' hV1_gt hp₁_gt (by positivity) (by positivity))
        hp₃_gt (by positivity) (by positivity)
      rwa [show (n : ℝ) ^ (v₄ - η_V) * ((1 / 2 : ℝ) * (n : ℝ) ^ θ₁) *
          ((1 / 2 : ℝ) * (n : ℝ) ^ θ₃) =
          (1 / 4 : ℝ) * ((n : ℝ) ^ (v₄ - η_V) * (n : ℝ) ^ θ₁ * (n : ℝ) ^ θ₃) by ring,
        ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos] at hm
    have hq : (((L₁ / Q₁₃) * (L₂ / Q₁₃) : ℕ) : ℝ) ≤ 16 * (n : ℝ) ^ (X_fl - 2 * θ₁ - 2 * θ₃) :=
      (hq_bd Q₁₃ (1 / 4) _ (by norm_num) hgt).trans_eq (by
        rw [show (1 : ℝ) / (1 / 4 : ℝ) ^ 2 = 16 by norm_num]
        congr 2; dsimp only [X_fl]; ring)
    have hP13 : (P₁.card : ℝ) * (D₂ : ℝ) * (P₃.card : ℝ) ≤
        (3 / θ₂) * (n : ℝ) ^ (θ₁ + θ₃ + α) := by
      have hm := mul_le_mul (mul_le_mul hP₁_le hD₂_le (by positivity) (by positivity)) hP₃_le
        (by positivity) (by positivity)
      refine hm.trans_eq ?_
      rw [show (n : ℝ) ^ θ₁ * ((3 / θ₂) * (n : ℝ) ^ α) * (n : ℝ) ^ θ₃ =
        (3 / θ₂) * ((n : ℝ) ^ θ₁ * (n : ℝ) ^ θ₃ * (n : ℝ) ^ α) by ring,
        ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 2)) hP13
      (by positivity) (by positivity)
    have hL : ((2 * (L₁ / Q₁₃) * (L₂ / Q₁₃) * (P₁.card * D₂ * P₃.card) : ℕ) : ℝ) =
        2 * (((L₁ / Q₁₃) * (L₂ / Q₁₃) : ℕ) : ℝ) * ((P₁.card : ℝ) * (D₂ : ℝ) * (P₃.card : ℝ)) := by
      push_cast; ring
    rw [hL]
    refine hmul.trans_eq ?_
    rw [show 2 * (16 * (n : ℝ) ^ (X_fl - 2 * θ₁ - 2 * θ₃)) *
        ((3 / θ₂) * (n : ℝ) ^ (θ₁ + θ₃ + α)) =
        32 * ((n : ℝ) ^ (X_fl - 2 * θ₁ - 2 * θ₃) * (n : ℝ) ^ (θ₁ + θ₃ + α)) * (3 / θ₂) by ring,
      ← Real.rpow_add hn_pos]
    congr 3; ring
  have hP₂_q : (P₂.card : ℝ) / (p₂_min : ℝ) ≤ 2 :=
    (div_le_iff₀ (lt_trans (by positivity) hp₂_gt)).mpr (by linarith)
  have hT2 : ((P₁.card * D₃ *
      ∑ d ∈ D_1, (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) ≤
      (3 / θ₃) * (2 * (n : ℝ) ^ (θ₁ + θ₂ + α) + 64 * (n : ℝ) ^ (X_fl - θ₁ + α)) := by
    have hs := primDir_sum_deg_le_nat (a₂ := a₂) (Nat.succ_pos _) hP₂_pr hP₂_min hP₂_nd1
      (show D_1 ⊆ nonAxisPrimDirs (L₁ / Q₁) (L₂ / Q₁) from Finset.filter_subset _ _)
    have hgt : (1 / 2 : ℝ) * (n : ℝ) ^ (v₄ - η_V + θ₁) < (Q₁ : ℝ) * (F : ℝ) := by
      have hrew : (Q₁ : ℝ) * (F : ℝ) = ((V₁ : ℝ) * (F : ℝ)) * (p₁_min : ℝ) := by
        dsimp only [Q₁]; push_cast; ring
      rw [hrew]
      have hm := mul_lt_mul'' hV1_gt hp₁_gt (by positivity) (by positivity)
      rwa [show (n : ℝ) ^ (v₄ - η_V) * ((1 / 2 : ℝ) * (n : ℝ) ^ θ₁) =
        (1 / 2 : ℝ) * ((n : ℝ) ^ (v₄ - η_V) * (n : ℝ) ^ θ₁) by ring,
        ← Real.rpow_add hn_pos] at hm
    have hq : (((L₁ / Q₁) * (L₂ / Q₁) : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ (X_fl - 2 * θ₁) :=
      (hq_bd Q₁ (1 / 2) _ (by norm_num) hgt).trans_eq (by
        rw [show (1 : ℝ) / (1 / 2 : ℝ) ^ 2 = 4 by norm_num]
        congr 2; dsimp only [X_fl]; ring)
    have hs_r : ((∑ d ∈ D_1,
          (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) ≤
        2 * (n : ℝ) ^ θ₂ + 64 * (n : ℝ) ^ (X_fl - 2 * θ₁) := by
      have h1 : ((∑ d ∈ D_1,
            (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) ≤
          (P₂.card : ℝ) * (2 + 8 * (((L₁ / Q₁) * (L₂ / Q₁) : ℕ) : ℝ) / (p₂_min : ℝ)) := by
        have hn1 : ((∑ d ∈ D_1,
              (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) ≤
            (P₂.card : ℝ) * (2 + ((8 * ((L₁ / Q₁) * (L₂ / Q₁)) / p₂_min : ℕ) : ℝ)) := by
          exact_mod_cast hs
        have hd : ((8 * ((L₁ / Q₁) * (L₂ / Q₁)) / p₂_min : ℕ) : ℝ) ≤
            8 * (((L₁ / Q₁) * (L₂ / Q₁) : ℕ) : ℝ) / (p₂_min : ℝ) := by
          have := (Nat.cast_div_le : ((8 * ((L₁ / Q₁) * (L₂ / Q₁)) / p₂_min : ℕ) : ℝ) ≤
            ((8 * ((L₁ / Q₁) * (L₂ / Q₁)) : ℕ) : ℝ) / (p₂_min : ℝ))
          push_cast at this ⊢; exact this
        exact hn1.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
      have h2 : (P₂.card : ℝ) * (8 * (((L₁ / Q₁) * (L₂ / Q₁) : ℕ) : ℝ) / (p₂_min : ℝ)) ≤
          64 * (n : ℝ) ^ (X_fl - 2 * θ₁) := by
        rw [show (P₂.card : ℝ) * (8 * (((L₁ / Q₁) * (L₂ / Q₁) : ℕ) : ℝ) / (p₂_min : ℝ)) =
          8 * ((P₂.card : ℝ) / (p₂_min : ℝ)) * (((L₁ / Q₁) * (L₂ / Q₁) : ℕ) : ℝ) by ring]
        have hm := mul_le_mul (mul_le_mul_of_nonneg_left hP₂_q (by norm_num : (0 : ℝ) ≤ 8)) hq
          (by positivity) (by positivity)
        linarith
      linarith [show (P₂.card : ℝ) * (2 + 8 * (((L₁ / Q₁) * (L₂ / Q₁) : ℕ) : ℝ) / (p₂_min : ℝ)) =
        2 * (P₂.card : ℝ) +
        (P₂.card : ℝ) * (8 * (((L₁ / Q₁) * (L₂ / Q₁) : ℕ) : ℝ) / (p₂_min : ℝ)) by ring]
    have hP1D3 : ((P₁.card * D₃ : ℕ) : ℝ) ≤ (3 / θ₃) * (n : ℝ) ^ (θ₁ + α) := by
      rw [Nat.cast_mul]
      have hm := mul_le_mul hP₁_le hD₃_le (by positivity) (by positivity)
      rwa [show (n : ℝ) ^ θ₁ * ((3 / θ₃) * (n : ℝ) ^ α) =
        (3 / θ₃) * (n : ℝ) ^ (θ₁ + α) by rw [Real.rpow_add hn_pos]; ring] at hm
    rw [Nat.cast_mul]
    have hm := mul_le_mul hP1D3 hs_r (Nat.cast_nonneg _) (by positivity)
    refine hm.trans_eq ?_
    rw [show (3 / θ₃) * (n : ℝ) ^ (θ₁ + α) * (2 * (n : ℝ) ^ θ₂ + 64 * (n : ℝ) ^ (X_fl - 2 * θ₁)) =
      (3 / θ₃) * (2 * ((n : ℝ) ^ (θ₁ + α) * (n : ℝ) ^ θ₂) +
        64 * ((n : ℝ) ^ (θ₁ + α) * (n : ℝ) ^ (X_fl - 2 * θ₁))) by ring,
      ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    congr 2; · congr 2; ring
    · congr 2; ring
  have hT3 : ((P₃.card * D₁ *
      ∑ d ∈ D_3, (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) ≤
      (3 / θ₁) * (2 * (n : ℝ) ^ (θ₃ + θ₂ + α) + 64 * (n : ℝ) ^ (X_fl - θ₃ + α)) := by
    have hs := primDir_sum_deg_le_nat (a₂ := a₂) (Nat.succ_pos _) hP₂_pr hP₂_min hP₂_nd1
      (show D_3 ⊆ nonAxisPrimDirs (L₁ / Q₃) (L₂ / Q₃) from Finset.filter_subset _ _)
    have hgt : (1 / 2 : ℝ) * (n : ℝ) ^ (v₄ - η_V + θ₃) < (Q₃ : ℝ) * (F : ℝ) := by
      have hrew : (Q₃ : ℝ) * (F : ℝ) = ((V₁ : ℝ) * (F : ℝ)) * (p₃_min : ℝ) := by
        dsimp only [Q₃]; push_cast; ring
      rw [hrew]
      have hm := mul_lt_mul'' hV1_gt hp₃_gt (by positivity) (by positivity)
      rwa [show (n : ℝ) ^ (v₄ - η_V) * ((1 / 2 : ℝ) * (n : ℝ) ^ θ₃) =
        (1 / 2 : ℝ) * ((n : ℝ) ^ (v₄ - η_V) * (n : ℝ) ^ θ₃) by ring,
        ← Real.rpow_add hn_pos] at hm
    have hq : (((L₁ / Q₃) * (L₂ / Q₃) : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ (X_fl - 2 * θ₃) :=
      (hq_bd Q₃ (1 / 2) _ (by norm_num) hgt).trans_eq (by
        rw [show (1 : ℝ) / (1 / 2 : ℝ) ^ 2 = 4 by norm_num]
        congr 2; dsimp only [X_fl]; ring)
    have hs_r : ((∑ d ∈ D_3,
          (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) ≤
        2 * (n : ℝ) ^ θ₂ + 64 * (n : ℝ) ^ (X_fl - 2 * θ₃) := by
      have h1 : ((∑ d ∈ D_3,
            (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) ≤
          (P₂.card : ℝ) * (2 + 8 * (((L₁ / Q₃) * (L₂ / Q₃) : ℕ) : ℝ) / (p₂_min : ℝ)) := by
        have hn1 : ((∑ d ∈ D_3,
              (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℕ) : ℝ) ≤
            (P₂.card : ℝ) * (2 + ((8 * ((L₁ / Q₃) * (L₂ / Q₃)) / p₂_min : ℕ) : ℝ)) := by
          exact_mod_cast hs
        have hd : ((8 * ((L₁ / Q₃) * (L₂ / Q₃)) / p₂_min : ℕ) : ℝ) ≤
            8 * (((L₁ / Q₃) * (L₂ / Q₃) : ℕ) : ℝ) / (p₂_min : ℝ) := by
          have := (Nat.cast_div_le : ((8 * ((L₁ / Q₃) * (L₂ / Q₃)) / p₂_min : ℕ) : ℝ) ≤
            ((8 * ((L₁ / Q₃) * (L₂ / Q₃)) : ℕ) : ℝ) / (p₂_min : ℝ))
          push_cast at this ⊢; exact this
        exact hn1.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
      have h2 : (P₂.card : ℝ) * (8 * (((L₁ / Q₃) * (L₂ / Q₃) : ℕ) : ℝ) / (p₂_min : ℝ)) ≤
          64 * (n : ℝ) ^ (X_fl - 2 * θ₃) := by
        rw [show (P₂.card : ℝ) * (8 * (((L₁ / Q₃) * (L₂ / Q₃) : ℕ) : ℝ) / (p₂_min : ℝ)) =
          8 * ((P₂.card : ℝ) / (p₂_min : ℝ)) * (((L₁ / Q₃) * (L₂ / Q₃) : ℕ) : ℝ) by ring]
        have hm := mul_le_mul (mul_le_mul_of_nonneg_left hP₂_q (by norm_num : (0 : ℝ) ≤ 8)) hq
          (by positivity) (by positivity)
        linarith
      linarith [show (P₂.card : ℝ) * (2 + 8 * (((L₁ / Q₃) * (L₂ / Q₃) : ℕ) : ℝ) / (p₂_min : ℝ)) =
        2 * (P₂.card : ℝ) +
        (P₂.card : ℝ) * (8 * (((L₁ / Q₃) * (L₂ / Q₃) : ℕ) : ℝ) / (p₂_min : ℝ)) by ring]
    have hP3D1 : ((P₃.card * D₁ : ℕ) : ℝ) ≤ (3 / θ₁) * (n : ℝ) ^ (θ₃ + α) := by
      rw [Nat.cast_mul]
      have hm := mul_le_mul hP₃_le hD₁_le (by positivity) (by positivity)
      rwa [show (n : ℝ) ^ θ₃ * ((3 / θ₁) * (n : ℝ) ^ α) =
        (3 / θ₁) * (n : ℝ) ^ (θ₃ + α) by rw [Real.rpow_add hn_pos]; ring] at hm
    rw [Nat.cast_mul]
    have hm := mul_le_mul hP3D1 hs_r (Nat.cast_nonneg _) (by positivity)
    refine hm.trans_eq ?_
    rw [show (3 / θ₁) * (n : ℝ) ^ (θ₃ + α) * (2 * (n : ℝ) ^ θ₂ + 64 * (n : ℝ) ^ (X_fl - 2 * θ₃)) =
      (3 / θ₁) * (2 * ((n : ℝ) ^ (θ₃ + α) * (n : ℝ) ^ θ₂) +
        64 * ((n : ℝ) ^ (θ₃ + α) * (n : ℝ) ^ (X_fl - 2 * θ₃))) by ring,
      ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    congr 2; · congr 2; ring
    · congr 2; ring
  exact ⟨hAB_fl, hT1, hT2, hT3⟩

private theorem close_M1_degenerate_side
    {α β τ₃ θ₁ θ₂ θ₃ C_log : ℝ} {T_max₄ n L₁ L₂ L₃ H D₁ D₂ D₃ D₄ V₁ : ℕ}
    {a₁ a₂ a₃ : ℤ} {P₁ P₂ P₃ : Finset ℕ} {M₁_3D : Finset (ℕ × ℕ × ℕ)}
    (hθ₁_pos : 0 < θ₁) (hθ₂_pos : 0 < θ₂) (hθ₃_pos : 0 < θ₃)
    (hn : 4 ≤ n) (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂)
    (hL₁_le : (L₁ : ℝ) ≤ (n : ℝ) ^ β) (hL₂_le : (L₂ : ℝ) ≤ (n : ℝ) ^ β)
    (hL₃_le : (L₃ : ℝ) ≤ (n : ℝ) ^ τ₃)
    (hP₁_ge : (1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ) ≤ (P₁.card : ℝ))
    (hP₂_ge : (1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ) ≤ (P₂.card : ℝ))
    (hP₃_ge : (1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ) ≤ (P₃.card : ℝ))
    (hcap₁ : ∀ m : ℕ, 0 < m → m ≤ 6 * H → (P₁.filter fun p ↦ p ∣ m).card ≤ D₁)
    (hcap₂ : ∀ m : ℕ, 0 < m → m ≤ 6 * H → (P₂.filter fun p ↦ p ∣ m).card ≤ D₂)
    (hcap₃ : ∀ m : ℕ, 0 < m → m ≤ 6 * H → (P₃.filter fun p ↦ p ∣ m).card ≤ D₃)
    (hD₁_le : (D₁ : ℝ) ≤ (3 / θ₁) * (n : ℝ) ^ α) (hD₂_le : (D₂ : ℝ) ≤ (3 / θ₂) * (n : ℝ) ^ α)
    (hD₃_le : (D₃ : ℝ) ≤ (3 / θ₃) * (n : ℝ) ^ α)
    (hl4 : ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hTriv_n : 3 * (n : ℝ) ^ (β + τ₃) * ((3 / θ₁) * (3 / θ₂) * (3 / θ₃) * (n : ℝ) ^ (3 * α)) *
        (64 * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + 1)) <
      ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
      ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)) *
      ((1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ)))
    (hdeg_side : (L₁ - 1) / V₁ = 0 ∨ (L₂ - 1) / V₁ = 0 ∨ (L₃ - 1) / V₁ = 0)
    (hsh_val : let A₁ := (L₁ - 1) / V₁; let A₂ := (L₂ - 1) / V₁; let A₃ := (L₃ - 1) / V₁
      let Z_sh : Finset ℤ :=
        (Finset.Icc 1 A₃).image fun z : ℕ ↦ a₃ * (z : ℤ) - a₁ * (A₁ : ℤ) - a₂ * (A₂ : ℤ)
      let B₂_sh := Finset.range (2 * A₁ + 1) ×ˢ Finset.range (2 * A₂ + 1)
      ∀ z ∈ Z_sh, ∀ u ∈ B₂_sh,
        0 < (z + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).natAbs ∧
          (z + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).natAbs ≤ 3 * H)
    (hM_sub : M₁_3D ⊆ P₁ ×ˢ (P₂ ×ˢ P₃))
    (hM_cov : let A₁ := (L₁ - 1) / V₁; let A₂ := (L₂ - 1) / V₁; let A₃ := (L₃ - 1) / V₁
      let Z_sh : Finset ℤ :=
        (Finset.Icc 1 A₃).image fun z : ℕ ↦ a₃ * (z : ℤ) - a₁ * (A₁ : ℤ) - a₂ * (A₂ : ℤ)
      let B₂_sh := Finset.range (2 * A₁ + 1) ×ˢ Finset.range (2 * A₂ + 1)
      ∀ e ∈ M₁_3D, ∃ zu ∈ Z_sh ×ˢ B₂_sh,
        (e.1 : ℤ) ∣ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ) ∧
        (e.2.1 : ℤ) ∣ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ) ∧
        (e.2.2 : ℤ) ∣ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ))
    (hM3D_lb : P₁.card * P₂.card * P₃.card ≤
      64 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * M₁_3D.card) :
    False := by
  dsimp only at hsh_val hM_cov
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set A₁ := (L₁ - 1) / V₁; set A₂ := (L₂ - 1) / V₁; set A₃ := (L₃ - 1) / V₁
  set Z_sh : Finset ℤ :=
    (Finset.Icc 1 A₃).image fun z : ℕ ↦ a₃ * (z : ℤ) - a₁ * (A₁ : ℤ) - a₂ * (A₂ : ℤ)
  set B₂_sh := Finset.range (2 * A₁ + 1) ×ˢ Finset.range (2 * A₂ + 1)
  let g_sh : ℤ × (ℕ × ℕ) → ℤ := fun zu ↦ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ)
  have htriv : M₁_3D.card ≤ (Z_sh ×ˢ B₂_sh).card * (D₁ * D₂ * D₃) := by
    have hsub : M₁_3D ⊆ (Z_sh ×ˢ B₂_sh).biUnion fun zu ↦
        (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ g_sh zu) ×ˢ
        ((P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ g_sh zu) ×ˢ
          (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ g_sh zu)) := by
      intro e he
      rcases hM_cov e he with ⟨zu, hzu, h1, h2, h3⟩
      rcases Finset.mem_product.mp (hM_sub he) with ⟨hp1, hp23⟩
      rcases Finset.mem_product.mp hp23 with ⟨hp2, hp3⟩
      exact Finset.mem_biUnion.mpr ⟨zu, hzu, Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hp1, h1⟩, Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hp2, h2⟩, Finset.mem_filter.mpr ⟨hp3, h3⟩⟩⟩⟩
    calc M₁_3D.card ≤ ∑ zu ∈ Z_sh ×ˢ B₂_sh,
            ((P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ g_sh zu) ×ˢ
            ((P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ g_sh zu) ×ˢ
              (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ g_sh zu))).card :=
            (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _zu ∈ Z_sh ×ˢ B₂_sh, (D₁ * D₂ * D₃) := Finset.sum_le_sum fun zu hzu ↦ by
            rcases Finset.mem_product.mp hzu with ⟨hz, hu⟩
            have hv : 0 < (g_sh zu).natAbs ∧ (g_sh zu).natAbs ≤ 3 * H :=
              hsh_val zu.1 hz zu.2 hu
            simp only [Finset.card_product]
            have h1 : (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ g_sh zu).card ≤ D₁ := by
              have heq : (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ g_sh zu) =
                  P₁.filter fun p ↦ p ∣ (g_sh zu).natAbs := by
                ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
              rw [heq]; exact hcap₁ _ hv.1 (by omega)
            have h2 : (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ g_sh zu).card ≤ D₂ := by
              have heq : (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ g_sh zu) =
                  P₂.filter fun p ↦ p ∣ (g_sh zu).natAbs := by
                ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
              rw [heq]; exact hcap₂ _ hv.1 (by omega)
            have h3 : (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ g_sh zu).card ≤ D₃ := by
              have heq : (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ g_sh zu) =
                  P₃.filter fun p ↦ p ∣ (g_sh zu).natAbs := by
                ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
              rw [heq]; exact hcap₃ _ hv.1 (by omega)
            rw [← mul_assoc]; exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      _ = (Z_sh ×ˢ B₂_sh).card * (D₁ * D₂ * D₃) := by rw [Finset.sum_const, smul_eq_mul]
  have hZB_le : ((Z_sh ×ˢ B₂_sh).card : ℝ) ≤ 3 * (n : ℝ) ^ (β + τ₃) := by
    have hA1_L : A₁ ≤ L₁ := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    have hA2_L : A₂ ≤ L₂ := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    have hA3_L : A₃ ≤ L₃ := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    have hZ_A3 : Z_sh.card ≤ A₃ :=
      Finset.card_image_le.trans (by rw [Nat.card_Icc]; exact (Nat.add_sub_cancel A₃ 1).le)
    have hcard_eq : (Z_sh ×ˢ B₂_sh).card = Z_sh.card * ((2 * A₁ + 1) * (2 * A₂ + 1)) := by
      simp only [B₂_sh, Finset.card_product, Finset.card_range]
    rw [hcard_eq]
    rcases hdeg_side with h0 | h0 | h0
    · have hnat : Z_sh.card * ((2 * A₁ + 1) * (2 * A₂ + 1)) ≤ 3 * (L₂ * L₃) := by
        rw [h0]; simp only [mul_zero, zero_add, one_mul]
        calc Z_sh.card * (2 * A₂ + 1) ≤ L₃ * (3 * L₂) :=
              Nat.mul_le_mul (hZ_A3.trans hA3_L)
                ((Nat.add_le_add (Nat.mul_le_mul_left 2 hA2_L) hL₂).trans_eq (by ring))
          _ = 3 * (L₂ * L₃) := by ring
      have hr : ((Z_sh.card * ((2 * A₁ + 1) * (2 * A₂ + 1)) : ℕ) : ℝ) ≤
          3 * ((L₂ : ℝ) * (L₃ : ℝ)) := by exact_mod_cast hnat
      have hm := mul_le_mul hL₂_le hL₃_le (by positivity) (by positivity)
      rw [← Real.rpow_add hn_pos] at hm
      exact hr.trans (mul_le_mul_of_nonneg_left hm (by norm_num))
    · have hnat : Z_sh.card * ((2 * A₁ + 1) * (2 * A₂ + 1)) ≤ 3 * (L₁ * L₃) := by
        rw [h0]; simp only [mul_zero, zero_add, mul_one]
        calc Z_sh.card * (2 * A₁ + 1) ≤ L₃ * (3 * L₁) :=
              Nat.mul_le_mul (hZ_A3.trans hA3_L)
                ((Nat.add_le_add (Nat.mul_le_mul_left 2 hA1_L) hL₁).trans_eq (by ring))
          _ = 3 * (L₁ * L₃) := by ring
      have hr : ((Z_sh.card * ((2 * A₁ + 1) * (2 * A₂ + 1)) : ℕ) : ℝ) ≤
          3 * ((L₁ : ℝ) * (L₃ : ℝ)) := by exact_mod_cast hnat
      have hm := mul_le_mul hL₁_le hL₃_le (by positivity) (by positivity)
      rw [← Real.rpow_add hn_pos] at hm
      exact hr.trans (mul_le_mul_of_nonneg_left hm (by norm_num))
    · have hZ0 : Z_sh.card = 0 := Nat.eq_zero_of_le_zero (hZ_A3.trans h0.le)
      rw [hZ0, zero_mul, Nat.cast_zero]; positivity
  have hD123 : (D₁ : ℝ) * (D₂ : ℝ) * (D₃ : ℝ) ≤
      (3 / θ₁) * (3 / θ₂) * (3 / θ₃) * (n : ℝ) ^ (3 * α) := by
    have hm := mul_le_mul (mul_le_mul hD₁_le hD₂_le (by positivity) (by positivity)) hD₃_le
      (by positivity) (by positivity)
    rwa [show (3 / θ₁) * (n : ℝ) ^ α * ((3 / θ₂) * (n : ℝ) ^ α) * ((3 / θ₃) * (n : ℝ) ^ α) =
      (3 / θ₁) * (3 / θ₂) * (3 / θ₃) * (n : ℝ) ^ (3 * α) by
        rw [show (3 * α : ℝ) = α + α + α by ring, Real.rpow_add hn_pos, Real.rpow_add hn_pos]
        ring] at hm
  have hK4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hl4 (T_max₄ + 1)
  have hP123_ge : ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
      ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)) *
      ((1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ)) ≤
      (P₁.card : ℝ) * (P₂.card : ℝ) * (P₃.card : ℝ) :=
    mul_le_mul (mul_le_mul hP₁_ge hP₂_ge (by positivity) (Nat.cast_nonneg _)) hP₃_ge
      (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hlb_r : (P₁.card : ℝ) * (P₂.card : ℝ) * (P₃.card : ℝ) ≤
      (((Z_sh ×ˢ B₂_sh).card : ℝ) * ((D₁ : ℝ) * (D₂ : ℝ) * (D₃ : ℝ))) *
        (64 * ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ^ (T_max₄ + 1)) := by
    have h1 : P₁.card * P₂.card * P₃.card ≤
        64 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * ((Z_sh ×ˢ B₂_sh).card * (D₁ * D₂ * D₃)) :=
      hM3D_lb.trans (Nat.mul_le_mul_left _ htriv)
    have h2 : (P₁.card : ℝ) * (P₂.card : ℝ) * (P₃.card : ℝ) ≤
        64 * ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ^ (T_max₄ + 1) *
          (((Z_sh ×ˢ B₂_sh).card : ℝ) * ((D₁ : ℝ) * (D₂ : ℝ) * (D₃ : ℝ))) := by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
        (Nat.cast_le (α := ℝ)).mpr h1
    exact h2.trans_eq (by ring)
  have hprod := mul_le_mul (mul_le_mul hZB_le hD123 (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_left hK4 (by norm_num : (0 : ℝ) ≤ 64)) (by positivity) (by positivity)
  exact not_lt_of_ge (hP123_ge.trans (hlb_r.trans hprod)) hTriv_n

/-- **Parameterized Asymptotic Closure of Branch `M₁` (Collinear Heavy Triples):**
Closes every dense set `M₁ ⊆ P₁ × (P₂ × P₃)` of collinear heavy triples with per-triple offsets
`cOf : ℕ × ℕ × ℕ → ℤ` and outer-fiber multiplicity `1 ≤ F ≤ n ^ τ_rest`, using two-`k` reverse KST
on `D_flat` and `eventually_close_M1_3D` on `M₁_3D`. -/
theorem eventually_close_branch_M1
    {α β τ₃ τ_rest θ₁ θ₂ θ₃ v₄ η_V C_log : ℝ} {k₁ k₃ k_sh T_max₄ : ℕ}
    (hk₁ : 2 ≤ k₁) (hk₃ : 2 ≤ k₃) (hksh : 2 ≤ k_sh)
    (hα : 0 < α) (hβ : 0 < β) (hηV : 0 < η_V) (hClog : 0 < C_log)
    (hθ₁ : α < θ₁) (hθ₂ : α < θ₂) (hθ₃ : α < θ₃)
    (hB1 : β + τ₃ + 3 * α < θ₁ + θ₂ + θ₃)
    (hKer : 2 * β + τ_rest < 1 - α + v₄ - η_V)
    (hMax2 : max β τ₃ + τ_rest < v₄ - η_V + θ₂)
    (hL3_min : τ₃ + τ_rest < v₄ - η_V + min θ₁ θ₃)
    (hτ_lt : τ₃ + τ_rest < v₄ + θ₃ / 3 - η_V)
    (hFlat1 : 2 * β + τ_rest - 2 * v₄ + 2 * η_V < (k₁ : ℝ) * θ₁)
    (hFlat3 : 2 * β + τ_rest - 2 * v₄ + 2 * η_V < (k₃ : ℝ) * θ₃)
    (hFlat2 : (((k₁ - 1) * (k₃ - 1) - 1 : ℕ) : ℝ) * (2 * β + τ_rest - 2 * v₄ + 2 * η_V) +
      ((k₁ + k₃ : ℕ) : ℝ) * α < ((k₁ * k₃ : ℕ) : ℝ) * θ₂)
    (hLine : max (τ₃ + τ_rest - v₄ + η_V) 0 +
      max (max (2 * α + max (β + τ_rest - v₄ + η_V) 0) (θ₁ + α))
        (max (θ₁ / 2 + θ₂) (θ₁ / 2 + max (β + τ_rest - v₄ + η_V) 0)) < θ₁ + θ₂)
    (hPack : 2 * β + 2 * τ_rest - 3 * v₄ + 3 * η_V < θ₁ + θ₂ + θ₃ / 3)
    (hStep : max (β + τ_rest - v₄ + η_V) 0 + max (τ₃ + τ_rest - v₄ + η_V) 0 < θ₁ + θ₂ + θ₃ / 3)
    (hM1_1 : 2 * β + τ₃ + 3 * τ_rest - 4 * v₄ - 2 * θ₃ / 3 + 4 * η_V < θ₁ + θ₂)
    (hM1_2 : ((k_sh - 1 : ℕ) : ℝ) *
      (2 * β + τ₃ + 3 * τ_rest - 4 * v₄ - 2 * θ₃ / 3 + 4 * η_V) + α < (k_sh : ℝ) * θ₂)
    (hM1_k : 2 * β + τ₃ + 3 * τ_rest - 4 * v₄ - 2 * θ₃ / 3 + 4 * η_V < (k_sh : ℝ) * θ₁) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (L₁ L₂ L₃ F H D₁ D₂ D₃ D₄ V : ℕ) (c₀ a₁ a₂ a₃ : ℤ) (cOf : ℕ × ℕ × ℕ → ℤ)
        (P₁ P₂ P₃ : Finset ℕ) (M₁ : Finset (ℕ × ℕ × ℕ)),
        1 ≤ L₁ → 1 ≤ L₂ → 1 ≤ L₃ → 2 ≤ V → 1 ≤ F → (F : ℝ) ≤ (n : ℝ) ^ τ_rest →
        (n : ℝ) ^ (v₄ - η_V) < ((V - 1 : ℕ) : ℝ) * (F : ℝ) →
        (L₁ : ℝ) ≤ (n : ℝ) ^ β → (L₂ : ℝ) ≤ (n : ℝ) ^ β → (L₃ : ℝ) ≤ (n : ℝ) ^ τ₃ →
        ((L₁ * L₂ * L₃ * F : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β) →
        (1 / 12 : ℝ) * (n : ℝ) ^ (1 - α) ≤
          (((box3 L₁ L₂ L₃).image fun u ↦
            a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)).card : ℝ) * (F : ℝ) →
        P₁ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁) →
        P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂) →
        P₃ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₃) →
        Disjoint P₁ P₂ → Disjoint P₁ P₃ →
        (∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁) →
        (∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁) → (∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₂) →
        (∀ p ∈ P₃, ¬ (p : ℤ) ∣ a₁) →
        (1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ) ≤ (P₁.card : ℝ) → (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁ →
        (1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ) ≤ (P₂.card : ℝ) → (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂ →
        (1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ) ≤ (P₃.card : ℝ) → (P₃.card : ℝ) ≤ (n : ℝ) ^ θ₃ →
        (∀ u ∈ box3 L₁ L₂ L₃,
          0 < c₀ + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
            c₀ + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ≤ H) →
        (∀ m : ℕ, 0 < m → m ≤ 6 * H → (P₁.filter fun p ↦ p ∣ m).card ≤ D₁) →
        (∀ m : ℕ, 0 < m → m ≤ 6 * H → (P₂.filter fun p ↦ p ∣ m).card ≤ D₂) →
        (∀ m : ℕ, 0 < m → m ≤ 6 * H → (P₃.filter fun p ↦ p ∣ m).card ≤ D₃) →
        (D₁ : ℝ) ≤ (3 / θ₁) * (n : ℝ) ^ α → (D₂ : ℝ) ≤ (3 / θ₂) * (n : ℝ) ^ α →
        (D₃ : ℝ) ≤ (3 / θ₃) * (n : ℝ) ^ α →
        ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
        ((Nat.log 2 D₂ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
        ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
        ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ) →
        M₁ ⊆ P₁ ×ˢ (P₂ ×ˢ P₃) →
        (∀ e ∈ M₁, V ≤ ((box3 L₁ L₂ L₃).filter fun u ↦
          (e.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
          (e.2.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
          (e.2.2 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)).card) →
        (∀ e ∈ M₁, ¬ IsNonCollinear3 ((box3 L₁ L₂ L₃).filter fun u ↦
          (e.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
          (e.2.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
          (e.2.2 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ))) →
        P₁.card * P₂.card * P₃.card ≤ 16 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * M₁.card →
        False := by
  have hθ₁_pos : 0 < θ₁ := lt_trans hα hθ₁
  have hθ₂_pos : 0 < θ₂ := lt_trans hα hθ₂
  have hθ₃_pos : 0 < θ₃ := lt_trans hα hθ₃
  set X_fl := 2 * β + τ_rest - 2 * v₄ + 2 * η_V
  obtain ⟨δ_fl, hδ_fl_pos, hfl_ev⟩ := exists_dual_box_3band_twoK_lt (C_d := 3) (C_log := C_log)
    hk₁ hk₃ hα hθ₁ hθ₃ hθ₂ (by norm_num) hClog hFlat1 hFlat3 hFlat2
  have h3D_ev := eventually_close_M1_3D (T_max₄ := T_max₄) (C_log := C_log) hksh hα hβ hηV hClog
    hθ₁ hθ₂ hθ₃ hτ_lt hLine hPack hStep hM1_1 hM1_2 hM1_k
  have hXfl_lt_sum : X_fl < θ₁ + θ₂ + θ₃ := by
    have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast (by omega : 0 < k₁)
    have hk₃_pos : (0 : ℝ) < (k₃ : ℝ) := by exact_mod_cast (by omega : 0 < k₃)
    have hK_pos : (0 : ℝ) < ((k₁ * k₃ : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (by omega) (by omega)
    have hm_eq : (((k₁ - 1) * (k₃ - 1) - 1 : ℕ) : ℝ) =
        ((k₁ * k₃ : ℕ) : ℝ) - ((k₁ + k₃ : ℕ) : ℝ) := by
      have h1 : 1 ≤ (k₁ - 1) * (k₃ - 1) := Nat.mul_pos (by omega) (by omega)
      have hmul : k₁ * k₃ = (k₁ - 1) * (k₃ - 1) + (k₁ - 1) + (k₃ - 1) + 1 := by
        obtain ⟨a, rfl⟩ : ∃ a, k₁ = a + 1 := ⟨k₁ - 1, by omega⟩
        obtain ⟨b, rfl⟩ : ∃ b, k₃ = b + 1 := ⟨k₃ - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; ring
      have hadd : ((k₁ - 1) * (k₃ - 1) - 1) + (k₁ + k₃) = k₁ * k₃ := by omega
      have hcast : (((k₁ - 1) * (k₃ - 1) - 1 : ℕ) : ℝ) + ((k₁ + k₃ : ℕ) : ℝ) =
          ((k₁ * k₃ : ℕ) : ℝ) := by exact_mod_cast hadd
      linarith
    have hK : ((k₁ * k₃ : ℕ) : ℝ) = (k₁ : ℝ) * (k₃ : ℝ) := by exact_mod_cast rfl
    have hM : ((k₁ + k₃ : ℕ) : ℝ) = (k₁ : ℝ) + (k₃ : ℝ) := by exact_mod_cast rfl
    have h1 : (k₃ : ℝ) * X_fl < (k₁ : ℝ) * (k₃ : ℝ) * θ₁ := by nlinarith only [hFlat1, hk₃_pos]
    have h3 : (k₁ : ℝ) * X_fl < (k₁ : ℝ) * (k₃ : ℝ) * θ₃ := by nlinarith only [hFlat3, hk₁_pos]
    have h2 : ((k₁ * k₃ : ℕ) : ℝ) * X_fl < ((k₁ * k₃ : ℕ) : ℝ) * (θ₁ + θ₂ + θ₃) := by
      rw [hm_eq, hK, hM] at hFlat2; rw [hK]; nlinarith only [h1, h3, hFlat2, hα, hk₁_pos, hk₃_pos]
    exact lt_of_mul_lt_mul_left h2 hK_pos.le
  have hKer_ev := eventually_rpow_lt_const_mul_rpow (γ₁ := 2 * β + τ_rest)
    (γ₂ := 1 - α + v₄ - η_V) (c := 1 / 36) (by norm_num) hKer
  have hL3_1_ev := eventually_rpow_lt_const_mul_rpow (γ₁ := τ₃ + τ_rest) (γ₂ := v₄ - η_V + θ₁)
    (c := 1 / 2) (by norm_num) (lt_of_lt_of_le hL3_min (by linarith [min_le_left θ₁ θ₃]))
  have hL3_3_ev := eventually_rpow_lt_const_mul_rpow (γ₁ := τ₃ + τ_rest) (γ₂ := v₄ - η_V + θ₃)
    (c := 1 / 2) (by norm_num) (lt_of_lt_of_le hL3_min (by linarith [min_le_right θ₁ θ₃]))
  have hMax2_ev := eventually_rpow_lt_const_mul_rpow (γ₁ := max β τ₃ + τ_rest)
    (γ₂ := v₄ - η_V + θ₂) (c := 1 / 2) (by norm_num) hMax2
  have hTriv_ev : ∀ᶠ n : ℕ in Filter.atTop,
      3 * (n : ℝ) ^ (β + τ₃) * ((3 / θ₁) * (3 / θ₂) * (3 / θ₃) * (n : ℝ) ^ (3 * α)) *
        (64 * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + 1)) <
      ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
      ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)) *
      ((1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ)) := by
    set Ct : ℝ := 3 * ((3 / θ₁) * (3 / θ₂) * (3 / θ₃)) * (64 * C_log ^ (T_max₄ + 1))
    have hlt := eventually_polylog_rpow_lt (T_max₄ + 4) (γ₁ := β + τ₃ + 3 * α)
      (γ₂ := θ₁ + θ₂ + θ₃) (c := 1 / (512 * Ct)) (by positivity) hB1
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hlt] with n hn h
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [show ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
        ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)) *
        ((1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ)) =
      (1 / 512) * (n : ℝ) ^ (θ₁ + θ₂ + θ₃) / (Real.log (n : ℝ)) ^ 3 by
        rw [Real.rpow_add hn_pos, Real.rpow_add hn_pos]; ring]
    refine (lt_div_iff₀ (by positivity : 0 < (Real.log (n : ℝ)) ^ 3)).mpr ?_
    have hm := mul_lt_mul_of_pos_left h (show 0 < Ct by positivity)
    have hCt_ne : Ct ≠ 0 := by positivity
    rw [show Ct * (1 / (512 * Ct) * (n : ℝ) ^ (θ₁ + θ₂ + θ₃)) =
      (1 / 512) * (n : ℝ) ^ (θ₁ + θ₂ + θ₃) by field_simp [hCt_ne]] at hm
    have heq : 3 * (n : ℝ) ^ (β + τ₃) * ((3 / θ₁) * (3 / θ₂) * (3 / θ₃) * (n : ℝ) ^ (3 * α)) *
        (64 * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + 1)) * (Real.log (n : ℝ)) ^ 3 =
        Ct * ((Real.log (n : ℝ)) ^ (T_max₄ + 4) * (n : ℝ) ^ (β + τ₃ + 3 * α)) := by
      rw [mul_pow, show (Real.log (n : ℝ)) ^ (T_max₄ + 4) =
        (Real.log (n : ℝ)) ^ (T_max₄ + 1) * (Real.log (n : ℝ)) ^ 3 by rw [← pow_add],
        Real.rpow_add hn_pos (β + τ₃) (3 * α)]
      dsimp only [Ct]; ring
    linarith
  have hSum_ev : ∀ᶠ n : ℕ in Filter.atTop,
      (32 * (n : ℝ) ^ (X_fl - θ₁ - θ₃ + α) * (3 / θ₂) +
        (3 / θ₃) * (2 * (n : ℝ) ^ (θ₁ + θ₂ + α) + 64 * (n : ℝ) ^ (X_fl - θ₁ + α)) +
        (3 / θ₁) * (2 * (n : ℝ) ^ (θ₃ + θ₂ + α) + 64 * (n : ℝ) ^ (X_fl - θ₃ + α)) +
        (n : ℝ) ^ (θ₁ + θ₂ + θ₃ - δ_fl)) *
        (32 * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + 1)) <
      ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
      ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)) *
      ((1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ)) := by
    set γ_s := max (max (max (X_fl - θ₁ - θ₃ + α) (θ₁ + θ₂ + α))
        (max (X_fl - θ₁ + α) (θ₃ + θ₂ + α)))
      (max (X_fl - θ₃ + α) (θ₁ + θ₂ + θ₃ - δ_fl))
    have hγs_lt : γ_s < θ₁ + θ₂ + θ₃ := by
      simp only [γ_s, max_lt_iff]
      exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
        ⟨by linarith, by linarith⟩⟩
    set Cs : ℝ := (32 * (3 / θ₂) + 66 * (3 / θ₃) + 66 * (3 / θ₁) + 1) *
      (32 * C_log ^ (T_max₄ + 1))
    have hlt := eventually_polylog_rpow_lt (T_max₄ + 4) (γ₁ := γ_s) (γ₂ := θ₁ + θ₂ + θ₃)
      (c := 1 / (512 * Cs)) (by positivity) hγs_lt
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hlt] with n hn h
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have ha1 : (n : ℝ) ^ (X_fl - θ₁ - θ₃ + α) ≤ (n : ℝ) ^ γ_s :=
      Real.rpow_le_rpow_of_exponent_le h1n
        (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
    have ha2 : (n : ℝ) ^ (θ₁ + θ₂ + α) ≤ (n : ℝ) ^ γ_s := Real.rpow_le_rpow_of_exponent_le h1n
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
    have ha3 : (n : ℝ) ^ (X_fl - θ₁ + α) ≤ (n : ℝ) ^ γ_s := Real.rpow_le_rpow_of_exponent_le h1n
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
    have ha4 : (n : ℝ) ^ (θ₃ + θ₂ + α) ≤ (n : ℝ) ^ γ_s := Real.rpow_le_rpow_of_exponent_le h1n
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
    have ha5 : (n : ℝ) ^ (X_fl - θ₃ + α) ≤ (n : ℝ) ^ γ_s := Real.rpow_le_rpow_of_exponent_le h1n
      (le_trans (le_max_left _ _) (le_max_right _ _))
    have ha6 : (n : ℝ) ^ (θ₁ + θ₂ + θ₃ - δ_fl) ≤ (n : ℝ) ^ γ_s :=
      Real.rpow_le_rpow_of_exponent_le h1n (le_trans (le_max_right _ _) (le_max_right _ _))
    have hbr : 32 * (n : ℝ) ^ (X_fl - θ₁ - θ₃ + α) * (3 / θ₂) +
        (3 / θ₃) * (2 * (n : ℝ) ^ (θ₁ + θ₂ + α) + 64 * (n : ℝ) ^ (X_fl - θ₁ + α)) +
        (3 / θ₁) * (2 * (n : ℝ) ^ (θ₃ + θ₂ + α) + 64 * (n : ℝ) ^ (X_fl - θ₃ + α)) +
        (n : ℝ) ^ (θ₁ + θ₂ + θ₃ - δ_fl) ≤
        (32 * (3 / θ₂) + 66 * (3 / θ₃) + 66 * (3 / θ₁) + 1) * (n : ℝ) ^ γ_s := by
      have c1 : (0 : ℝ) < 3 / θ₁ := by positivity
      have c2 : (0 : ℝ) < 3 / θ₂ := by positivity
      have c3 : (0 : ℝ) < 3 / θ₃ := by positivity
      have m1 : 32 * (n : ℝ) ^ (X_fl - θ₁ - θ₃ + α) * (3 / θ₂) ≤
          32 * (3 / θ₂) * (n : ℝ) ^ γ_s := by
        have := mul_le_mul_of_nonneg_right ha1 (show (0 : ℝ) ≤ 32 * (3 / θ₂) by positivity)
        linarith
      have m2 : (3 / θ₃) * (2 * (n : ℝ) ^ (θ₁ + θ₂ + α) + 64 * (n : ℝ) ^ (X_fl - θ₁ + α)) ≤
          66 * (3 / θ₃) * (n : ℝ) ^ γ_s := by
        have := mul_le_mul_of_nonneg_left (by linarith :
          2 * (n : ℝ) ^ (θ₁ + θ₂ + α) + 64 * (n : ℝ) ^ (X_fl - θ₁ + α) ≤ 66 * (n : ℝ) ^ γ_s) c3.le
        linarith
      have m3 : (3 / θ₁) * (2 * (n : ℝ) ^ (θ₃ + θ₂ + α) + 64 * (n : ℝ) ^ (X_fl - θ₃ + α)) ≤
          66 * (3 / θ₁) * (n : ℝ) ^ γ_s := by
        have := mul_le_mul_of_nonneg_left (by linarith :
          2 * (n : ℝ) ^ (θ₃ + θ₂ + α) + 64 * (n : ℝ) ^ (X_fl - θ₃ + α) ≤ 66 * (n : ℝ) ^ γ_s) c1.le
        linarith
      linarith
    rw [show ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
        ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)) *
        ((1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ)) =
      (1 / 512) * (n : ℝ) ^ (θ₁ + θ₂ + θ₃) / (Real.log (n : ℝ)) ^ 3 by
        rw [Real.rpow_add hn_pos, Real.rpow_add hn_pos]; ring]
    refine (lt_div_iff₀ (by positivity : 0 < (Real.log (n : ℝ)) ^ 3)).mpr ?_
    have hmul := mul_le_mul_of_nonneg_right hbr (show (0 : ℝ) ≤
      32 * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + 1) * (Real.log (n : ℝ)) ^ 3 by positivity)
    have hm := mul_lt_mul_of_pos_left h (show 0 < Cs by positivity)
    have hCs_ne : Cs ≠ 0 := by positivity
    rw [show Cs * (1 / (512 * Cs) * (n : ℝ) ^ (θ₁ + θ₂ + θ₃)) =
      (1 / 512) * (n : ℝ) ^ (θ₁ + θ₂ + θ₃) by field_simp [hCs_ne]] at hm
    have hrew : (32 * (3 / θ₂) + 66 * (3 / θ₃) + 66 * (3 / θ₁) + 1) * (n : ℝ) ^ γ_s *
        (32 * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + 1) * (Real.log (n : ℝ)) ^ 3) =
        Cs * ((Real.log (n : ℝ)) ^ (T_max₄ + 4) * (n : ℝ) ^ γ_s) := by
      rw [mul_pow, show (Real.log (n : ℝ)) ^ (T_max₄ + 4) =
        (Real.log (n : ℝ)) ^ (T_max₄ + 1) * (Real.log (n : ℝ)) ^ 3 by rw [← pow_add]]
      dsimp only [Cs]; ring
    linarith
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hKer_ev, hL3_1_ev, hL3_3_ev, hMax2_ev,
    hTriv_ev, hSum_ev, hfl_ev, h3D_ev]
    with n hn hKer_n hL3_1_n hL3_3_n hMax2_n hTriv_n hSum_n hfl_n h3D_n
    L₁ L₂ L₃ F H D₁ D₂ D₃ D₄ V c₀ a₁ a₂ a₃ cOf P₁ P₂ P₃ M₁
    hL₁ hL₂ hL₃ hV2 hF1 hF_le hV1_gt hL₁_le hL₂_le hL₃_le hL123F_le hIm_ge
    hP₁_sub hP₂_sub hP₃_sub hdisj12 hdisj13 hP₁_nd hP₂_nd1 hP₂_nd2 hP₃_nd
    hP₁_ge hP₁_le hP₂_ge hP₂_le hP₃_ge hP₃_le
    hB_val hcap₁ hcap₂ hcap₃ hD₁_le hD₂_le hD₃_le hl1 hl2 hl3 hl4
    hM_sub hM_sol hM_col hM_lb
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hF_pos : (0 : ℝ) < (F : ℝ) := by exact_mod_cast (by omega : 0 < F)
  set V₁ := V - 1
  set A₁ := (L₁ - 1) / V₁; set A₂ := (L₂ - 1) / V₁; set A₃ := (L₃ - 1) / V₁
  have hL12F_le : ((L₁ * L₂ * F : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β) := by
    have hnat : L₁ * L₂ * F ≤ L₁ * L₂ * L₃ * F := by
      have := Nat.mul_le_mul_right F (Nat.le_mul_of_pos_right (L₁ * L₂) (by omega : 0 < L₃))
      exact this
    exact (Nat.cast_le.mpr hnat).trans hL123F_le
  have hno_ker : ∀ w : ℤ × ℤ × ℤ, w ≠ (0, 0, 0) →
      w.1.natAbs ≤ A₁ → w.2.1.natAbs ≤ A₂ → w.2.2.natAbs ≤ A₃ →
      a₁ * w.1 + a₂ * w.2.1 + a₃ * w.2.2 ≠ 0 := by
    intro w hw h1 h2 h3 hdot
    have hdot' : dot3 (a₁, a₂, a₃) w = 0 := by unfold dot3; exact hdot
    have him := card_image_3d_le_of_kernel_vec (L₁ := L₁) (L₂ := L₂) (L₃ := L₃) (c₀ := 0) hw hdot'
    simp only [zero_add] at him
    have hmul : ((box3 L₁ L₂ L₃).image fun u ↦
        a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)).card * V₁ ≤
        3 * (L₁ * L₂ * L₃) := by
      have c1 : w.1.natAbs * V₁ ≤ L₁ :=
        (Nat.mul_le_mul_right V₁ h1).trans
          ((Nat.div_mul_le_self (L₁ - 1) V₁).trans (Nat.sub_le _ _))
      have c2 : w.2.1.natAbs * V₁ ≤ L₂ :=
        (Nat.mul_le_mul_right V₁ h2).trans
          ((Nat.div_mul_le_self (L₂ - 1) V₁).trans (Nat.sub_le _ _))
      have c3 : w.2.2.natAbs * V₁ ≤ L₃ :=
        (Nat.mul_le_mul_right V₁ h3).trans
          ((Nat.div_mul_le_self (L₃ - 1) V₁).trans (Nat.sub_le _ _))
      have h1' : (w.1.natAbs * L₂ * L₃ + L₁ * w.2.1.natAbs * L₃ + L₁ * L₂ * w.2.2.natAbs) * V₁ ≤
          3 * (L₁ * L₂ * L₃) := by
        have p1 : (w.1.natAbs * V₁) * (L₂ * L₃) ≤ L₁ * (L₂ * L₃) := Nat.mul_le_mul_right _ c1
        have p2 : (w.2.1.natAbs * V₁) * (L₁ * L₃) ≤ L₂ * (L₁ * L₃) := Nat.mul_le_mul_right _ c2
        have p3 : (w.2.2.natAbs * V₁) * (L₁ * L₂) ≤ L₃ * (L₁ * L₂) := Nat.mul_le_mul_right _ c3
        calc (w.1.natAbs * L₂ * L₃ + L₁ * w.2.1.natAbs * L₃ + L₁ * L₂ * w.2.2.natAbs) * V₁
            = (w.1.natAbs * V₁) * (L₂ * L₃) + (w.2.1.natAbs * V₁) * (L₁ * L₃) +
                (w.2.2.natAbs * V₁) * (L₁ * L₂) := by ring
          _ ≤ L₁ * (L₂ * L₃) + L₂ * (L₁ * L₃) + L₃ * (L₁ * L₂) :=
                add_le_add (add_le_add p1 p2) p3
          _ = 3 * (L₁ * L₂ * L₃) := by ring
      exact (Nat.mul_le_mul_right V₁ him).trans h1'
    have hIm_r : (((box3 L₁ L₂ L₃).image fun u ↦
        a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)).card : ℝ) * (F : ℝ) *
        ((V₁ : ℝ) * (F : ℝ)) ≤ 3 * (n : ℝ) ^ (2 * β + τ_rest) := by
      have h1' : ((((box3 L₁ L₂ L₃).image fun u ↦
          a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)).card * V₁ : ℕ) : ℝ) *
          ((F : ℝ) * (F : ℝ)) ≤ 3 * ((L₁ * L₂ * L₃ * F : ℕ) : ℝ) * (F : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hmul)
          (show (0 : ℝ) ≤ (F : ℝ) * (F : ℝ) by positivity)
        refine hm.trans_eq ?_; push_cast; ring
      have hL : ((((box3 L₁ L₂ L₃).image fun u ↦
          a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)).card * V₁ : ℕ) : ℝ) *
          ((F : ℝ) * (F : ℝ)) =
          (((box3 L₁ L₂ L₃).image fun u ↦
            a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)).card : ℝ) * (F : ℝ) *
            ((V₁ : ℝ) * (F : ℝ)) := by push_cast; ring
      rw [hL] at h1'
      have hR : 3 * ((L₁ * L₂ * L₃ * F : ℕ) : ℝ) * (F : ℝ) ≤ 3 * (n : ℝ) ^ (2 * β + τ_rest) := by
        have hm := mul_le_mul (mul_le_mul_of_nonneg_left hL123F_le (by norm_num : (0 : ℝ) ≤ 3))
          hF_le (by positivity) (by positivity)
        exact hm.trans_eq (by rw [mul_assoc, ← Real.rpow_add hn_pos])
      exact h1'.trans hR
    have hLHS : (1 / 12 : ℝ) * (n : ℝ) ^ (1 - α + v₄ - η_V) <
        (((box3 L₁ L₂ L₃).image fun u ↦
          a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)).card : ℝ) * (F : ℝ) *
          ((V₁ : ℝ) * (F : ℝ)) := by
      have hm := mul_lt_mul_of_pos_left hV1_gt (show (0 : ℝ) < (1 / 12 : ℝ) * (n : ℝ) ^ (1 - α) by
        positivity)
      have hm2 := lt_of_lt_of_le hm (mul_le_mul_of_nonneg_right hIm_ge (by positivity))
      rwa [show (1 / 12 : ℝ) * (n : ℝ) ^ (1 - α) * (n : ℝ) ^ (v₄ - η_V) =
        (1 / 12 : ℝ) * ((n : ℝ) ^ (1 - α) * (n : ℝ) ^ (v₄ - η_V)) by ring,
        ← Real.rpow_add hn_pos,
        show (1 - α) + (v₄ - η_V) = 1 - α + v₄ - η_V by ring] at hm2
    have hlt := mul_lt_mul_of_pos_left hKer_n (by norm_num : (0 : ℝ) < 3)
    rw [show 3 * (1 / 36 * (n : ℝ) ^ (1 - α + v₄ - η_V)) =
      (1 / 12) * (n : ℝ) ^ (1 - α + v₄ - η_V) by ring] at hlt
    linarith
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
  have hL3F_le : (L₃ : ℝ) * (F : ℝ) ≤ (n : ℝ) ^ (τ₃ + τ_rest) := by
    have hm := mul_le_mul hL₃_le hF_le (by positivity) (by positivity)
    rwa [← Real.rpow_add hn_pos] at hm
  have hL3_1_nat : L₃ ≤ V₁ * p₁_min := by
    have hgt : (1 / 2 : ℝ) * (n : ℝ) ^ (v₄ - η_V + θ₁) < ((V₁ * p₁_min : ℕ) : ℝ) * (F : ℝ) := by
      have hm := mul_lt_mul'' hV1_gt hp₁_gt (by positivity) (by positivity)
      rw [show (n : ℝ) ^ (v₄ - η_V) * ((1 / 2 : ℝ) * (n : ℝ) ^ θ₁) =
        (1 / 2 : ℝ) * ((n : ℝ) ^ (v₄ - η_V) * (n : ℝ) ^ θ₁) by ring,
        ← Real.rpow_add hn_pos] at hm
      push_cast; linarith
    have hle : (L₃ : ℝ) * (F : ℝ) ≤ ((V₁ * p₁_min : ℕ) : ℝ) * (F : ℝ) := by linarith
    exact_mod_cast le_of_mul_le_mul_right hle hF_pos
  have hL3_3_nat : L₃ ≤ V₁ * p₃_min := by
    have hgt : (1 / 2 : ℝ) * (n : ℝ) ^ (v₄ - η_V + θ₃) < ((V₁ * p₃_min : ℕ) : ℝ) * (F : ℝ) := by
      have hm := mul_lt_mul'' hV1_gt hp₃_gt (by positivity) (by positivity)
      rw [show (n : ℝ) ^ (v₄ - η_V) * ((1 / 2 : ℝ) * (n : ℝ) ^ θ₃) =
        (1 / 2 : ℝ) * ((n : ℝ) ^ (v₄ - η_V) * (n : ℝ) ^ θ₃) by ring,
        ← Real.rpow_add hn_pos] at hm
      push_cast; linarith
    have hle : (L₃ : ℝ) * (F : ℝ) ≤ ((V₁ * p₃_min : ℕ) : ℝ) * (F : ℝ) := by linarith
    exact_mod_cast le_of_mul_le_mul_right hle hF_pos
  have hmax_2_nat : max L₁ (max L₂ L₃) ≤ V₁ * p₂_min := by
    have hgt : (1 / 2 : ℝ) * (n : ℝ) ^ (v₄ - η_V + θ₂) < ((V₁ * p₂_min : ℕ) : ℝ) * (F : ℝ) := by
      have hm := mul_lt_mul'' hV1_gt hp₂_gt (by positivity) (by positivity)
      rw [show (n : ℝ) ^ (v₄ - η_V) * ((1 / 2 : ℝ) * (n : ℝ) ^ θ₂) =
        (1 / 2 : ℝ) * ((n : ℝ) ^ (v₄ - η_V) * (n : ℝ) ^ θ₂) by ring,
        ← Real.rpow_add hn_pos] at hm
      push_cast; linarith
    have hmax_le : ((max L₁ (max L₂ L₃) : ℕ) : ℝ) * (F : ℝ) ≤ (n : ℝ) ^ (max β τ₃ + τ_rest) := by
      have hm1 : ((max L₁ (max L₂ L₃) : ℕ) : ℝ) ≤ (n : ℝ) ^ max β τ₃ := by
        rw [Nat.cast_max, Nat.cast_max]
        exact max_le (hL₁_le.trans (Real.rpow_le_rpow_of_exponent_le h1n (le_max_left _ _)))
          (max_le (hL₂_le.trans (Real.rpow_le_rpow_of_exponent_le h1n (le_max_left _ _)))
            (hL₃_le.trans (Real.rpow_le_rpow_of_exponent_le h1n (le_max_right _ _))))
      have hm := mul_le_mul hm1 hF_le (by positivity) (by positivity)
      rwa [← Real.rpow_add hn_pos] at hm
    have hle : ((max L₁ (max L₂ L₃) : ℕ) : ℝ) * (F : ℝ) ≤ ((V₁ * p₂_min : ℕ) : ℝ) * (F : ℝ) := by
      linarith
    exact_mod_cast le_of_mul_le_mul_right hle hF_pos
  obtain ⟨hsh_val, hM1_bd⟩ := branch_M1_collinear_classification (p₂_min := p₂_min) (cOf := cOf)
    hL₁ hL₂ hL₃ hV2 (Nat.succ_pos _) (Nat.succ_pos _) hL3_1_nat hL3_3_nat hmax_2_nat
    hP₁_pr hP₂_pr hP₃_pr hP₁_min hP₂_min hP₃_min hP₂_nd1 hP₂_nd2 hdisj13 hB_val
    (fun m hm0 hmH ↦ hcap₁ m hm0 (by omega)) (fun m hm0 hmH ↦ hcap₂ m hm0 (by omega))
    (fun m hm0 hmH ↦ hcap₃ m hm0 (by omega)) hno_ker hM_sub hM_sol hM_col
  set Q₁₃ := V₁ * p₁_min * p₃_min; set Q₁ := V₁ * p₁_min; set Q₃ := V₁ * p₃_min
  set D_1 := (nonAxisPrimDirs (L₁ / Q₁) (L₂ / Q₁)).filter fun d ↦
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H
  set D_3 := (nonAxisPrimDirs (L₁ / Q₃) (L₂ / Q₃)).filter fun d ↦
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H
  set D_flat := (nonAxisPrimDirs A₁ A₂).filter fun d ↦
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H
  set Z_sh : Finset ℤ :=
    (Finset.Icc 1 A₃).image fun z : ℕ ↦ a₃ * (z : ℤ) - a₁ * (A₁ : ℤ) - a₂ * (A₂ : ℤ)
  set B₂_sh := Finset.range (2 * A₁ + 1) ×ˢ Finset.range (2 * A₂ + 1)
  set M₁_3D := M₁.filter fun e ↦ ∃ zu ∈ Z_sh ×ˢ B₂_sh,
    (e.1 : ℤ) ∣ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ) ∧
    (e.2.1 : ℤ) ∣ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ) ∧
    (e.2.2 : ℤ) ∣ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ)
  have hM3D_ge : M₁.card ≤ 2 * M₁_3D.card := by
    by_contra hlt; push Not at hlt
    have h4terms : M₁.card ≤ 2 * (2 * (L₁ / Q₁₃) * (L₂ / Q₁₃) * (P₁.card * D₂ * P₃.card) +
        P₁.card * D₃ * (∑ d ∈ D_1, (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card) +
        P₃.card * D₁ * (∑ d ∈ D_3, (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card) +
        (∑ d ∈ D_flat,
          (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
          (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
          (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card)) := by omega
    obtain ⟨hAB_fl, hT1, hT2, hT3⟩ := m1_T1_T2_T3_AB_bounds hθ₁_pos hθ₂_pos hθ₃_pos hn hF1 hF_le
      hV1_gt hL12F_le hP₂_sub hP₂_nd1 hP₁_le hP₂_le hP₃_le hD₁_le hD₂_le hD₃_le
    have hT4 := hfl_n A₁ A₂ D₁ D₂ D₃ a₁ a₂ P₁ P₂ P₃ D_flat hP₁_sub hP₂_sub hP₃_sub
      hP₁_le hP₂_le hP₃_le hP₁_nd hP₂_nd1 hP₃_nd hD₂_le hl1 hl2 hl3 hAB_fl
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
      (fun d hd ↦ by
        have heq : (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) =
            P₃.filter fun p ↦ p ∣ (a₁ * d.1 + a₂ * d.2).natAbs := by
          ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
        rw [heq]
        exact hcap₃ _ (Finset.mem_filter.mp hd).2.1
          (by have := (Finset.mem_filter.mp hd).2.2; omega))
    have hM_r : (M₁.card : ℝ) ≤ 2 * (32 * (n : ℝ) ^ (X_fl - θ₁ - θ₃ + α) * (3 / θ₂) +
        (3 / θ₃) * (2 * (n : ℝ) ^ (θ₁ + θ₂ + α) + 64 * (n : ℝ) ^ (X_fl - θ₁ + α)) +
        (3 / θ₁) * (2 * (n : ℝ) ^ (θ₃ + θ₂ + α) + 64 * (n : ℝ) ^ (X_fl - θ₃ + α)) +
        (n : ℝ) ^ (θ₁ + θ₂ + θ₃ - δ_fl)) := by
      have h4r : (M₁.card : ℝ) ≤ _ := (Nat.cast_le (α := ℝ)).mpr h4terms
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_add, Nat.cast_add] at h4r
      exact h4r.trans (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4.le) (by norm_num))
    have hK4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hl4 (T_max₄ + 1)
    have hP123_ge : ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
        ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)) *
        ((1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ)) ≤
        (P₁.card : ℝ) * (P₂.card : ℝ) * (P₃.card : ℝ) :=
      mul_le_mul (mul_le_mul hP₁_ge hP₂_ge (by positivity) (Nat.cast_nonneg _)) hP₃_ge
        (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hlb_r : (P₁.card : ℝ) * (P₂.card : ℝ) * (P₃.card : ℝ) ≤
        16 * ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ^ (T_max₄ + 1) * (M₁.card : ℝ) := by
      exact_mod_cast hM_lb
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hK4 (by norm_num : (0 : ℝ) ≤ 16)) hM_r
      (Nat.cast_nonneg _) (by positivity)
    have hfin : 16 * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + 1) *
        (2 * (32 * (n : ℝ) ^ (X_fl - θ₁ - θ₃ + α) * (3 / θ₂) +
          (3 / θ₃) * (2 * (n : ℝ) ^ (θ₁ + θ₂ + α) + 64 * (n : ℝ) ^ (X_fl - θ₁ + α)) +
          (3 / θ₁) * (2 * (n : ℝ) ^ (θ₃ + θ₂ + α) + 64 * (n : ℝ) ^ (X_fl - θ₃ + α)) +
          (n : ℝ) ^ (θ₁ + θ₂ + θ₃ - δ_fl))) =
        (32 * (n : ℝ) ^ (X_fl - θ₁ - θ₃ + α) * (3 / θ₂) +
          (3 / θ₃) * (2 * (n : ℝ) ^ (θ₁ + θ₂ + α) + 64 * (n : ℝ) ^ (X_fl - θ₁ + α)) +
          (3 / θ₁) * (2 * (n : ℝ) ^ (θ₃ + θ₂ + α) + 64 * (n : ℝ) ^ (X_fl - θ₃ + α)) +
          (n : ℝ) ^ (θ₁ + θ₂ + θ₃ - δ_fl)) *
          (32 * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + 1)) := by ring
    exact not_lt_of_ge (hP123_ge.trans (hlb_r.trans (hprod.trans_eq hfin))) hSum_n
  have hM3D_lb : P₁.card * P₂.card * P₃.card ≤
      64 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * M₁_3D.card := by
    calc P₁.card * P₂.card * P₃.card
        ≤ 16 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * M₁.card := hM_lb
      _ ≤ 16 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * (2 * M₁_3D.card) :=
          Nat.mul_le_mul_left _ hM3D_ge
      _ = 32 * ((Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * M₁_3D.card) := by ring
      _ ≤ 64 * ((Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * M₁_3D.card) :=
          Nat.mul_le_mul_right _ (by decide)
      _ = 64 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * M₁_3D.card := by ring
  by_cases hdeg_side : A₁ = 0 ∨ A₂ = 0 ∨ A₃ = 0
  · exact close_M1_degenerate_side hθ₁_pos hθ₂_pos hθ₃_pos hn hL₁ hL₂ hL₁_le hL₂_le hL₃_le
      hP₁_ge hP₂_ge hP₃_ge hcap₁ hcap₂ hcap₃ hD₁_le hD₂_le hD₃_le hl4 hTriv_n hdeg_side hsh_val
      ((Finset.filter_subset _ _).trans hM_sub) (fun e he ↦ (Finset.mem_filter.mp he).2) hM3D_lb
  · push Not at hdeg_side
    exact h3D_n L₁ L₂ L₃ F H D₁ D₂ D₃ D₄ V a₁ a₂ a₃ P₁ P₂ P₃ M₁_3D
      (Nat.pos_of_ne_zero hdeg_side.1) (Nat.pos_of_ne_zero hdeg_side.2.1)
      (Nat.pos_of_ne_zero hdeg_side.2.2) hV2 hF1 hF_le hV1_gt hL₁_le hL₂_le hL₃_le hL123F_le
      hP₁_sub hP₂_sub hP₃_sub hdisj12 hP₁_nd hP₂_nd1 hP₃_nd
      hP₁_ge hP₁_le hP₂_ge hP₂_le hP₃_ge hP₃_le hsh_val hcap₁ hcap₂ hcap₃
      hD₁_le hD₂_le hD₃_le hl1 hl2 hl3 hl4 hno_ker
      ((Finset.filter_subset _ _).trans hM_sub)
      (fun e he ↦ (Finset.mem_filter.mp he).2) hM3D_lb

end Papers.rank2_umans_wang_refutation

end
