module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import PaperLib.Combinatorics.Additive.GeneralizedArithmeticProgression
public import Papers.rank2_umans_wang_refutation.Rank2UmansWangRefutation
public import Papers.rank2_umans_wang_refutation.Rank3PlaneGeometry
public import Papers.rank2_umans_wang_refutation.Rank3SlicedFourBandCore
public import Papers.rank2_umans_wang_refutation.UnboundedRankSlicedPotential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Filter.AtTopBot.Basic

import Papers.rank2_umans_wang_refutation.Rank3BranchSetup
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional 4-Band Sliced-2D to 3D-Dual Rank-3 Refutation (`Theorem A-1`)

This flagship module upgrades the thin-box rank-3 super-Chebyshev refutation of Umans and Wang's
Strong Divisor Conjecture (`S.dim + T.dim ≤ 3`, `gapRank2FiberCount S T ≤ n ^ τ`) from PR #4's
`τ < α / 2 - (5 / 2) * α ^ 2` all the way to **`τ < (2 / 3) * α - O(α ^ 2)`** while completely
eliminating the obsolete Branch B (`C_plane`) machinery.

## Main results

* `Papers.rank2_umans_wang_refutation.ThinBoxRank3StrongDivisorConjecture`: thin-box rank-3
  specialization of Umans and Wang's Strong Divisor Conjecture (`S.dim + T.dim ≤ 3` and
  `gapRank2FiberCount S T ≤ n ^ τ`).
* `Papers.rank2_umans_wang_refutation.eventually_sliced_fourBand_floorAligned`: closed-form
  floor-aligned analytic instantiation shared with `UnboundedRankSlicedTwoThirdsRefutation`
  (`Theorem A2-1`).
* `Papers.rank2_umans_wang_refutation.rank3_fourBand_floorAligned_refutation` (**Theorem A-1,
  Floor-Aligned**): refutes `ThinBoxRank3StrongDivisorConjecture τ α β` for ALL `0 < α ≤ 1 / 13`,
  `0 ≤ τ < (2 / 3) * α - (7 / 2) * α ^ 2`, `2 * β < 1 - (9 / 10) * α`, and
  `2 * β + τ < 1 - (1 / 3) * α - (7 / 2) * α ^ 2`.
* `Papers.rank2_umans_wang_refutation.rank3_fourBand_untuned_refutation` (**Theorem A-1,
  Untuned**): refutes `ThinBoxRank3StrongDivisorConjecture τ α β` for ALL `0 < α ≤ 1 / 11`,
  `0 ≤ τ < (2 / 3) * α - 7 * α ^ 2`, `2 * β < 1 - (2 / 3) * α - (7 / 2) * α ^ 2`, and
  `2 * β + τ < 1 - (1 / 3) * α - 7 * α ^ 2`.
* Concrete super-Chebyshev rational corollaries (`2 * β > 1 - α`) at
  `(1/200, 2/625)` (`0.6400 * α`), `(1/100, 3/500)` (`0.6000 * α`), `(1/50, 11/1000)`
  (`0.5500 * α`), `(1/25, 51/2500)` (`0.5100 * α`), and `(1/12, 31/1000)` (`0.3720 * α`).
-/

public section

namespace Papers.rank2_umans_wang_refutation

open PaperLib.Nat
open scoped BigOperators

/-! ### 1. Thin-Box Rank-3 Conjecture and Monotonicity -/

/-- Thin-box rank-3 specialization of Umans and Wang's `StrongDivisorConjecture` where `S` and `T`
have combined GAP rank `S.dim + T.dim ≤ 3` and third-axis thickness
`gapRank2FiberCount S T ≤ n ^ τ`. At `τ = 0`, this strictly contains every unrestricted rank-2
strong divisor pair. -/
@[expose] def ThinBoxRank3StrongDivisorConjecture (τ α β : ℝ) : Prop :=
  ∃ o : ℕ → ℝ, (∀ n, 0 ≤ o n) ∧ Filter.Tendsto o Filter.atTop (nhds 0) ∧
    ∀ N : ℕ, ∃ n ≥ N, ∃ S T : GeneralizedAP,
      S.dim + T.dim ≤ 3 ∧
      (gapRank2FiberCount S T : ℝ) ≤ (n : ℝ) ^ τ ∧
      IsStrongDivisorPair n α β (o n) S T

/-- Every unrestricted rank-2 strong divisor conjecture witness is a `τ = 0` (and hence arbitrary
`0 ≤ τ`) witness of `ThinBoxRank3StrongDivisorConjecture`. -/
theorem thinBoxRank3StrongDivisorConjecture_of_boundedRank_two {τ α β : ℝ} (hτ : 0 ≤ τ)
    (h : BoundedRankStrongDivisorConjecture 2 α β) :
    ThinBoxRank3StrongDivisorConjecture τ α β := by
  rcases h with ⟨o, ho0, hotend, hconj⟩
  refine ⟨o, ho0, hotend, fun N ↦ ?_⟩
  obtain ⟨n, hn, S, T, hrank, hpair⟩ := hconj (max N 1)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right N 1) hn
  have hfib : gapRank2FiberCount S T = 1 :=
    gapRank2FiberCount_eq_one_of_rank2 hpair.1 hpair.2.1 hrank
  exact ⟨n, le_trans (le_max_left N 1) hn, S, T, by omega,
    by rw [hfib, Nat.cast_one]; exact Real.one_le_rpow hn1 hτ, hpair⟩

/-- Monotonicity of `ThinBoxRank3StrongDivisorConjecture` in `β`. -/
theorem thinBoxRank3StrongDivisorConjecture_mono_beta {τ α β β' : ℝ}
    (hβ : β ≤ β') (h : ThinBoxRank3StrongDivisorConjecture τ α β) :
    ThinBoxRank3StrongDivisorConjecture τ α β' := by
  rcases h with ⟨o, ho0, hotend, hconj⟩
  refine ⟨o, ho0, hotend, fun N ↦ ?_⟩
  obtain ⟨n, hn, S, T, hrank, hfib, h1, h2, h3, h4, h5, h6, h7, h8, hpS, hpT, hdiv⟩ :=
    hconj (max N 1)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right N 1) hn
  have hpow : (n : ℝ) ^ β ≤ (n : ℝ) ^ β' := Real.rpow_le_rpow_of_exponent_le hn1 hβ
  exact ⟨n, le_trans (le_max_left N 1) hn, S, T, hrank, hfib, h1, h2, h3, h4, h5, h6, h7, h8,
    hpS.trans hpow, hpT.trans hpow, hdiv⟩

/-! ### 2. Closed-Form Floor-Aligned Analytic Parameter Choice (`C = 7 / 2` on `(0, 1 / 13]`) -/

/-- **Universal Floor-Aligned Sliced 4-Band Contradiction (`0 < α ≤ 1 / 13`):**
Shared closed-form band selection (`α < θ₄ < θ₃ < θ₁ < θ₂`, `ε = dt / 10`, `dt ≤ α ^ 2 / 1000`,
with `k₃ = ⌊X_base / α⌋₊ ≥ 11`, `k₁ = ⌊X_base / u₁⌋₊ ≥ 6`) instantiating both Rank-3 Theorem A-1
(`τ_rest = 0`) and Unbounded-Rank `r ≥ 4` Theorem A2-1 (`τ_rest ≥ 0`). -/
theorem eventually_sliced_fourBand_floorAligned
    {α β τ₃ τ_rest : ℝ}
    (hα₀ : 0 < α) (hα : α ≤ 1 / 13)
    (hτ₃ : 0 ≤ τ₃) (hτr : 0 ≤ τ_rest)
    (h2β_lo : 1 - α ≤ 2 * β)
    (h2β_hi : 2 * β < 1 - (9 / 10) * α)
    (h2βτ : 2 * β + (τ₃ + τ_rest) < 1 - (1 / 3) * α - (7 / 2) * α ^ 2)
    (h2βτr : 2 * β + 2 * τ_rest < 1 - (2 / 3) * α - 3 * α ^ 2) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (Z_rest : Finset ℤ) (L₁ L₂ L₃ H : ℕ) (a₁ a₂ a₃ : ℤ),
        1 ≤ Z_rest.card → (Z_rest.card : ℝ) ≤ (n : ℝ) ^ τ_rest →
        1 ≤ L₁ → 1 ≤ L₂ → 1 ≤ L₃ →
        0 < a₁ → a₁.natAbs ≤ H → a₂ < 0 → a₂.natAbs ≤ H → a₃ ≠ 0 → a₃.natAbs ≤ H →
        (H : ℝ) ≤ Real.exp ((n : ℝ) ^ α) →
        (L₁ : ℝ) ≤ (n : ℝ) ^ β → (L₂ : ℝ) ≤ (n : ℝ) ^ β → (L₃ : ℝ) ≤ (n : ℝ) ^ τ₃ →
        ((L₁ * L₂ * L₃ * Z_rest.card : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β) →
        (∀ z ∈ Z_rest, ∀ u ∈ box3 L₁ L₂ L₃,
          0 < z + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
            z + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ≤ H) →
        (∀ i : ℕ, 1 ≤ i → i ≤ n →
          ∃ z ∈ Z_rest, ∃ u ∈ box3 L₁ L₂ L₃,
            (i : ℤ) ∣ z + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)) →
        False := by
  set τ_tot := τ₃ + τ_rest
  have hτ_hi : τ_tot < (2 / 3) * α - (7 / 2) * α ^ 2 := by
    dsimp only [τ_tot]; linarith only [h2β_lo, h2βτ]
  have hτr_hi : τ_rest < (1 / 6) * α - (3 / 2) * α ^ 2 := by linarith only [h2β_lo, h2βτr]
  have hβ_pos : 0 < β := by linarith only [h2β_lo, hα]
  obtain ⟨X_base, hX_def⟩ : ∃ x : ℝ,
      x = max (2 * β + τ_tot - (2 / 3) * α) (4 * β + τ_rest - 1 + (1 / 3) * α) := ⟨_, rfl⟩
  have hX_ge1 : 2 * β + τ_tot - (2 / 3) * α ≤ X_base := hX_def ▸ le_max_left _ _
  have hX_ge2 : 4 * β + τ_rest - 1 + (1 / 3) * α ≤ X_base := hX_def ▸ le_max_right _ _
  have hX_lo : 1 - (5 / 3) * α ≤ X_base :=
    le_trans (by dsimp only [τ_tot]; linarith only [h2β_lo, hτ₃, hτr]) hX_ge1
  have hX_hi : X_base < 1 - α - (7 / 2) * α ^ 2 := by
    rw [hX_def, max_lt_iff]
    refine ⟨by linarith only [h2βτ], ?_⟩
    have hq : (1 / 2 : ℝ) * α ^ 2 < (7 / 30 : ℝ) * α := by nlinarith only [hα₀, hα]
    linarith only [h2β_hi, h2βτr, hτr, hq]
  have hX_pos : 0 < X_base := by linarith only [hX_lo, hα]
  obtain ⟨k₃, hk₃_def⟩ : ∃ k : ℕ, k = ⌊X_base / α⌋₊ := ⟨_, rfl⟩
  have hk₃_ge11 : 11 ≤ k₃ := by
    rw [hk₃_def]; refine Nat.le_floor ?_
    rw [Nat.cast_ofNat, le_div_iff₀ hα₀]; linarith only [hX_lo, hα]
  have hk₃_pos : (0 : ℝ) < (k₃ : ℝ) := by exact_mod_cast (by omega : 0 < k₃)
  have hk₃_r11 : (11 : ℝ) ≤ (k₃ : ℝ) := by exact_mod_cast hk₃_ge11
  have hk₃_mul_le : (k₃ : ℝ) * α ≤ X_base := by
    rw [hk₃_def]; exact (le_div_iff₀ hα₀).mp (Nat.floor_le (by positivity))
  have hk₃_lt_succ : X_base < ((k₃ : ℝ) + 1) * α := by
    rw [hk₃_def]; exact (div_lt_iff₀ hα₀).mp (Nat.lt_floor_add_one _)
  have hk₃_lo : (31 / 39 : ℝ) < (k₃ : ℝ) * α := by linarith only [hk₃_lt_succ, hX_lo, hα]
  have hα_div_k₃ : α / (k₃ : ℝ) < (39 / 31 : ℝ) * α ^ 2 := by
    rw [div_lt_iff₀ hk₃_pos]
    have h1 : (39 / 31 : ℝ) * α * ((k₃ : ℝ) * α) > (39 / 31 : ℝ) * α * (31 / 39 : ℝ) :=
      mul_lt_mul_of_pos_left hk₃_lo (by positivity)
    nlinarith only [h1]
  have hXk₃_hi : X_base / (k₃ : ℝ) < (12 / 11 : ℝ) * α := by
    rw [div_lt_iff₀ hk₃_pos]
    have : ((k₃ : ℝ) + 1) * α ≤ (12 / 11 : ℝ) * α * (k₃ : ℝ) := by
      nlinarith only [hk₃_r11, hα₀]
    exact hk₃_lt_succ.trans_le this
  obtain ⟨u₁, hu₁_def⟩ : ∃ x : ℝ, x = max (α + τ_tot) (X_base / (k₃ : ℝ)) := ⟨_, rfl⟩
  have hu₁_ge1 : α + τ_tot ≤ u₁ := hu₁_def ▸ le_max_left _ _
  have hu₁_lo : α ≤ u₁ := le_trans (by dsimp only [τ_tot]; linarith only [hτ₃, hτr]) hu₁_ge1
  have hu₁_pos : 0 < u₁ := lt_of_lt_of_le hα₀ hu₁_lo
  have hu₁_hi : u₁ < (5 / 3 : ℝ) * α := by
    rw [hu₁_def, max_lt_iff]
    exact ⟨by nlinarith only [hτ_hi, hα₀], by linarith only [hXk₃_hi, hα₀]⟩
  obtain ⟨k₁, hk₁_def⟩ : ∃ k : ℕ, k = ⌊X_base / u₁⌋₊ := ⟨_, rfl⟩
  have hk₁_ge6 : 6 ≤ k₁ := by
    rw [hk₁_def]; refine Nat.le_floor ?_
    rw [Nat.cast_ofNat, le_div_iff₀ hu₁_pos]
    linarith only [hX_lo, hu₁_hi, hα]
  have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast (by omega : 0 < k₁)
  have hk₁_r6 : (6 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk₁_ge6
  have hk₁_le_k₃ : k₁ ≤ k₃ := by
    rw [hk₁_def, hk₃_def]
    exact Nat.floor_mono (div_le_div_of_nonneg_left hX_pos.le hα₀ hu₁_lo)
  have hk₁_mul_le : (k₁ : ℝ) * u₁ ≤ X_base := by
    rw [hk₁_def]; exact (le_div_iff₀ hu₁_pos).mp (Nat.floor_le (by positivity))
  have hk₁_lt_succ : X_base < ((k₁ : ℝ) + 1) * u₁ := by
    rw [hk₁_def]; exact (div_lt_iff₀ hu₁_pos).mp (Nat.lt_floor_add_one _)
  have hk₁_u₁_lo : (29 / 39 : ℝ) < (k₁ : ℝ) * u₁ := by
    linarith only [hk₁_lt_succ, hX_lo, hu₁_hi, hα]
  have hk₁_α_lo : (29 / 65 : ℝ) < (k₁ : ℝ) * α := by
    have : (k₁ : ℝ) * u₁ < (k₁ : ℝ) * ((5 / 3) * α) := mul_lt_mul_of_pos_left hu₁_hi hk₁_pos
    linarith only [this, hk₁_u₁_lo]
  have hα_div_k₁ : α / (k₁ : ℝ) < (65 / 29 : ℝ) * α ^ 2 := by
    rw [div_lt_iff₀ hk₁_pos]
    have h1 : (65 / 29 : ℝ) * α * ((k₁ : ℝ) * α) > (65 / 29 : ℝ) * α * (29 / 65 : ℝ) :=
      mul_lt_mul_of_pos_left hk₁_α_lo (by positivity)
    nlinarith only [h1]
  have hXk₁_hi : X_base / (k₁ : ℝ) < (35 / 18 : ℝ) * α := by
    rw [div_lt_iff₀ hk₁_pos]
    have h1 : ((k₁ : ℝ) + 1) * u₁ ≤ (7 / 6 : ℝ) * u₁ * (k₁ : ℝ) := by
      nlinarith only [hk₁_r6, hu₁_pos]
    have h2 : (7 / 6 : ℝ) * u₁ * (k₁ : ℝ) < (35 / 18 : ℝ) * α * (k₁ : ℝ) := by
      nlinarith only [hu₁_hi, hk₁_pos]
    exact (hk₁_lt_succ.trans_le h1).trans h2
  have hXk₃_ge_α : α ≤ X_base / (k₃ : ℝ) :=
    (le_div_iff₀ hk₃_pos).mpr (by linarith only [hk₃_mul_le])
  have hXk₁_ge_u₁ : u₁ ≤ X_base / (k₁ : ℝ) :=
    (le_div_iff₀ hk₁_pos).mpr (by linarith only [hk₁_mul_le])
  have hXk₃_le_Xk₁ : X_base / (k₃ : ℝ) ≤ X_base / (k₁ : ℝ) :=
    div_le_div_of_nonneg_left hX_pos.le hk₁_pos (by exact_mod_cast hk₁_le_k₃)
  have hgap_K : 0 < 1 - α - X_base - (α / (k₃ : ℝ) + α / (k₁ : ℝ)) := by
    have hsum_k : α / (k₃ : ℝ) + α / (k₁ : ℝ) < (7 / 2 : ℝ) * α ^ 2 := by
      have : (39 / 31 : ℝ) + 65 / 29 < 7 / 2 := by norm_num
      nlinarith only [hα_div_k₃, hα_div_k₁, this, hα₀]
    linarith only [hX_hi, hsum_k]
  have hgap_pack : 0 < 1 - (2 / 3 : ℝ) * (X_base / (k₃ : ℝ)) - (2 * β + 2 * τ_rest) := by
    have h1 : X_base / (k₃ : ℝ) < α + (39 / 31 : ℝ) * α ^ 2 := by
      have hdiv : X_base / (k₃ : ℝ) < α + α / (k₃ : ℝ) := by
        rw [← sub_pos]
        have : α + α / (k₃ : ℝ) - X_base / (k₃ : ℝ) = (((k₃ : ℝ) + 1) * α - X_base) / (k₃ : ℝ) := by
          field_simp [hk₃_pos.ne']
        rw [this]; exact div_pos (by linarith only [hk₃_lt_succ]) hk₃_pos
      linarith only [hdiv, hα_div_k₃]
    have h2 : (2 / 3 : ℝ) * (39 / 31 : ℝ) * α ^ 2 < 3 * α ^ 2 := by nlinarith only [hα₀]
    linarith only [h1, h2, h2βτr]
  obtain ⟨dt, hdt_pos, hdt_K, hdt_pack, hdt2⟩ : ∃ dt : ℝ,
      0 < dt ∧
      dt ≤ (1 - α - X_base - (α / (k₃ : ℝ) + α / (k₁ : ℝ))) / 100 ∧
      dt ≤ (1 - (2 / 3 : ℝ) * (X_base / (k₃ : ℝ)) - (2 * β + 2 * τ_rest)) / 100 ∧
      dt ≤ α ^ 2 / 1000 := by
    refine ⟨min (min (1 - α - X_base - (α / (k₃ : ℝ) + α / (k₁ : ℝ)))
        (1 - (2 / 3 : ℝ) * (X_base / (k₃ : ℝ)) - (2 * β + 2 * τ_rest)) / 100) (α ^ 2 / 1000),
      by positivity,
      (min_le_left _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)),
      (min_le_left _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)),
      min_le_right _ _⟩
  set ε := dt / 10
  set η_V := dt / 10
  set θ₄ := α + ε
  set θ₃ := X_base / (k₃ : ℝ) + dt
  set θ₁ := X_base / (k₁ : ℝ) + 2 * dt
  set θ₂ := 1 - θ₁ - θ₃ - θ₄
  have hdt_lt_α : dt < α / 10000 := by nlinarith only [hdt2, hα₀, hα]
  have hθ₃_hi : θ₃ < (12 / 11 : ℝ) * α + dt := by dsimp only [θ₃]; linarith only [hXk₃_hi]
  have hθ₁_hi : θ₁ < (35 / 18 : ℝ) * α + 2 * dt := by dsimp only [θ₁]; linarith only [hXk₁_hi]
  have hθ₂_lo : 1 - (800 / 198 : ℝ) * α - 4 * dt < θ₂ := by
    dsimp only [θ₂, θ₄, ε]; linarith only [hθ₃_hi, hθ₁_hi, hdt_pos, hα₀]
  have hDual_gen : ∀ X : ℝ, X ≤ X_base + 3 * η_V →
      X < (k₁ : ℝ) * θ₁ ∧ X < (k₃ : ℝ) * θ₃ ∧
      (((k₁ - 1) * (k₃ - 1) - 1 : ℕ) : ℝ) * X + ((k₁ + k₃ : ℕ) : ℝ) * α <
        ((k₁ * k₃ : ℕ) : ℝ) * θ₂ := by
    intro X hXle
    have hk1_t1 : (k₁ : ℝ) * θ₁ = X_base + 2 * (k₁ : ℝ) * dt := by
      dsimp only [θ₁]; field_simp [hk₁_pos.ne']
    have hk3_t3 : (k₃ : ℝ) * θ₃ = X_base + (k₃ : ℝ) * dt := by
      dsimp only [θ₃]; field_simp [hk₃_pos.ne']
    have h1 : X < (k₁ : ℝ) * θ₁ := by
      dsimp only [η_V] at hXle; rw [hk1_t1]; nlinarith only [hXle, hk₁_r6, hdt_pos]
    have h3 : X < (k₃ : ℝ) * θ₃ := by
      dsimp only [η_V] at hXle; rw [hk3_t3]; nlinarith only [hXle, hk₃_r11, hdt_pos]
    refine ⟨h1, h3, ?_⟩
    have hm_cast : (((k₁ - 1) * (k₃ - 1) - 1 : ℕ) : ℝ) =
        (k₁ : ℝ) * (k₃ : ℝ) - (k₁ : ℝ) - (k₃ : ℝ) := by
      have hnat : ((k₁ - 1) * (k₃ - 1) - 1) + (k₁ + k₃) = k₁ * k₃ := by
        have hpos : 1 ≤ (k₁ - 1) * (k₃ - 1) := Nat.mul_pos (by omega) (by omega)
        have h2 : (k₁ - 1) * (k₃ - 1) + k₁ + k₃ = k₁ * k₃ + 1 := by
          zify [show 1 ≤ k₁ by omega, show 1 ≤ k₃ by omega]; ring
        omega
      have hc : (((k₁ - 1) * (k₃ - 1) - 1 : ℕ) : ℝ) + ((k₁ : ℝ) + (k₃ : ℝ)) =
          (k₁ : ℝ) * (k₃ : ℝ) := by exact_mod_cast hnat
      linarith only [hc]
    have hK_cast : ((k₁ * k₃ : ℕ) : ℝ) = (k₁ : ℝ) * (k₃ : ℝ) := Nat.cast_mul _ _
    have hM_cast : ((k₁ + k₃ : ℕ) : ℝ) = (k₁ : ℝ) + (k₃ : ℝ) := Nat.cast_add _ _
    rw [hK_cast, hM_cast]
    have hX_mono : (((k₁ - 1) * (k₃ - 1) - 1 : ℕ) : ℝ) * X ≤
        (((k₁ - 1) * (k₃ - 1) - 1 : ℕ) : ℝ) * (X_base + 3 * η_V) :=
      mul_le_mul_of_nonneg_left hXle (Nat.cast_nonneg _)
    refine lt_of_le_of_lt (add_le_add hX_mono le_rfl) ?_
    rw [hm_cast]
    have hdiff : (k₁ : ℝ) * (k₃ : ℝ) * θ₂ -
        (((k₁ : ℝ) * (k₃ : ℝ) - (k₁ : ℝ) - (k₃ : ℝ)) * (X_base + 3 * η_V) +
          ((k₁ : ℝ) + (k₃ : ℝ)) * α) =
        (k₁ : ℝ) * (k₃ : ℝ) * (1 - α - X_base - (α / (k₃ : ℝ) + α / (k₁ : ℝ)) -
          (31 / 10 : ℝ) * dt - 3 * η_V) + ((k₁ : ℝ) + (k₃ : ℝ)) * (3 * η_V) := by
      dsimp only [θ₂, θ₁, θ₃, θ₄, ε]
      field_simp [hk₁_pos.ne', hk₃_pos.ne']; ring
    have hmain : 0 < 1 - α - X_base - (α / (k₃ : ℝ) + α / (k₁ : ℝ)) -
        (31 / 10 : ℝ) * dt - 3 * η_V := by dsimp only [η_V]; linarith only [hdt_K, hdt_pos]
    have hprod_pos : 0 < (k₁ : ℝ) * (k₃ : ℝ) * (1 - α - X_base - (α / (k₃ : ℝ) + α / (k₁ : ℝ)) -
        (31 / 10 : ℝ) * dt - 3 * η_V) := mul_pos (mul_pos hk₁_pos hk₃_pos) hmain
    have htail_nn : 0 ≤ ((k₁ : ℝ) + (k₃ : ℝ)) * (3 * η_V) := by dsimp only [η_V]; positivity
    linarith only [hdiff, hprod_pos, htail_nn]
  have hDu_all := hDual_gen (2 * β + τ₃ + τ_rest - 2 * (θ₄ / 3) + 3 * η_V) (by
    dsimp only [τ_tot] at hX_ge1; dsimp only [θ₄, ε]; linarith only [hX_ge1, hdt_pos])
  have hKer_all := hDual_gen (4 * β + τ_rest - 1 + α - 2 * (θ₄ / 3) + 3 * η_V) (by
    dsimp only [θ₄, ε]; linarith only [hX_ge2, hdt_pos])
  set X_0 := 2 * β + τ₃ + 3 * τ_rest - 4 * (θ₄ / 3) - 2 * θ₃ / 3 + 4 * η_V
  have hX0_hi : X_0 < 1 - 2 * α - (13 / 2) * α ^ 2 + 4 * η_V := by
    dsimp only [τ_tot] at h2βτ
    dsimp only [X_0, θ₄, θ₃, ε]; linarith only [h2βτ, hτr_hi, hXk₃_ge_α, hdt_pos]
  have hθ₃₄_hi : θ₃ + θ₄ < 2 * α + (39 / 31 : ℝ) * α ^ 2 + (11 / 10 : ℝ) * dt := by
    have hdiv : X_base / (k₃ : ℝ) < α + α / (k₃ : ℝ) := by
      rw [← sub_pos]
      have : α + α / (k₃ : ℝ) - X_base / (k₃ : ℝ) = (((k₃ : ℝ) + 1) * α - X_base) / (k₃ : ℝ) := by
        field_simp [hk₃_pos.ne']
      rw [this]; exact div_pos (by linarith only [hk₃_lt_succ]) hk₃_pos
    dsimp only [θ₃, θ₄, ε]; linarith only [hdiv, hα_div_k₃]
  have h1m_X0 : (5 : ℝ) * α ^ 2 < 1 - θ₃ - θ₄ - X_0 := by
    have hcoeff : (39 / 31 : ℝ) * α ^ 2 + (3 / 2 : ℝ) * dt < (3 / 2 : ℝ) * α ^ 2 := by
      nlinarith only [hdt2, hα₀]
    dsimp only [η_V] at hX0_hi; linarith only [hX0_hi, hθ₃₄_hi, hcoeff]
  have hM1_1 : X_0 < θ₁ + θ₂ := by
    have : θ₁ + θ₂ = 1 - θ₃ - θ₄ := by dsimp only [θ₂]; ring
    rw [this]; nlinarith only [h1m_X0, hα₀]
  have hM1_k : X_0 < (k₁ : ℝ) * θ₁ := by
    have hk1_t1 : (k₁ : ℝ) * θ₁ = X_base + 2 * (k₁ : ℝ) * dt := by
      dsimp only [θ₁]; field_simp [hk₁_pos.ne']
    rw [hk1_t1]
    have : X_0 < X_base := by
      dsimp only [η_V] at hX0_hi; nlinarith only [hX0_hi, hX_lo, hdt_lt_α, hα₀]
    nlinarith only [this, hk₁_pos, hdt_pos]
  have hM1_2 : ((k₁ - 1 : ℕ) : ℝ) * X_0 + α < (k₁ : ℝ) * θ₂ := by
    have hk1_m1 : ((k₁ - 1 : ℕ) : ℝ) = (k₁ : ℝ) - 1 := by
      have : ((k₁ - 1 : ℕ) : ℝ) + 1 = (k₁ : ℝ) := by exact_mod_cast (by omega : k₁ - 1 + 1 = k₁)
      linarith only [this]
    have hk1_t1 : (k₁ : ℝ) * θ₁ = X_base + 2 * (k₁ : ℝ) * dt := by
      dsimp only [θ₁]; field_simp [hk₁_pos.ne']
    set U_0 := 1 - 2 * α - (13 / 2) * α ^ 2 + 4 * η_V
    have hmono : ((k₁ - 1 : ℕ) : ℝ) * X_0 ≤ ((k₁ - 1 : ℕ) : ℝ) * U_0 :=
      mul_le_mul_of_nonneg_left hX0_hi.le (Nat.cast_nonneg _)
    have hrew_U : (k₁ : ℝ) * θ₂ - (((k₁ - 1 : ℕ) : ℝ) * U_0 + α) =
        (k₁ : ℝ) * (1 - θ₃ - θ₄ - U_0 - 2 * dt) + (U_0 - X_base - α) := by
      rw [hk1_m1]
      have hth2 : (k₁ : ℝ) * θ₂ = (k₁ : ℝ) * (1 - θ₃ - θ₄) - (k₁ : ℝ) * θ₁ := by
        dsimp only [θ₂]; ring
      rw [hth2, hk1_t1]; ring
    have hU_gap : (52 / 10 : ℝ) * α ^ 2 < 1 - θ₃ - θ₄ - U_0 - 2 * dt := by
      dsimp only [U_0, η_V]
      have hdt_a : (35 / 10 : ℝ) * dt ≤ (35 / 10000 : ℝ) * α ^ 2 := by linarith only [hdt2]
      have hnum : (39 / 31 : ℝ) + 35 / 10000 + 52 / 10 < 13 / 2 := by norm_num
      nlinarith only [hθ₃₄_hi, hdt_a, hnum, hα₀]
    have hU_mul : (52 / 10 : ℝ) * (29 / 65 : ℝ) * α <
        (k₁ : ℝ) * (1 - θ₃ - θ₄ - U_0 - 2 * dt) := by
      have h1 := mul_lt_mul_of_pos_left hU_gap hk₁_pos
      have h2 : (52 / 10 : ℝ) * (29 / 65 : ℝ) * α < (k₁ : ℝ) * ((52 / 10 : ℝ) * α ^ 2) := by
        nlinarith only [hk₁_α_lo, hα₀]
      exact h2.trans h1
    have htail : -2 * α - 3 * α ^ 2 < U_0 - X_base - α := by
      dsimp only [U_0, η_V]; linarith only [hX_hi, hdt_pos]
    have hfin : 0 < (52 / 10 : ℝ) * (29 / 65 : ℝ) * α + (-2 * α - 3 * α ^ 2) := by
      have : (52 / 10 : ℝ) * (29 / 65 : ℝ) - 2 - 3 * (1 / 13 : ℝ) > 0 := by norm_num
      nlinarith only [this, hα₀, hα]
    linarith only [hmono, hrew_U, hU_mul, htail, hfin]
  have hLine : max (τ₃ + τ_rest - θ₄ / 3 + η_V) 0 +
      max (max (2 * α + max (β + τ_rest - θ₄ / 3 + η_V) 0) (θ₁ + α))
        (max (θ₁ / 2 + θ₂) (θ₁ / 2 + max (β + τ_rest - θ₄ / 3 + η_V) 0)) < θ₁ + θ₂ := by
    have hZ_hi : max (τ₃ + τ_rest - θ₄ / 3 + η_V) 0 < (1 / 3 : ℝ) * α := by
      rw [max_lt_iff]
      dsimp only [τ_tot] at hτ_hi
      exact ⟨by dsimp only [θ₄, ε, η_V]; nlinarith only [hτ_hi, hdt2, hα₀], by positivity⟩
    have hL_hi : max (β + τ_rest - θ₄ / 3 + η_V) 0 < 1 / 2 - (1 / 2 : ℝ) * α := by
      rw [max_lt_iff]
      exact ⟨by dsimp only [θ₄, ε, η_V]; nlinarith only [h2β_hi, hτr_hi, hdt_lt_α, hα₀],
        by linarith only [hα]⟩
    have hth12 : θ₁ + θ₂ = 1 - θ₃ - θ₄ := by dsimp only [θ₂]; ring
    have hcap_lt : max (max (2 * α + max (β + τ_rest - θ₄ / 3 + η_V) 0) (θ₁ + α))
        (max (θ₁ / 2 + θ₂) (θ₁ / 2 + max (β + τ_rest - θ₄ / 3 + η_V) 0)) <
        θ₁ + θ₂ - (1 / 3 : ℝ) * α := by
      simp only [max_lt_iff]
      refine ⟨⟨by rw [hth12]; dsimp only [θ₄, ε]; linarith only [hL_hi, hθ₃_hi, hdt_lt_α, hα],
          by linarith only [hθ₂_lo, hdt_lt_α, hα]⟩,
        ⟨by dsimp only [θ₁]; linarith only [hXk₁_ge_u₁, hu₁_lo, hdt_pos, hα₀],
          by rw [hth12]; dsimp only [θ₄, ε]; linarith only [hθ₁_hi, hL_hi, hθ₃_hi, hdt_lt_α, hα]⟩⟩
    linarith only [hZ_hi, hcap_lt]
  have hStep : max (β + τ_rest - θ₄ / 3 + η_V) 0 +
      max (τ₃ + τ_rest - θ₄ / 3 + η_V) 0 < θ₁ + θ₂ + θ₃ / 3 := by
    have hZ_hi : max (τ₃ + τ_rest - θ₄ / 3 + η_V) 0 < (1 / 3 : ℝ) * α := by
      rw [max_lt_iff]
      dsimp only [τ_tot] at hτ_hi
      exact ⟨by dsimp only [θ₄, ε, η_V]; nlinarith only [hτ_hi, hdt2, hα₀], by positivity⟩
    have hL_hi : max (β + τ_rest - θ₄ / 3 + η_V) 0 < 1 / 2 := by
      rw [max_lt_iff]
      exact ⟨by dsimp only [θ₄, ε, η_V]; nlinarith only [h2β_hi, hτr_hi, hdt_lt_α, hα₀],
        by norm_num⟩
    have hth12 : θ₁ + θ₂ = 1 - θ₃ - θ₄ := by dsimp only [θ₂]; ring
    rw [hth12]; dsimp only [θ₄, ε]; linarith only [hL_hi, hZ_hi, hθ₃_hi, hdt_lt_α, hα]
  exact eventually_sliced_fourBand_contradiction (θ₁ := θ₁) (θ₂ := θ₂) (θ₃ := θ₃) (θ₄ := θ₄)
    (η_V := η_V) (k₁ := k₁) (k₃ := k₃) (k_sh := k₁)
    (by omega) (by omega) (by omega) hα₀ hτ₃ hτr hβ_pos (by dsimp only [η_V]; positivity)
    (by dsimp only [θ₄, ε]; linarith only [hdt_pos])
    (by dsimp only [θ₄, θ₃, ε]; linarith only [hXk₃_ge_α, hdt_pos])
    (by dsimp only [θ₃, θ₁]; linarith only [hXk₃_le_Xk₁, hdt_pos])
    (by linarith only [hθ₁_hi, hθ₂_lo, hdt_lt_α, hα])
    (by dsimp only [θ₂]; ring)
    (by linarith only [h2β_hi, hθ₂_lo, hdt_lt_α, hα])
    (by dsimp only [τ_tot] at hτ_hi; nlinarith only [hτ_hi, hα₀])
    (by
      dsimp only [τ_tot] at hu₁_ge1
      dsimp only [θ₁]; linarith only [hu₁_ge1, hXk₁_ge_u₁, hdt_pos])
    (by dsimp only [η_V, θ₄, ε]; linarith only [hdt_lt_α, hα₀])
    (by dsimp only [θ₄, ε, η_V]; nlinarith only [hτr_hi, hdt_lt_α, hα₀])
    (by dsimp only [θ₄, ε, η_V]; linarith only [h2β_hi, hdt_lt_α, hα₀])
    (by
      have : θ₁ + θ₂ + θ₃ = 1 - θ₄ := by dsimp only [θ₂]; ring
      rw [this]; dsimp only [τ_tot] at hτ_hi; dsimp only [θ₄, ε]
      nlinarith only [h2β_hi, hτ_hi, hτr, hdt_lt_α, hα₀, hα])
    (by dsimp only [θ₄, ε, η_V]; nlinarith only [h2β_hi, hτr_hi, hdt_lt_α, hα₀])
    (by dsimp only [τ_tot] at hτ_hi; dsimp only [θ₄, θ₃, ε, η_V]
        nlinarith only [hτ_hi, hXk₃_ge_α, hdt_pos, hα₀])
    hLine
    (by
      have : θ₁ + θ₂ + θ₃ / 3 = 1 - θ₄ - (2 / 3) * θ₃ := by dsimp only [θ₂]; ring
      rw [this]; dsimp only [θ₃, θ₄, ε, η_V]; linarith only [hdt_pack, hdt_pos])
    hStep hM1_1 hM1_2 hM1_k
    (by dsimp only [τ_tot] at hτ_hi; dsimp only [θ₄, ε, η_V]
        nlinarith only [h2β_hi, hτ_hi, hθ₂_lo, hdt_lt_α, hα₀, hα])
    (by dsimp only [τ_tot] at h2βτ; dsimp only [θ₄, θ₃, ε, η_V]
        nlinarith only [h2βτ, hXk₃_ge_α, hdt_pos, hα₀])
    hDu_all.1 hDu_all.2.1 hDu_all.2.2 hKer_all.1 hKer_all.2.1 hKer_all.2.2

/-! ### 3. Closed-Form Untuned Analytic Parameter Choice (`C = 7` on `(0, 1 / 11]`) -/

private theorem eventually_sliced_fourBand_untuned
    {α β τ : ℝ}
    (hα₀ : 0 < α) (hα : α ≤ 1 / 11) (hτ₀ : 0 ≤ τ)
    (h2β_lo : 1 - α ≤ 2 * β)
    (h2β_hi : 2 * β < 1 - (2 / 3) * α - (7 / 2) * α ^ 2)
    (h2βτ : 2 * β + τ < 1 - (1 / 3) * α - 7 * α ^ 2) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (Z_rest : Finset ℤ) (L₁ L₂ L₃ H : ℕ) (a₁ a₂ a₃ : ℤ),
        1 ≤ Z_rest.card → (Z_rest.card : ℝ) ≤ (n : ℝ) ^ (0 : ℝ) →
        1 ≤ L₁ → 1 ≤ L₂ → 1 ≤ L₃ →
        0 < a₁ → a₁.natAbs ≤ H → a₂ < 0 → a₂.natAbs ≤ H → a₃ ≠ 0 → a₃.natAbs ≤ H →
        (H : ℝ) ≤ Real.exp ((n : ℝ) ^ α) →
        (L₁ : ℝ) ≤ (n : ℝ) ^ β → (L₂ : ℝ) ≤ (n : ℝ) ^ β → (L₃ : ℝ) ≤ (n : ℝ) ^ τ →
        ((L₁ * L₂ * L₃ * Z_rest.card : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β) →
        (∀ z ∈ Z_rest, ∀ u ∈ box3 L₁ L₂ L₃,
          0 < z + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
            z + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ≤ H) →
        (∀ i : ℕ, 1 ≤ i → i ≤ n →
          ∃ z ∈ Z_rest, ∃ u ∈ box3 L₁ L₂ L₃,
            (i : ℤ) ∣ z + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)) →
        False := by
  have hτ_hi : τ < (2 / 3) * α - 7 * α ^ 2 := by linarith
  have hβ_pos : 0 < β := by linarith
  set X_base := max (2 * β + τ - (2 / 3) * α) (4 * β - 1 + (1 / 3) * α)
  have hX_lo : 1 - (5 / 3) * α ≤ X_base := le_trans (by linarith) (le_max_left _ _)
  have hX_hi : X_base < 1 - α - 7 * α ^ 2 := by
    dsimp only [X_base]; simp only [max_lt_iff]; exact ⟨by linarith, by linarith⟩
  have hX_pos : 0 < X_base := by linarith
  have hdefect : 2 * α ^ 2 + (α + τ) * (2 * α + τ) < 7 * α ^ 2 * X_base := by
    have h1 : (α + τ) * (2 * α + τ) <
        ((5 / 3) * α - 7 * α ^ 2) * ((8 / 3) * α - 7 * α ^ 2) :=
      mul_lt_mul'' (by linarith) (by linarith) (by linarith) (by linarith)
    have h2 : 2 * α ^ 2 + ((5 / 3) * α - 7 * α ^ 2) * ((8 / 3) * α - 7 * α ^ 2) <
        7 * α ^ 2 * (1 - (5 / 3) * α) := by
      have hid : 7 * α ^ 2 * (1 - (5 / 3) * α) -
          (2 * α ^ 2 + ((5 / 3) * α - 7 * α ^ 2) * ((8 / 3) * α - 7 * α ^ 2)) =
          α ^ 2 * ((5 / 9 : ℝ) + α * ((56 / 3 : ℝ) - 49 * α)) := by ring
      have hinner : 0 < (5 / 9 : ℝ) + α * ((56 / 3 : ℝ) - 49 * α) := by nlinarith only [hα₀, hα]
      have hmul : 0 < α ^ 2 * ((5 / 9 : ℝ) + α * ((56 / 3 : ℝ) - 49 * α)) := by positivity
      linarith
    have h3 : 7 * α ^ 2 * (1 - (5 / 3) * α) ≤ 7 * α ^ 2 * X_base :=
      mul_le_mul_of_nonneg_left hX_lo (by positivity)
    linarith
  set gap := min (1 - α - 7 * α ^ 2 - X_base)
    (7 * α ^ 2 - (2 * α ^ 2 + (α + τ) * (2 * α + τ)) / X_base)
  have hgap_pos : 0 < gap := lt_min (by linarith) (by
    rw [sub_pos, div_lt_iff₀ hX_pos]; exact hdefect)
  set ε := min (gap / 200) (α ^ 2 / 2000)
  have hε_pos : 0 < ε := by positivity
  have hε1 : ε ≤ gap / 200 := min_le_left _ _
  have hε2 : ε ≤ α ^ 2 / 2000 := min_le_right _ _
  have hε_gap1 : ε ≤ (1 - α - 7 * α ^ 2 - X_base) / 200 :=
    hε1.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hε_gap2 : ε ≤ (7 * α ^ 2 - (2 * α ^ 2 + (α + τ) * (2 * α + τ)) / X_base) / 200 :=
    hε1.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  have hε_lt_α : ε < α / 20000 := by nlinarith only [hε2, hα₀, hα]
  set η_V := ε / 20
  set θ₄ := α + ε / 2
  set θ₃ := α + ε
  set θ₁ := α + τ + 2 * ε
  set θ₂ := 1 - θ₁ - θ₃ - θ₄
  set X_eff := X_base + 3 * η_V
  have hXeff_pos : 0 < X_eff := by dsimp only [X_eff, η_V]; linarith only [hX_pos, hε_pos]
  have hθ₃_pos : 0 < θ₃ := by dsimp only [θ₃]; linarith only [hα₀, hε_pos]
  have hθ₁_pos : 0 < θ₁ := by dsimp only [θ₁]; linarith only [hα₀, hτ₀, hε_pos]
  have hθ₁_hi : θ₁ < (5 / 3 : ℝ) * α := by
    dsimp only [θ₁]; nlinarith only [hτ_hi, hε2, hα₀]
  set k₃ : ℕ := ⌊X_eff / θ₃⌋₊ + 1
  set k₁ : ℕ := ⌊X_eff / θ₁⌋₊ + 1
  have hk₃_ge9 : 9 ≤ k₃ := by
    have hfl : 8 ≤ ⌊X_eff / θ₃⌋₊ := by
      refine Nat.le_floor ?_
      rw [Nat.cast_ofNat, le_div_iff₀ hθ₃_pos]
      dsimp only [X_eff, θ₃, η_V]; linarith only [hX_lo, hα, hε_lt_α, hε_pos]
    omega
  have hk₁_ge6 : 6 ≤ k₁ := by
    have hfl : 5 ≤ ⌊X_eff / θ₁⌋₊ := by
      refine Nat.le_floor ?_
      rw [Nat.cast_ofNat, le_div_iff₀ hθ₁_pos]
      dsimp only [X_eff, η_V]; linarith only [hX_lo, hθ₁_hi, hα, hε_pos]
    omega
  have hk₃_pos : (0 : ℝ) < (k₃ : ℝ) := by exact_mod_cast (by omega : 0 < k₃)
  have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast (by omega : 0 < k₁)
  have hk₃_gt : X_eff < (k₃ : ℝ) * θ₃ := by
    have := (div_lt_iff₀ hθ₃_pos).mp (Nat.lt_floor_add_one (X_eff / θ₃))
    push_cast [k₃]; exact this
  have hk₃_le : (k₃ : ℝ) * θ₃ ≤ X_eff + θ₃ := by
    have h1 := (le_div_iff₀ hθ₃_pos).mp (Nat.floor_le (show 0 ≤ X_eff / θ₃ by positivity))
    push_cast [k₃]; linarith only [h1]
  have hk₁_gt : X_eff < (k₁ : ℝ) * θ₁ := by
    have := (div_lt_iff₀ hθ₁_pos).mp (Nat.lt_floor_add_one (X_eff / θ₁))
    push_cast [k₁]; exact this
  have hk₁_le : (k₁ : ℝ) * θ₁ ≤ X_eff + θ₁ := by
    have h1 := (le_div_iff₀ hθ₁_pos).mp (Nat.floor_le (show 0 ≤ X_eff / θ₁ by positivity))
    push_cast [k₁]; linarith only [h1]
  have h1_div_k₃ : 1 / (k₃ : ℝ) < θ₃ / X_base := by
    rw [div_lt_div_iff₀ hk₃_pos hX_pos, one_mul]
    have : X_base < X_eff := by dsimp only [X_eff, η_V]; linarith only [hε_pos]
    exact this.trans (by linarith only [hk₃_gt])
  have h1_div_k₁ : 1 / (k₁ : ℝ) < θ₁ / X_base := by
    rw [div_lt_div_iff₀ hk₁_pos hX_pos, one_mul]
    have : X_base < X_eff := by dsimp only [X_eff, η_V]; linarith only [hε_pos]
    exact this.trans (by linarith only [hk₁_gt])
  have hDual_gen : ∀ X : ℝ, X ≤ X_eff →
      X < (k₁ : ℝ) * θ₁ ∧ X < (k₃ : ℝ) * θ₃ ∧
      (((k₁ - 1) * (k₃ - 1) - 1 : ℕ) : ℝ) * X + ((k₁ + k₃ : ℕ) : ℝ) * α <
        ((k₁ * k₃ : ℕ) : ℝ) * θ₂ := by
    intro X hXle
    refine ⟨lt_of_le_of_lt hXle hk₁_gt, lt_of_le_of_lt hXle hk₃_gt, ?_⟩
    have hm_cast : (((k₁ - 1) * (k₃ - 1) - 1 : ℕ) : ℝ) =
        (k₁ : ℝ) * (k₃ : ℝ) - (k₁ : ℝ) - (k₃ : ℝ) := by
      have hnat : ((k₁ - 1) * (k₃ - 1) - 1) + (k₁ + k₃) = k₁ * k₃ := by
        have hpos : 1 ≤ (k₁ - 1) * (k₃ - 1) := Nat.mul_pos (by omega) (by omega)
        have h2 : (k₁ - 1) * (k₃ - 1) + k₁ + k₃ = k₁ * k₃ + 1 := by
          zify [show 1 ≤ k₁ by omega, show 1 ≤ k₃ by omega]; ring
        omega
      have hc : (((k₁ - 1) * (k₃ - 1) - 1 : ℕ) : ℝ) + ((k₁ : ℝ) + (k₃ : ℝ)) =
          (k₁ : ℝ) * (k₃ : ℝ) := by exact_mod_cast hnat
      linarith only [hc]
    have hK_cast : ((k₁ * k₃ : ℕ) : ℝ) = (k₁ : ℝ) * (k₃ : ℝ) := Nat.cast_mul _ _
    have hM_cast : ((k₁ + k₃ : ℕ) : ℝ) = (k₁ : ℝ) + (k₃ : ℝ) := Nat.cast_add _ _
    rw [hK_cast, hM_cast]
    have hX_mono : (((k₁ - 1) * (k₃ - 1) - 1 : ℕ) : ℝ) * X ≤
        (((k₁ - 1) * (k₃ - 1) - 1 : ℕ) : ℝ) * X_eff :=
      mul_le_mul_of_nonneg_left hXle (Nat.cast_nonneg _)
    refine lt_of_le_of_lt (add_le_add hX_mono le_rfl) ?_
    rw [hm_cast]
    -- Show θ₂ - X_eff + (X_eff - α)/k₃ + (X_eff - α)/k₁ > 0, then multiply by k₁ * k₃.
    have ht3_sub : θ₃ - X_eff / (k₃ : ℝ) ≤ θ₃ / (k₃ : ℝ) := by
      have h1 : (k₃ : ℝ) * (θ₃ - X_eff / (k₃ : ℝ)) ≤ θ₃ := by
        have hrew : (k₃ : ℝ) * (θ₃ - X_eff / (k₃ : ℝ)) = (k₃ : ℝ) * θ₃ - X_eff := by
          field_simp [hk₃_pos.ne']
        linarith only [hrew, hk₃_le]
      exact (le_div_iff₀ hk₃_pos).mpr (by linarith only [h1])
    have ht1_sub : θ₁ - X_eff / (k₁ : ℝ) ≤ θ₁ / (k₁ : ℝ) := by
      have h1 : (k₁ : ℝ) * (θ₁ - X_eff / (k₁ : ℝ)) ≤ θ₁ := by
        have hrew : (k₁ : ℝ) * (θ₁ - X_eff / (k₁ : ℝ)) = (k₁ : ℝ) * θ₁ - X_eff := by
          field_simp [hk₁_pos.ne']
        linarith only [hrew, hk₁_le]
      exact (le_div_iff₀ hk₁_pos).mpr (by linarith only [h1])
    have hb3 : (θ₃ + α) / (k₃ : ℝ) < θ₃ * (θ₃ + α) / X_base := by
      have h1 := mul_lt_mul_of_pos_left h1_div_k₃ (show 0 < θ₃ + α by linarith only [hθ₃_pos, hα₀])
      rwa [show (θ₃ + α) * (1 / (k₃ : ℝ)) = (θ₃ + α) / (k₃ : ℝ) by ring,
        show (θ₃ + α) * (θ₃ / X_base) = θ₃ * (θ₃ + α) / X_base by ring] at h1
    have hb1 : (θ₁ + α) / (k₁ : ℝ) < θ₁ * (θ₁ + α) / X_base := by
      have h1 := mul_lt_mul_of_pos_left h1_div_k₁ (show 0 < θ₁ + α by linarith only [hθ₁_pos, hα₀])
      rwa [show (θ₁ + α) * (1 / (k₁ : ℝ)) = (θ₁ + α) / (k₁ : ℝ) by ring,
        show (θ₁ + α) * (θ₁ / X_base) = θ₁ * (θ₁ + α) / X_base by ring] at h1
    have hnum_diff : (θ₃ * (θ₃ + α) + θ₁ * (θ₁ + α)) -
        (2 * α ^ 2 + (α + τ) * (2 * α + τ)) < 13 * ε := by
      have hid : (θ₃ * (θ₃ + α) + θ₁ * (θ₁ + α)) - (2 * α ^ 2 + (α + τ) * (2 * α + τ)) =
          (9 * α + 4 * τ) * ε + 5 * ε ^ 2 := by dsimp only [θ₃, θ₁]; ring
      rw [hid]
      have h1 : 9 * α + 4 * τ < 12 * α := by nlinarith only [hτ_hi, hα₀]
      have h2 : 5 * ε ^ 2 < 1 * ε := by nlinarith only [hε_pos, hε_lt_α, hα]
      nlinarith only [h1, h2, hε_pos, hα₀, hα]
    have hdiv_diff : (θ₃ * (θ₃ + α) + θ₁ * (θ₁ + α)) / X_base -
        (2 * α ^ 2 + (α + τ) * (2 * α + τ)) / X_base < 26 * ε := by
      rw [← sub_div, div_lt_iff₀ hX_pos]
      have hXh : (1 / 2 : ℝ) < X_base := by linarith only [hX_lo, hα]
      nlinarith only [hnum_diff, hXh, hε_pos]
    have hmargin : 0 < θ₂ - X_eff + (X_eff - α) / (k₃ : ℝ) + (X_eff - α) / (k₁ : ℝ) := by
      have hrew : θ₂ - X_eff + (X_eff - α) / (k₃ : ℝ) + (X_eff - α) / (k₁ : ℝ) =
          (1 - α - X_base - 3 * η_V - ε / 2) -
            ((θ₃ - X_eff / (k₃ : ℝ)) + α / (k₃ : ℝ) +
              (θ₁ - X_eff / (k₁ : ℝ)) + α / (k₁ : ℝ)) := by
        dsimp only [θ₂, θ₄, X_eff]; ring
      rw [hrew]
      have hsum_bd : (θ₃ - X_eff / (k₃ : ℝ)) + α / (k₃ : ℝ) +
          (θ₁ - X_eff / (k₁ : ℝ)) + α / (k₁ : ℝ) <
          (2 * α ^ 2 + (α + τ) * (2 * α + τ)) / X_base + 26 * ε := by
        have h3 : (θ₃ - X_eff / (k₃ : ℝ)) + α / (k₃ : ℝ) ≤ (θ₃ + α) / (k₃ : ℝ) := by
          rw [add_div θ₃ α (k₃ : ℝ)]; linarith only [ht3_sub]
        have h1 : (θ₁ - X_eff / (k₁ : ℝ)) + α / (k₁ : ℝ) ≤ (θ₁ + α) / (k₁ : ℝ) := by
          rw [add_div θ₁ α (k₁ : ℝ)]; linarith only [ht1_sub]
        have hadd : (θ₃ * (θ₃ + α) + θ₁ * (θ₁ + α)) / X_base =
            θ₃ * (θ₃ + α) / X_base + θ₁ * (θ₁ + α) / X_base := add_div _ _ _
        linarith only [h3, h1, hb3, hb1, hadd, hdiv_diff]
      dsimp only [η_V]; linarith only [hsum_bd, hε_gap1, hε_gap2, hε_pos]
    have hmul_pos := mul_pos (mul_pos hk₁_pos hk₃_pos) hmargin
    have hid : (k₁ : ℝ) * (k₃ : ℝ) *
        (θ₂ - X_eff + (X_eff - α) / (k₃ : ℝ) + (X_eff - α) / (k₁ : ℝ)) =
        (k₁ : ℝ) * (k₃ : ℝ) * θ₂ -
          (((k₁ : ℝ) * (k₃ : ℝ) - (k₁ : ℝ) - (k₃ : ℝ)) * X_eff + ((k₁ : ℝ) + (k₃ : ℝ)) * α) := by
      field_simp [hk₁_pos.ne', hk₃_pos.ne']; ring
    linarith only [hmul_pos, hid]
  have hDu_all := hDual_gen (2 * β + τ + 0 - 2 * (θ₄ / 3) + 3 * η_V) (by
    have hle : 2 * β + τ - (2 / 3) * α ≤ X_base := le_max_left _ _
    dsimp only [X_eff, θ₄]; linarith only [hle, hε_pos])
  have hKer_all := hDual_gen (4 * β + 0 - 1 + α - 2 * (θ₄ / 3) + 3 * η_V) (by
    have hle : 4 * β - 1 + (1 / 3) * α ≤ X_base := le_max_right _ _
    dsimp only [X_eff, θ₄]; linarith only [hle, hε_pos])
  set X_0 := 2 * β + τ + 3 * (0 : ℝ) - 4 * (θ₄ / 3) - 2 * θ₃ / 3 + 4 * η_V
  have hX0_hi : X_0 < 1 - (7 / 3) * α - 7 * α ^ 2 + 4 * η_V := by
    dsimp only [X_0, θ₄, θ₃]; linarith only [h2βτ, hε_pos]
  have hM1_1 : X_0 < θ₁ + θ₂ := by
    have : θ₁ + θ₂ = 1 - θ₃ - θ₄ := by dsimp only [θ₂]; ring
    dsimp only [η_V] at hX0_hi
    rw [this]; dsimp only [θ₃, θ₄]; nlinarith only [hX0_hi, hε_lt_α, hα₀]
  have hM1_k : X_0 < (k₁ : ℝ) * θ₁ := by
    have h1 : X_0 < X_eff := by
      dsimp only [η_V] at hX0_hi
      dsimp only [X_eff, η_V]; nlinarith only [hX0_hi, hX_lo, hε_lt_α, hα₀]
    exact h1.trans hk₁_gt
  have hM1_2 : ((k₁ - 1 : ℕ) : ℝ) * X_0 + α < (k₁ : ℝ) * θ₂ := by
    have hk1_m1 : ((k₁ - 1 : ℕ) : ℝ) = (k₁ : ℝ) - 1 := by
      have : ((k₁ - 1 : ℕ) : ℝ) + 1 = (k₁ : ℝ) := by exact_mod_cast (by omega : k₁ - 1 + 1 = k₁)
      linarith only [this]
    set U_0 := 1 - (7 / 3) * α - 7 * α ^ 2 + 4 * η_V
    have hmono : ((k₁ - 1 : ℕ) : ℝ) * X_0 ≤ ((k₁ - 1 : ℕ) : ℝ) * U_0 :=
      mul_le_mul_of_nonneg_left hX0_hi.le (Nat.cast_nonneg _)
    have hrew_U : (k₁ : ℝ) * θ₂ - (((k₁ - 1 : ℕ) : ℝ) * U_0 + α) =
        (k₁ : ℝ) * (1 - θ₃ - θ₄ - U_0) + U_0 - (k₁ : ℝ) * θ₁ - α := by
      rw [hk1_m1]
      have hth2 : (k₁ : ℝ) * θ₂ = (k₁ : ℝ) * (1 - θ₃ - θ₄) - (k₁ : ℝ) * θ₁ := by
        dsimp only [θ₂]; ring
      rw [hth2]; ring
    have hk1_α : 3 / 5 - α < (k₁ : ℝ) * α := by
      have h1 : (k₁ : ℝ) * θ₁ < (k₁ : ℝ) * ((5 / 3) * α) := mul_lt_mul_of_pos_left hθ₁_hi hk₁_pos
      have h2 : 1 - (5 / 3) * α < (k₁ : ℝ) * θ₁ := by
        dsimp only [X_eff, η_V] at hk₁_gt; linarith only [hk₁_gt, hX_lo, hε_pos]
      linarith only [h1, h2]
    have hgap_U : (1 / 3 : ℝ) * α + 7 * α ^ 2 - 2 * ε < 1 - θ₃ - θ₄ - U_0 := by
      dsimp only [θ₃, θ₄, U_0, η_V]; linarith only [hε_pos]
    have hprod_U : (3 / 5 - α) * ((1 / 3 : ℝ) + 7 * α - 1 / 10000) <
        (k₁ : ℝ) * (1 - θ₃ - θ₄ - U_0) := by
      have h1 : (1 / 3 + 7 * α - 1 / 10000) * α < 1 - θ₃ - θ₄ - U_0 := by
        nlinarith only [hgap_U, hε_lt_α, hα₀]
      have h2 := mul_lt_mul_of_pos_left h1 hk₁_pos
      have h3 : (3 / 5 - α) * ((1 / 3 : ℝ) + 7 * α - 1 / 10000) <
          (k₁ : ℝ) * ((1 / 3 + 7 * α - 1 / 10000) * α) := by
        have hpos : 0 < (1 / 3 : ℝ) + 7 * α - 1 / 10000 := by linarith only [hα₀]
        nlinarith only [hk1_α, hpos]
      exact h3.trans h2
    have htail : X_eff + θ₁ + α - U_0 < 4 * α + 1 / 1000 := by
      dsimp only [X_eff, U_0, η_V]
      linarith only [hX_hi, hθ₁_hi, hε_pos]
    have hfin : 0 < (3 / 5 - α) * ((1 / 3 : ℝ) + 7 * α - 1 / 10000) - (4 * α + 1 / 1000) := by
      nlinarith only [hα₀, hα]
    linarith only [hmono, hrew_U, hk₁_le, hprod_U, htail, hfin]
  have hθ₂_lo : 1 - (11 / 3 : ℝ) * α - 4 * ε < θ₂ := by
    dsimp only [θ₂, θ₃, θ₄]; linarith only [hθ₁_hi, hε_pos]
  have hLine : max (τ + 0 - θ₄ / 3 + η_V) 0 +
      max (max (2 * α + max (β + 0 - θ₄ / 3 + η_V) 0) (θ₁ + α))
        (max (θ₁ / 2 + θ₂) (θ₁ / 2 + max (β + 0 - θ₄ / 3 + η_V) 0)) < θ₁ + θ₂ := by
    have hZ_hi : max (τ + 0 - θ₄ / 3 + η_V) 0 < (1 / 3 : ℝ) * α := by
      rw [max_lt_iff]
      exact ⟨by dsimp only [θ₄, η_V]; nlinarith only [hτ_hi, hε_pos, hα₀], by positivity⟩
    have hL_hi : max (β + 0 - θ₄ / 3 + η_V) 0 < 1 / 2 - (1 / 2 : ℝ) * α := by
      rw [max_lt_iff]
      exact ⟨by dsimp only [θ₄, η_V]; nlinarith only [h2β_hi, hε_pos, hα₀], by linarith only [hα]⟩
    have hth12 : θ₁ + θ₂ = 1 - θ₃ - θ₄ := by dsimp only [θ₂]; ring
    have hcap_lt : max (max (2 * α + max (β + 0 - θ₄ / 3 + η_V) 0) (θ₁ + α))
        (max (θ₁ / 2 + θ₂) (θ₁ / 2 + max (β + 0 - θ₄ / 3 + η_V) 0)) <
        θ₁ + θ₂ - (1 / 3 : ℝ) * α := by
      simp only [max_lt_iff]
      refine ⟨⟨by rw [hth12]; dsimp only [θ₃, θ₄]; linarith only [hL_hi, hε_lt_α, hα],
          by linarith only [hθ₂_lo, hε_lt_α, hα]⟩,
        ⟨by dsimp only [θ₁]; linarith only [hτ₀, hε_pos, hα₀],
          by rw [hth12]; dsimp only [θ₃, θ₄]; linarith only [hθ₁_hi, hL_hi, hε_lt_α, hα]⟩⟩
    linarith only [hZ_hi, hcap_lt]
  have hStep : max (β + 0 - θ₄ / 3 + η_V) 0 +
      max (τ + 0 - θ₄ / 3 + η_V) 0 < θ₁ + θ₂ + θ₃ / 3 := by
    have hZ_hi : max (τ + 0 - θ₄ / 3 + η_V) 0 < (1 / 3 : ℝ) * α := by
      rw [max_lt_iff]
      exact ⟨by dsimp only [θ₄, η_V]; nlinarith only [hτ_hi, hε_pos, hα₀], by positivity⟩
    have hL_hi : max (β + 0 - θ₄ / 3 + η_V) 0 < 1 / 2 := by
      rw [max_lt_iff]
      exact ⟨by dsimp only [θ₄, η_V]; nlinarith only [h2β_hi, hε_pos, hα₀], by norm_num⟩
    have hth12 : θ₁ + θ₂ = 1 - θ₃ - θ₄ := by dsimp only [θ₂]; ring
    rw [hth12]; dsimp only [θ₃, θ₄]; linarith only [hL_hi, hZ_hi, hε_lt_α, hα]
  exact eventually_sliced_fourBand_contradiction (θ₁ := θ₁) (θ₂ := θ₂) (θ₃ := θ₃) (θ₄ := θ₄)
    (η_V := η_V) (k₁ := k₁) (k₃ := k₃) (k_sh := k₁)
    (by omega) (by omega) (by omega) hα₀ hτ₀ le_rfl hβ_pos (by dsimp only [η_V]; positivity)
    (by dsimp only [θ₄]; linarith only [hε_pos])
    (by dsimp only [θ₄, θ₃]; linarith only [hε_pos])
    (by dsimp only [θ₃, θ₁]; linarith only [hτ₀, hε_pos])
    (by linarith only [hθ₁_hi, hθ₂_lo, hε_lt_α, hα])
    (by dsimp only [θ₂]; ring)
    (by nlinarith only [h2β_hi, hθ₂_lo, hε_lt_α, hα₀, hα])
    (by nlinarith only [hτ_hi, hα₀])
    (by dsimp only [θ₁]; linarith only [hε_pos])
    (by dsimp only [η_V, θ₄]; linarith only [hα₀, hε_pos])
    (by dsimp only [θ₄, η_V]; linarith only [hα₀, hε_pos])
    (by dsimp only [θ₄, η_V]; nlinarith only [h2β_hi, hε2, hα₀])
    (by
      have : θ₁ + θ₂ + θ₃ = 1 - θ₄ := by dsimp only [θ₂]; ring
      rw [this]; dsimp only [θ₄]
      nlinarith only [h2β_hi, hτ_hi, hε_lt_α, hα₀, hα])
    (by dsimp only [θ₄, η_V]; nlinarith only [h2β_hi, hε_pos, hα₀])
    (by dsimp only [θ₄, θ₃, η_V]; nlinarith only [hτ_hi, hε_pos, hα₀])
    hLine
    (by
      have : θ₁ + θ₂ + θ₃ / 3 = 1 - θ₄ - (2 / 3) * θ₃ := by dsimp only [θ₂]; ring
      rw [this]; dsimp only [θ₃, θ₄, η_V]; nlinarith only [h2β_hi, hε2, hα₀])
    hStep hM1_1 hM1_2 hM1_k
    (by dsimp only [θ₄, η_V]; nlinarith only [h2β_hi, hτ_hi, hθ₂_lo, hε_lt_α, hα₀, hα])
    (by dsimp only [θ₄, θ₃, η_V]; nlinarith only [h2βτ, hε_pos, hα₀])
    hDu_all.1 hDu_all.2.1 hDu_all.2.2 hKer_all.1 hKer_all.2.1 hKer_all.2.2

/-! ### 4. Bridge from `ThinBoxRank3StrongDivisorConjecture` to `Z_rest = {c}` -/

private theorem not_thinBoxRank3_of_eventually_sliced {τ α β : ℝ}
    (hev : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (Z_rest : Finset ℤ) (L₁ L₂ L₃ H : ℕ) (a₁ a₂ a₃ : ℤ),
        1 ≤ Z_rest.card → (Z_rest.card : ℝ) ≤ (n : ℝ) ^ (0 : ℝ) →
        1 ≤ L₁ → 1 ≤ L₂ → 1 ≤ L₃ →
        0 < a₁ → a₁.natAbs ≤ H → a₂ < 0 → a₂.natAbs ≤ H → a₃ ≠ 0 → a₃.natAbs ≤ H →
        (H : ℝ) ≤ Real.exp ((n : ℝ) ^ α) →
        (L₁ : ℝ) ≤ (n : ℝ) ^ β → (L₂ : ℝ) ≤ (n : ℝ) ^ β → (L₃ : ℝ) ≤ (n : ℝ) ^ τ →
        ((L₁ * L₂ * L₃ * Z_rest.card : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β) →
        (∀ z ∈ Z_rest, ∀ u ∈ box3 L₁ L₂ L₃,
          0 < z + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
            z + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ≤ H) →
        (∀ i : ℕ, 1 ≤ i → i ≤ n →
          ∃ z ∈ Z_rest, ∃ u ∈ box3 L₁ L₂ L₃,
            (i : ℤ) ∣ z + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)) →
        False) :
    ¬ ThinBoxRank3StrongDivisorConjecture τ α β := by
  intro ⟨_, _, _, hconj⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev.and (Filter.eventually_ge_atTop (1 : ℕ)))
  obtain ⟨n, hnN, S, T, hrank, hfib, hpair⟩ := hconj N
  obtain ⟨hcontra, hn1⟩ := hN n hnN
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set H := ⌊Real.exp ((n : ℝ) ^ α)⌋₊
  have hH_exp : (H : ℝ) ≤ Real.exp ((n : ℝ) ^ α) := Nat.floor_le (Real.exp_nonneg _)
  obtain ⟨L₁, L₂, L₃, c, a₁, a₂, a₃, hL₁, hL₂, hL₃, hL1S, hL2T, hL3fib, hLprod,
    ha₁_pos, ha₁_H, ha₂_neg, ha₂_H, ha₃_ne, ha₃_H, hB_val, hrepr⟩ :=
    gap_rank3_box_decomposition (H := H) hpair hrank
      (fun s hs ↦ Nat.le_floor (hpair.2.2.2.2.2.2.1 s hs).2)
      (fun p hp ↦ Nat.le_floor (hpair.2.2.2.2.1 p hp).2.2)
      (fun p hp ↦ Nat.le_floor (hpair.2.2.2.2.2.1 p hp).2.2)
  have hL₁_le : (L₁ : ℝ) ≤ (n : ℝ) ^ β :=
    (Nat.cast_le.mpr hL1S).trans hpair.2.2.2.2.2.2.2.2.1
  have hL₂_le : (L₂ : ℝ) ≤ (n : ℝ) ^ β :=
    (Nat.cast_le.mpr hL2T).trans hpair.2.2.2.2.2.2.2.2.2.1
  have hL₃_le : (L₃ : ℝ) ≤ (n : ℝ) ^ τ := by rw [hL3fib]; exact hfib
  have hL123_le : ((L₁ * L₂ * L₃ * ({c} : Finset ℤ).card : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β) := by
    rw [Finset.card_singleton, mul_one, hLprod, Nat.cast_mul]
    have hm := mul_le_mul hpair.2.2.2.2.2.2.2.2.1 hpair.2.2.2.2.2.2.2.2.2.1
      (Nat.cast_nonneg _) (by positivity)
    rwa [← Real.rpow_add hn_pos, ← two_mul] at hm
  refine hcontra {c} L₁ L₂ L₃ H a₁ a₂ a₃ (by simp) (by simp)
    hL₁ hL₂ hL₃ ha₁_pos ha₁_H ha₂_neg ha₂_H ha₃_ne ha₃_H hH_exp
    hL₁_le hL₂_le hL₃_le hL123_le
    (fun z hz u hu ↦ by rw [Finset.mem_singleton.mp hz]; exact hB_val u hu)
    (fun i hi1 hin ↦ ?_)
  obtain ⟨_, ⟨s, hs, t, ht, rfl⟩, hd⟩ := hpair.2.2.2.2.2.2.2.2.2.2.2 i hi1 hin
  obtain ⟨u, hu, heq⟩ := hrepr s hs t ht
  exact ⟨c, Finset.mem_singleton_self c, u, hu, by rwa [← heq]⟩

/-! ### 5. Flagship Theorem A-1 (Floor-Aligned & Untuned) and Super-Chebyshev Corollaries -/

/-- **Theorem A-1 (Floor-Aligned Universal Rank-3 Refutation):**
For EVERY `0 < α ≤ 1 / 13`, EVERY `0 ≤ τ < (2 / 3) * α - (7 / 2) * α ^ 2`, and EVERY `β`
satisfying `2 * β < 1 - (9 / 10) * α` and `2 * β + τ < 1 - (1 / 3) * α - (7 / 2) * α ^ 2`,
there is NO asymptotic family of thin-box rank-3 strong divisor pairs `(S, T)` with
`S.dim + T.dim ≤ 3` and `gapRank2FiberCount S T ≤ n ^ τ`. -/
theorem rank3_fourBand_floorAligned_refutation
    (α β τ : ℝ) (hα₀ : 0 < α) (hα : α ≤ 1 / 13)
    (hτ₀ : 0 ≤ τ) (hτ : τ < (2 / 3) * α - (7 / 2) * α ^ 2)
    (hβ₁ : 2 * β < 1 - (9 / 10) * α)
    (hβ₂ : 2 * β + τ < 1 - (1 / 3) * α - (7 / 2) * α ^ 2) :
    ¬ ThinBoxRank3StrongDivisorConjecture τ α β := by
  intro hconj0
  set β' := max β ((1 - α) / 2)
  have hconj : ThinBoxRank3StrongDivisorConjecture τ α β' :=
    thinBoxRank3StrongDivisorConjecture_mono_beta (le_max_left β _) hconj0
  have h2β'_lo : 1 - α ≤ 2 * β' := by linarith [le_max_right β ((1 - α) / 2)]
  have h2β'_hi : 2 * β' < 1 - (9 / 10) * α := by
    dsimp only [β']; simp only [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), max_lt_iff]
    exact ⟨hβ₁, by linarith⟩
  have h2β'τ : 2 * β' + (τ + 0) < 1 - (1 / 3) * α - (7 / 2) * α ^ 2 := by
    rw [add_zero]; dsimp only [β']
    rcases max_cases β ((1 - α) / 2) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  have h2β'τr : 2 * β' + 2 * (0 : ℝ) < 1 - (2 / 3) * α - 3 * α ^ 2 := by
    have hq : 3 * α ^ 2 < (7 / 30 : ℝ) * α := by nlinarith only [hα₀, hα]
    linarith
  exact not_thinBoxRank3_of_eventually_sliced
    (eventually_sliced_fourBand_floorAligned hα₀ hα hτ₀ le_rfl h2β'_lo h2β'_hi h2β'τ h2β'τr) hconj

/-- **Theorem A-1 (Untuned Universal Rank-3 Refutation):**
For EVERY `0 < α ≤ 1 / 11`, EVERY `0 ≤ τ < (2 / 3) * α - 7 * α ^ 2`, and EVERY `β`
satisfying `2 * β < 1 - (2 / 3) * α - (7 / 2) * α ^ 2` and
`2 * β + τ < 1 - (1 / 3) * α - 7 * α ^ 2`, there is NO asymptotic family of thin-box rank-3
strong divisor pairs `(S, T)` with `S.dim + T.dim ≤ 3` and `gapRank2FiberCount S T ≤ n ^ τ`. -/
theorem rank3_fourBand_untuned_refutation
    (α β τ : ℝ) (hα₀ : 0 < α) (hα : α ≤ 1 / 11)
    (hτ₀ : 0 ≤ τ) (hτ : τ < (2 / 3) * α - 7 * α ^ 2)
    (hβ₁ : 2 * β < 1 - (2 / 3) * α - (7 / 2) * α ^ 2)
    (hβ₂ : 2 * β + τ < 1 - (1 / 3) * α - 7 * α ^ 2) :
    ¬ ThinBoxRank3StrongDivisorConjecture τ α β := by
  intro hconj0
  set β' := max β ((1 - α) / 2)
  have hconj : ThinBoxRank3StrongDivisorConjecture τ α β' :=
    thinBoxRank3StrongDivisorConjecture_mono_beta (le_max_left β _) hconj0
  have h2β'_lo : 1 - α ≤ 2 * β' := by linarith [le_max_right β ((1 - α) / 2)]
  have h2β'_hi : 2 * β' < 1 - (2 / 3) * α - (7 / 2) * α ^ 2 := by
    dsimp only [β']; simp only [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), max_lt_iff]
    refine ⟨hβ₁, ?_⟩
    have : (7 / 2 : ℝ) * α ^ 2 < (1 / 3) * α := by nlinarith only [hα₀, hα]
    linarith
  have h2β'τ : 2 * β' + τ < 1 - (1 / 3) * α - 7 * α ^ 2 := by
    dsimp only [β']
    rcases max_cases β ((1 - α) / 2) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  exact not_thinBoxRank3_of_eventually_sliced
    (eventually_sliced_fourBand_untuned hα₀ hα hτ₀ h2β'_lo h2β'_hi h2β'τ) hconj

/-- **Super-Chebyshev Ceiling-Breaking Corollary (Breaking Both Chebyshev and `τ = α / 2`):**
For EVERY `0 < α ≤ 1 / 13` and EVERY `0 ≤ τ < (2 / 3) * α - (7 / 2) * α ^ 2`, there exists a
strictly super-Chebyshev exponent `β` (`1 - α < 2 * β`) refuting
`ThinBoxRank3StrongDivisorConjecture τ α β`. -/
theorem rank3_fourBand_breaks_halfAlpha_ceiling
    (α τ : ℝ) (hα₀ : 0 < α) (hα : α ≤ 1 / 13)
    (hτ₀ : 0 ≤ τ) (hτ_lt : τ < (2 / 3) * α - (7 / 2) * α ^ 2) :
    ∃ β : ℝ, 1 - α < 2 * β ∧ ¬ ThinBoxRank3StrongDivisorConjecture τ α β := by
  set δ := min (((2 / 3) * α - (7 / 2) * α ^ 2 - τ) / 2) ((1 / 20) * α)
  have hδ_pos : 0 < δ := by
    have : 0 < (2 / 3) * α - (7 / 2) * α ^ 2 - τ := by linarith
    positivity
  have hδ1 : δ ≤ ((2 / 3) * α - (7 / 2) * α ^ 2 - τ) / 2 := min_le_left _ _
  have hδ2 : δ ≤ (1 / 20) * α := min_le_right _ _
  refine ⟨(1 - α + δ) / 2, by linarith, ?_⟩
  exact rank3_fourBand_floorAligned_refutation α ((1 - α + δ) / 2) τ hα₀ hα hτ₀ hτ_lt
    (by linarith) (by linarith)

/-! ### 6. Concrete Super-Chebyshev Rational Corollaries (`2 * β > 1 - α`) -/

/-- Concrete super-Chebyshev refutation at `α = 1 / 200`, `τ = 2 / 625 = 0.6400 * α`,
`2 * β = 1 - 1 / 200 + 1 / 25000 > 1 - α`. -/
theorem rank3_fourBand_concrete_one_twohundredth :
    ¬ ThinBoxRank3StrongDivisorConjecture (2 / 625) (1 / 200) (6219 / 12500) :=
  rank3_fourBand_floorAligned_refutation (1 / 200) (6219 / 12500) (2 / 625)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete super-Chebyshev refutation at `α = 1 / 100`, `τ = 3 / 500 = 0.6000 * α`,
`2 * β = 1 - 1 / 100 + 3 / 10000 > 1 - α`. -/
theorem rank3_fourBand_concrete_one_hundredth :
    ¬ ThinBoxRank3StrongDivisorConjecture (3 / 500) (1 / 100) (9903 / 20000) :=
  rank3_fourBand_floorAligned_refutation (1 / 100) (9903 / 20000) (3 / 500)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete super-Chebyshev refutation at `α = 1 / 50`, `τ = 11 / 1000 = 0.5500 * α`,
`2 * β = 1 - 1 / 50 + 9 / 10000 > 1 - α`. -/
theorem rank3_fourBand_concrete_one_fiftieth :
    ¬ ThinBoxRank3StrongDivisorConjecture (11 / 1000) (1 / 50) (9809 / 20000) :=
  rank3_fourBand_floorAligned_refutation (1 / 50) (9809 / 20000) (11 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete super-Chebyshev refutation at `α = 1 / 25`, `τ = 51 / 2500 = 0.5100 * α`,
`2 * β = 1 - 1 / 25 + 6 / 10000 > 1 - α`. -/
theorem rank3_fourBand_concrete_one_twentyfifth :
    ¬ ThinBoxRank3StrongDivisorConjecture (51 / 2500) (1 / 25) (4803 / 10000) :=
  rank3_fourBand_floorAligned_refutation (1 / 25) (4803 / 10000) (51 / 2500)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete super-Chebyshev refutation at `α = 1 / 12`, `τ = 31 / 1000 = 0.3720 * α > α / 3`,
`2 * β = 1 - 1 / 12 + 1 / 2000 > 1 - α`. -/
theorem rank3_fourBand_concrete_one_twelfth :
    ¬ ThinBoxRank3StrongDivisorConjecture (31 / 1000) (1 / 12) (5503 / 12000) :=
  not_thinBoxRank3_of_eventually_sliced
    (eventually_sliced_fourBand_contradiction
      (α := 1 / 12) (β := 5503 / 12000) (τ₃ := 31 / 1000) (τ_rest := 0)
      (θ₁ := 80461 / 630000) (θ₂ := 550919 / 787500) (θ₃ := 3217 / 36000) (θ₄ := 25003 / 300000)
      (η_V := 1 / 100000) (k₁ := 7) (k₃ := 10) (k_sh := 7)
      (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num))

/-- Constructive intended-domain non-vacuousness witness: genuine rank-3 GAP pair
(`S.dim = 2, T.dim = 1`, `gapRank2FiberCount S T = 2 > 1`, all steps `= 1 > 0`) witnessing
`ThinBoxRank3StrongDivisorConjecture 1 1 2`. -/
private theorem thinBoxRank3_witness_nonvacuous :
    ThinBoxRank3StrongDivisorConjecture 1 1 2 := by
  let o : ℕ → ℝ := fun n ↦ if n ≤ 2 then 0 else Real.log 3 / Real.log (n : ℝ)
  have ho_nn : ∀ n, 0 ≤ o n := fun n ↦ by
    dsimp only [o]
    split_ifs with h
    · exact le_rfl
    · exact div_nonneg (Real.log_nonneg (by norm_num))
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
  have ho_tend : Filter.Tendsto o Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ Real.log 3 / Real.log (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    exact h1.congr' (by
      filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with n hn
      dsimp only [o]; split_ifs <;> first | omega | rfl)
  refine ⟨o, ho_nn, ho_tend, fun N ↦ ?_⟩
  let n : ℕ := max N 16
  have hnN : N ≤ n := le_max_left _ _
  have hn16 : 16 ≤ n := le_max_right _ _
  let S : GeneralizedAP := ⟨[⟨2, 1, n - 1⟩, ⟨1, 1, 1⟩]⟩
  let T : GeneralizedAP := ⟨[⟨2, 1, 0⟩]⟩
  have hSdim : S.dim = 2 := by rw [GeneralizedAP.dim_eq_length]; rfl
  have hTdim : T.dim = 1 := by rw [GeneralizedAP.dim_eq_length]; rfl
  have hSprod : S.prodSize = 2 * n := by
    simp only [S, GeneralizedAP.prodSize_cons, GeneralizedAP.prodSize_nil]; omega
  have hTprod : T.prodSize = 1 := by
    simp only [T, GeneralizedAP.prodSize_cons, GeneralizedAP.prodSize_nil]
  have hSmax : gapMaxSide S = n := by
    unfold gapMaxSide; simp only [S, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    omega
  have hTmax : gapMaxSide T = 1 := rfl
  have hfib : gapRank2FiberCount S T = 2 := by
    unfold gapRank2FiberCount
    rw [hSprod, hTprod, hSmax, hTmax, mul_one, mul_one, mul_comm]
    exact Nat.mul_div_right 2 (by omega)
  have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have ho_eq : o n = Real.log 3 / Real.log (n : ℝ) := by
    dsimp only [o]; split_ifs <;> first | omega | rfl
  have hno : (n : ℝ) ^ o n = 3 := by
    rw [ho_eq, Real.rpow_def_of_pos hnr_pos,
      mul_div_cancel₀ _ hlogn_pos.ne', Real.exp_log (by norm_num)]
  have hexp_ge : (n : ℝ) + 4 ≤ Real.exp ((n : ℝ) ^ (1 : ℝ)) := by
    rw [Real.rpow_one]
    have hq := Real.quadratic_le_exp_of_nonneg hnr_pos.le
    have hn16r : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    nlinarith
  refine ⟨n, hnN, S, T, by omega, by rw [hfib, Real.rpow_one]; exact_mod_cast (by omega : 2 ≤ n),
    List.cons_ne_nil _ _, List.cons_ne_nil _ _,
    by rw [hSdim, hno]; norm_num, by rw [hTdim, hno]; norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;>
      · dsimp only; refine ⟨by omega, by push_cast; linarith, by push_cast; linarith⟩
  · intro p hp
    simp only [T, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    dsimp only; exact ⟨by omega, by push_cast; linarith, by push_cast; linarith⟩
  · intro s hs
    rw [GeneralizedAP.mem_toFinset_cons] at hs
    obtain ⟨a, ha, u, hu, rfl⟩ := hs
    rw [GeneralizedAP.toFinset_singleton] at hu
    obtain ⟨i, hi, rfl⟩ := ArithProg.mem_toFinset.mp ha
    obtain ⟨j, hj, rfl⟩ := ArithProg.mem_toFinset.mp hu
    dsimp only at hi hj ⊢
    refine ⟨by omega, ?_⟩
    have hle : ((2 + i * 1 + (1 + j * 1) : ℕ) : ℝ) ≤ (n : ℝ) + 4 := by
      exact_mod_cast (by omega : 2 + i * 1 + (1 + j * 1) ≤ n + 4)
    linarith
  · intro t ht
    rw [GeneralizedAP.toFinset_singleton] at ht
    obtain ⟨j, hj, rfl⟩ := ArithProg.mem_toFinset.mp ht
    dsimp only at hj ⊢
    have hle : ((2 + j * 1 : ℕ) : ℝ) ≤ (n : ℝ) + 4 := by
      exact_mod_cast (by omega : 2 + j * 1 ≤ n + 4)
    exact ⟨by omega, by linarith⟩
  · rw [hSprod, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hn16r : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    push_cast; nlinarith
  · rw [hTprod, Nat.cast_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hn16r : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    nlinarith
  · refine ⟨?_, ?_⟩
    · rintro a ⟨s, hs, t, ht, rfl⟩
      rw [GeneralizedAP.mem_toFinset_cons] at hs
      obtain ⟨a₁, ha₁, u, hu, rfl⟩ := hs
      rw [GeneralizedAP.toFinset_singleton] at hu ht
      obtain ⟨i, hi, rfl⟩ := ArithProg.mem_toFinset.mp ha₁
      obtain ⟨j, hj, rfl⟩ := ArithProg.mem_toFinset.mp hu
      obtain ⟨k, hk, rfl⟩ := ArithProg.mem_toFinset.mp ht
      dsimp only at hi hj hk ⊢; omega
    · intro i hi1 hin
      have hs : i + 2 ∈ S.toFinset := by
        rw [GeneralizedAP.mem_toFinset_cons]
        refine ⟨2 + (i - 1) * 1, ArithProg.mem_toFinset.mpr ⟨i - 1, by dsimp only; omega, rfl⟩,
          1 + 0 * 1, GeneralizedAP.toFinset_singleton _ ▸
            ArithProg.mem_toFinset.mpr ⟨0, by dsimp only; omega, rfl⟩, by omega⟩
      have ht : 2 ∈ T.toFinset :=
        GeneralizedAP.toFinset_singleton _ ▸
          ArithProg.mem_toFinset.mpr ⟨0, by dsimp only; omega, rfl⟩
      exact ⟨(i : ℤ), ⟨i + 2, hs, 2, ht, by omega⟩, dvd_refl _⟩

end Papers.rank2_umans_wang_refutation

end
