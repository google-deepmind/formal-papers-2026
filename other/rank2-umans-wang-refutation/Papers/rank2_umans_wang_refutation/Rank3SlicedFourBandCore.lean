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
public import Mathlib.Order.Filter.AtTopBot.Basic

import Papers.rank2_umans_wang_refutation.Rank2LatticeGeometry
import Papers.rank2_umans_wang_refutation.Rank3BranchM1Asymptotics
import Papers.rank2_umans_wang_refutation.Rank3BranchM2Asymptotics
import Papers.rank2_umans_wang_refutation.Rank3BranchSetup
import Papers.rank2_umans_wang_refutation.Rank3DualBoxAsymptotics
import Papers.rank2_umans_wang_refutation.Rank3PotentialDrop
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Sliced-2D to 3D-Dual 4-Band Refutation Engine

This module provides the unified 4-band sliced-2D to 3D-dual refutation engine shared by:

* `Rank3NestedFourBandRefutation` (Theorem A-1, thin-box rank 3 at `F = 1, τ_rest = 0`, reaching
  `τ < (2 / 3) * α - (7 / 2) * α ^ 2` floor-aligned and `τ < (2 / 3) * α - 7 * α ^ 2` untuned),
* `UnboundedRankSlicedTwoThirdsRefutation` (Theorem A2-1, arbitrary unbounded rank `r ≥ 4` with
  outer-fiber count `1 ≤ F ≤ n ^ τ_rest`, doubling PR #4's `α / 3` ceiling to
  `τ₃ + τ_rest < (2 / 3) * α - (7 / 2) * α ^ 2` for `τ_rest < (1 / 6) * α - (3 / 2) * α ^ 2`).

Replacing 3D quartic potential drop (`v₄ = θ₄ / 4`) with Zero-Loss Sliced 2D Potential Drop
(`v₄ = θ₄ / 3`, `sliced_potential_drop_iteration_fourBand`) plus `line_triple_capacity_bound`
(`max L₁ L₂ < p₂_min`) completely eliminates the obsolete Branch B (`C_plane`) machinery.
-/

public section

namespace Papers.rank2_umans_wang_refutation

open scoped BigOperators

/-! ### 1. Divisor Caps, Sliced Chebyshev Image Bound, and Triple-Prime Line Capacity -/

private theorem eventually_scaledPrimeBand_divisors_le_poly_exp
    {C_p c_e α θ : ℝ} {d_p : ℕ}
    (hCp : 0 < C_p) (hce : 0 < c_e) (hα : 0 < α) (hθ : 0 < θ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ m : ℕ, 0 < m → (m : ℝ) ≤ C_p * (n : ℝ) ^ d_p * Real.exp (c_e * (n : ℝ) ^ α) →
        ((scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ)).filter fun p ↦ p ∣ m).card ≤
          ⌊((2 * c_e + 1) / θ) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ := by
  have hpow_half : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ (θ / 2) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ θ := by
    filter_upwards [eventually_rpow_lt_const_mul_rpow (γ₁ := θ / 2) (γ₂ := θ)
      (c := 1 / 2) (by norm_num) (by linarith)] with n h
    exact h.le
  have hlog_poly : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log C_p + (d_p : ℝ) * Real.log (n : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ α := by
    have h1 := ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop (4 * |Real.log C_p|))
    have h2 := eventually_polylog_rpow_lt 1 (γ₁ := 0) (γ₂ := α)
      (c := 1 / (4 * ((d_p : ℝ) + 1))) (by positivity) hα
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), h1, h2] with n hn h1n h2n
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    simp only [Function.comp_apply, pow_one, Real.rpow_zero, mul_one] at h1n h2n
    have hd_lt : (d_p : ℝ) * Real.log (n : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ α := by
      have hm := mul_lt_mul_of_pos_left h2n (show (0 : ℝ) < (d_p : ℝ) + 1 by positivity)
      have hne : ((d_p : ℝ) + 1) ≠ 0 := by positivity
      rw [show ((d_p : ℝ) + 1) * (1 / (4 * ((d_p : ℝ) + 1)) * (n : ℝ) ^ α) =
        (1 / 4 : ℝ) * (n : ℝ) ^ α by field_simp [hne]] at hm
      have hle : (d_p : ℝ) * Real.log (n : ℝ) ≤ ((d_p : ℝ) + 1) * Real.log (n : ℝ) := by nlinarith
      exact hle.trans hm.le
    have hc_le : Real.log C_p ≤ (1 / 4 : ℝ) * (n : ℝ) ^ α :=
      (le_abs_self _).trans (by linarith)
    linarith
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hpow_half, hlog_poly]
    with n hn hpow hpoly m hm_pos hm_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set D := (scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ)).filter fun p ↦ p ∣ m
  have hprod_dvd : (∏ p ∈ D, p) ∣ m := Finset.prod_primes_dvd m
    (fun _ hp ↦ (mem_scaledPrimeBand_prime (Finset.mem_filter.mp hp).1).prime)
    (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
  have hprod_pos : 0 < ∏ p ∈ D, p :=
    Finset.prod_pos fun p hp ↦ (mem_scaledPrimeBand_prime (Finset.mem_filter.mp hp).1).pos
  have hprod_le : ((∏ p ∈ D, p : ℕ) : ℝ) ≤ C_p * (n : ℝ) ^ d_p * Real.exp (c_e * (n : ℝ) ^ α) :=
    (Nat.cast_le.mpr (Nat.le_of_dvd hm_pos hprod_dvd)).trans hm_le
  have hlog_prod_le : Real.log ((∏ p ∈ D, p : ℕ) : ℝ) ≤ (c_e + 1 / 2) * (n : ℝ) ^ α := by
    calc Real.log ((∏ p ∈ D, p : ℕ) : ℝ)
        ≤ Real.log (C_p * (n : ℝ) ^ d_p * Real.exp (c_e * (n : ℝ) ^ α)) :=
          Real.log_le_log (by exact_mod_cast hprod_pos) hprod_le
      _ = Real.log C_p + (d_p : ℝ) * Real.log (n : ℝ) + c_e * (n : ℝ) ^ α := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
            Real.log_mul hCp.ne' (by positivity), Real.log_pow, Real.log_exp]
      _ ≤ (c_e + 1 / 2) * (n : ℝ) ^ α := by linarith
  have hlog_prod_ge : (D.card : ℝ) * ((θ / 2) * Real.log (n : ℝ)) ≤
      Real.log ((∏ p ∈ D, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod fun p hp ↦
      (Nat.cast_pos.mpr (mem_scaledPrimeBand_prime (Finset.mem_filter.mp hp).1).pos).ne']
    calc (D.card : ℝ) * ((θ / 2) * Real.log (n : ℝ))
        = ∑ _p ∈ D, ((θ / 2) * Real.log (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ D, Real.log (p : ℝ) := Finset.sum_le_sum fun p hp ↦ by
            have hgt : (n : ℝ) ^ (θ / 2) < (p : ℝ) :=
              hpow.trans_lt (mem_scaledPrimeBand_gt (Finset.mem_filter.mp hp).1)
            calc (θ / 2) * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ (θ / 2)) :=
                  (Real.log_rpow hn_pos _).symm
              _ ≤ Real.log (p : ℝ) := Real.log_le_log (by positivity) hgt.le
  have hcard_le : (D.card : ℝ) ≤ ((2 * c_e + 1) / θ) * (n : ℝ) ^ α / Real.log (n : ℝ) := by
    rw [show ((2 * c_e + 1) / θ) * (n : ℝ) ^ α / Real.log (n : ℝ) =
      ((c_e + 1 / 2) * (n : ℝ) ^ α) / ((θ / 2) * Real.log (n : ℝ)) by field_simp]
    exact (le_div_iff₀ (by positivity)).mpr (hlog_prod_ge.trans hlog_prod_le)
  exact Nat.le_floor hcard_le

private theorem eventually_log_divisor_cd_cap_le {C_d α θ : ℝ}
    (hCd : 0 < C_d) (hα : α < 1) (hθ : 0 < θ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((Nat.log 2 ⌊(C_d / θ) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤
        (1 / Real.log 2 + 1) * Real.log (n : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ge1 := tendsto_natCast_atTop_atTop.eventually
    (Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ))
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hlog_ge1,
    eventually_rpow_lt_const_mul_rpow (γ₁ := α) (γ₂ := 1) (c := θ / C_d) (by positivity) hα]
    with n hn hlog1 hlt
  have hD_le_n : ⌊(C_d / θ) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ ≤ n := by
    refine Nat.floor_le_of_le ?_
    have h1 : (C_d / θ) * (n : ℝ) ^ α / Real.log (n : ℝ) ≤ (C_d / θ) * (n : ℝ) ^ α :=
      div_le_self (by positivity) hlog1
    have h2 : (C_d / θ) * (n : ℝ) ^ α ≤ (n : ℝ) := by
      have := mul_lt_mul_of_pos_left hlt (show (0 : ℝ) < C_d / θ by positivity)
      rw [show C_d / θ * (θ / C_d * (n : ℝ) ^ (1 : ℝ)) = (n : ℝ) by
        rw [Real.rpow_one]; field_simp] at this
      exact this.le
    exact h1.trans h2
  have hpow2 :
      ((2 ^ Nat.log 2 ⌊(C_d / θ) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) := by
    by_cases hz : ⌊(C_d / θ) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ = 0
    · rw [hz, Nat.log_zero_right, pow_zero, Nat.cast_one]; exact_mod_cast (by omega : 1 ≤ n)
    · exact_mod_cast (Nat.pow_log_le_self 2 hz).trans hD_le_n
  have hlog_bd : (Nat.log 2 ⌊(C_d / θ) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ : ℝ) ≤
      (1 / Real.log 2) * Real.log (n : ℝ) := by
    have h := Real.log_le_log (by positivity) hpow2
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
    rw [one_div, inv_mul_eq_div]
    exact (le_div_iff₀ hlog2).mpr h
  push_cast; nlinarith

private theorem eventually_chebyshev_sliced_image_lower_bound {α : ℝ} (hα : 0 < α) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (Z_rest : Finset ℤ) (L₁ L₂ L₃ H : ℕ) (a₁ a₂ a₃ : ℤ),
        (H : ℝ) ≤ Real.exp ((n : ℝ) ^ α) →
        (∀ z ∈ Z_rest, ∀ u ∈ box3 L₁ L₂ L₃,
          0 < z + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
            z + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ≤ H) →
        (∀ i : ℕ, 1 ≤ i → i ≤ n →
          ∃ z ∈ Z_rest, ∃ u ∈ box3 L₁ L₂ L₃,
            (i : ℤ) ∣ z + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)) →
        (1 / 12 : ℝ) * (n : ℝ) ^ (1 - α) ≤
          (((box3 L₁ L₂ L₃).image fun u ↦
            a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)).card : ℝ) *
            (Z_rest.card : ℝ) := by
  have hband := tendsto_natCast_atTop_atTop.eventually
    (eventually_card_scaledPrimeBand_ge (lam := 1 / 2) (c := 1 / 4) (by norm_num) (by norm_num)
      (by norm_num))
  have hdiv := eventually_scaledPrimeBand_divisors_le_mul_exp (C_m := 1) (α := α) (θ := 1)
    one_pos hα one_pos
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hband, hdiv]
    with n hn hraw hdvd Z_rest L₁ L₂ L₃ H a₁ a₂ a₃ hH hval hcov
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set Pfull := scaledPrimeBand (1 / 2) (n : ℝ)
  let f₀ : ℕ × ℕ × ℕ → ℤ := fun u ↦ a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)
  let f : ℤ × (ℕ × ℕ × ℕ) → ℤ := fun zu ↦ zu.1 + f₀ zu.2
  set Im_tot := (Z_rest ×ˢ box3 L₁ L₂ L₃).image f
  set Im₀ := (box3 L₁ L₂ L₃).image f₀
  have hPfull_eq : scaledPrimeBand (1 / 2) ((n : ℝ) ^ (1 : ℝ)) = Pfull := by
    simp only [Pfull, Real.rpow_one]
  set Dfull := ⌊(3 / 1 : ℝ) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊
  have hsub : Pfull ⊆ Im_tot.biUnion fun v ↦ Pfull.filter fun p ↦ p ∣ v.natAbs := by
    intro p hp
    have hpr : Nat.Prime p := mem_scaledPrimeBand_prime hp
    have hp_le : p ≤ n := by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
      simpa only [Nat.floor_natCast] using this
    obtain ⟨z, hz, u, hu, hd⟩ := hcov p hpr.one_le hp_le
    have hfeq : f (z, u) = z + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) := by
      dsimp only [f, f₀]; ring
    exact Finset.mem_biUnion.mpr ⟨f (z, u),
      Finset.mem_image_of_mem f (Finset.mem_product.mpr ⟨hz, hu⟩),
      Finset.mem_filter.mpr ⟨hp, Int.ofNat_dvd_left.mp (hfeq.symm ▸ hd)⟩⟩
  have hIm_le : Im_tot.card ≤ Im₀.card * Z_rest.card := by
    have hsub2 : Im_tot ⊆ Z_rest.biUnion fun z ↦ Im₀.image fun v ↦ z + v := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨⟨z, u⟩, hzu, rfl⟩
      rcases Finset.mem_product.mp hzu with ⟨hz, hu⟩
      exact Finset.mem_biUnion.mpr ⟨z, hz,
        Finset.mem_image.mpr ⟨f₀ u, Finset.mem_image_of_mem f₀ hu, rfl⟩⟩
    calc Im_tot.card
        ≤ ∑ z ∈ Z_rest, (Im₀.image fun v ↦ z + v).card :=
          (Finset.card_le_card hsub2).trans Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ Z_rest, Im₀.card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ = Im₀.card * Z_rest.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard_le : Pfull.card ≤ Im₀.card * Z_rest.card * Dfull := by
    calc Pfull.card
        ≤ ∑ v ∈ Im_tot, (Pfull.filter fun p ↦ p ∣ v.natAbs).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ Im_tot, Dfull := Finset.sum_le_sum fun v hv ↦ by
            rcases Finset.mem_image.mp hv with ⟨⟨z, u⟩, hzu, rfl⟩
            rcases Finset.mem_product.mp hzu with ⟨hz, hu⟩
            have hvu : 0 < z + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
                z + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ≤ H := hval z hz u hu
            have hfeq : f (z, u) = z + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) := by
              dsimp only [f, f₀]; ring
            have hm_pos : 0 < (f (z, u)).natAbs := by omega
            have hm_le : ((f (z, u)).natAbs : ℝ) ≤ 1 * Real.exp ((n : ℝ) ^ α) := by
              rw [one_mul]; exact ((Nat.cast_le.mpr (by omega : (f (z, u)).natAbs ≤ H))).trans hH
            rw [← hPfull_eq]; exact hdvd _ hm_pos hm_le
      _ = Im_tot.card * Dfull := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Im₀.card * Z_rest.card * Dfull := Nat.mul_le_mul_right _ hIm_le
  have hDfull_le : (Dfull : ℝ) ≤ 3 * (n : ℝ) ^ α / Real.log (n : ℝ) :=
    (Nat.floor_le (by positivity)).trans_eq (by ring)
  have hmul_r : (1 / 4 : ℝ) * (n : ℝ) / Real.log (n : ℝ) ≤
      (Im₀.card : ℝ) * (Z_rest.card : ℝ) * (3 * (n : ℝ) ^ α / Real.log (n : ℝ)) := by
    have h1 : (Pfull.card : ℝ) ≤ (Im₀.card : ℝ) * (Z_rest.card : ℝ) * (Dfull : ℝ) := by
      exact_mod_cast hcard_le
    exact hraw.trans (h1.trans (mul_le_mul_of_nonneg_left hDfull_le (by positivity)))
  have hcancel : (1 / 4 : ℝ) * (n : ℝ) ≤
      (Im₀.card : ℝ) * (Z_rest.card : ℝ) * (3 * (n : ℝ) ^ α) := by
    have hm := mul_le_mul_of_nonneg_right hmul_r hlog_pos.le
    rw [div_mul_cancel₀ _ hlog_pos.ne', mul_assoc, div_mul_cancel₀ _ hlog_pos.ne'] at hm
    exact hm
  have hdiv3 : (1 / 12 : ℝ) * ((n : ℝ) / (n : ℝ) ^ α) ≤ (Im₀.card : ℝ) * (Z_rest.card : ℝ) := by
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 3 * (n : ℝ) ^ α by positivity)
    calc (1 / 12 : ℝ) * ((n : ℝ) / (n : ℝ) ^ α) * (3 * (n : ℝ) ^ α)
        = (1 / 4 : ℝ) * (n : ℝ) := by field_simp; ring
      _ ≤ (Im₀.card : ℝ) * (Z_rest.card : ℝ) * (3 * (n : ℝ) ^ α) := hcancel
  have hsub_eq : (n : ℝ) / (n : ℝ) ^ α = (n : ℝ) ^ (1 - α) := by
    rw [Real.rpow_sub hn_pos 1 α, Real.rpow_one]
  rwa [hsub_eq] at hdiv3

private theorem line_triple_cap_real_bound
    {n L₁ L₂ D₁ D₂ D₃ p₂_min r₁ : ℕ} {P₁ P₂ P₃ : Finset ℕ} {α θ₁ θ₂ θ₃ C_log : ℝ}
    (hn : 4 ≤ n) (hlog1 : 1 ≤ Real.log (n : ℝ))
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hθ₃ : 0 < θ₃) (hp₂ : 1 ≤ p₂_min)
    (hmax_lt : max L₁ L₂ < p₂_min)
    (hP₁_le : (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁) (hP₂_le : (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂)
    (hP₃_le : (P₃.card : ℝ) ≤ (n : ℝ) ^ θ₃)
    (hD₁_le : (D₁ : ℝ) ≤ (3 / θ₁) * (n : ℝ) ^ α) (hD₂_le : (D₂ : ℝ) ≤ (3 / θ₂) * (n : ℝ) ^ α)
    (hD₃_le : (D₃ : ℝ) ≤ (3 / θ₃) * (n : ℝ) ^ α)
    (hl1 : ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ)) :
    let γ_cap := max (max (3 * α) (θ₁ + θ₃ + α))
      (max (max (2 * α + θ₂) (θ₁ + 2 * α)) (α + θ₁ / 2 + θ₂))
    let C_cap := (3 / θ₁) * (3 / θ₂) * (3 / θ₃) + (3 / θ₂) +
      (3 / θ₃) * ((3 / θ₁) * (3 / θ₂) + (3 / θ₁) + (3 / θ₂) +
        C_log * (4 * (3 / θ₂) + 4 * Real.sqrt (2 * (r₁ : ℝ))))
    (D₁ : ℝ) * (D₂ : ℝ) * (D₃ : ℝ) + (P₁.card : ℝ) * (D₂ : ℝ) * (P₃.card : ℝ) +
      (D₃ : ℝ) * ((D₁ : ℝ) * (D₂ : ℝ) + (D₁ : ℝ) * (P₂.card : ℝ) + (P₁.card : ℝ) * (D₂ : ℝ) +
        ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) *
          (4 * (P₁.card : ℝ) * (D₂ : ℝ) +
            2 * Real.sqrt (2 * (r₁ : ℝ) * (P₁.card : ℝ)) *
              ((P₂.card : ℝ) * (1 + ((max L₁ L₂ : ℕ) : ℝ) / (p₂_min : ℝ))))) ≤
      C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap := by
  dsimp only
  set γ_cap := max (max (3 * α) (θ₁ + θ₃ + α))
    (max (max (2 * α + θ₂) (θ₁ + 2 * α)) (α + θ₁ / 2 + θ₂))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hClog_nn : 0 ≤ C_log :=
    nonneg_of_mul_nonneg_left (le_trans (Nat.cast_nonneg _) hl1) (by linarith)
  have hdiv_le1 : ((max L₁ L₂ : ℕ) : ℝ) / (p₂_min : ℝ) ≤ 1 := by
    have hp2_pos : (0 : ℝ) < (p₂_min : ℝ) := by exact_mod_cast hp₂
    exact (div_le_one hp2_pos).mpr (by exact_mod_cast hmax_lt.le)
  have h123 : (D₁ : ℝ) * (D₂ : ℝ) * (D₃ : ℝ) ≤
      (3 / θ₁) * (3 / θ₂) * (3 / θ₃) * (n : ℝ) ^ γ_cap := by
    have hm := mul_le_mul (mul_le_mul hD₁_le hD₂_le (by positivity) (by positivity)) hD₃_le
      (by positivity) (by positivity)
    rw [show (3 / θ₁) * (n : ℝ) ^ α * ((3 / θ₂) * (n : ℝ) ^ α) * ((3 / θ₃) * (n : ℝ) ^ α) =
      (3 / θ₁) * (3 / θ₂) * (3 / θ₃) * (n : ℝ) ^ (3 * α) by
        rw [show (3 * α : ℝ) = α + α + α by ring, Real.rpow_add hn_pos, Real.rpow_add hn_pos]
        ring] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le h1n (le_trans (le_max_left _ _) (le_max_left _ _)))
      (by positivity))
  have hP1D2P3 : (P₁.card : ℝ) * (D₂ : ℝ) * (P₃.card : ℝ) ≤ (3 / θ₂) * (n : ℝ) ^ γ_cap := by
    have hm := mul_le_mul (mul_le_mul hP₁_le hD₂_le (by positivity) (by positivity)) hP₃_le
      (by positivity) (by positivity)
    rw [show (n : ℝ) ^ θ₁ * ((3 / θ₂) * (n : ℝ) ^ α) * (n : ℝ) ^ θ₃ =
      (3 / θ₂) * (n : ℝ) ^ (θ₁ + θ₃ + α) by
        rw [Real.rpow_add hn_pos, Real.rpow_add hn_pos]; ring] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le h1n (le_trans (le_max_right _ _) (le_max_left _ _)))
      (by positivity))
  have ht1 : (D₃ : ℝ) * ((D₁ : ℝ) * (D₂ : ℝ)) ≤
      (3 / θ₃) * ((3 / θ₁) * (3 / θ₂)) * (n : ℝ) ^ γ_cap := by linarith
  have ht2 : (D₃ : ℝ) * ((D₁ : ℝ) * (P₂.card : ℝ)) ≤
      (3 / θ₃) * (3 / θ₁) * (n : ℝ) ^ γ_cap := by
    have hm := mul_le_mul hD₃_le (mul_le_mul hD₁_le hP₂_le (by positivity) (by positivity))
      (by positivity) (by positivity)
    rw [show (3 / θ₃) * (n : ℝ) ^ α * ((3 / θ₁) * (n : ℝ) ^ α * (n : ℝ) ^ θ₂) =
      (3 / θ₃) * (3 / θ₁) * (n : ℝ) ^ (2 * α + θ₂) by
        rw [Real.rpow_add hn_pos, two_mul, Real.rpow_add hn_pos]; ring] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le h1n
        (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))))
      (by positivity))
  have ht3 : (D₃ : ℝ) * ((P₁.card : ℝ) * (D₂ : ℝ)) ≤
      (3 / θ₃) * (3 / θ₂) * (n : ℝ) ^ γ_cap := by
    have hm := mul_le_mul hD₃_le (mul_le_mul hP₁_le hD₂_le (by positivity) (by positivity))
      (by positivity) (by positivity)
    rw [show (3 / θ₃) * (n : ℝ) ^ α * ((n : ℝ) ^ θ₁ * ((3 / θ₂) * (n : ℝ) ^ α)) =
      (3 / θ₃) * (3 / θ₂) * (n : ℝ) ^ (θ₁ + 2 * α) by
        rw [Real.rpow_add hn_pos, two_mul, Real.rpow_add hn_pos]; ring] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le h1n
        (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))))
      (by positivity))
  have hsqP1 : Real.sqrt (2 * (r₁ : ℝ) * (P₁.card : ℝ)) ≤
      Real.sqrt (2 * (r₁ : ℝ)) * (n : ℝ) ^ (θ₁ / 2) := by
    have h1 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hP₁_le
      (by positivity : (0 : ℝ) ≤ 2 * (r₁ : ℝ)))
    exact h1.trans_eq (by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((n : ℝ) ^ θ₁),
        ← Real.rpow_mul hn_pos.le, show θ₁ * (1 / 2) = θ₁ / 2 by ring])
  have ht4 : (D₃ : ℝ) * (2 * Real.sqrt (2 * (r₁ : ℝ) * (P₁.card : ℝ)) *
      ((P₂.card : ℝ) * (1 + ((max L₁ L₂ : ℕ) : ℝ) / (p₂_min : ℝ)))) ≤
      (3 / θ₃) * (4 * Real.sqrt (2 * (r₁ : ℝ))) * (n : ℝ) ^ γ_cap := by
    have hP2 : (P₂.card : ℝ) * (1 + ((max L₁ L₂ : ℕ) : ℝ) / (p₂_min : ℝ)) ≤ 2 * (n : ℝ) ^ θ₂ := by
      have hm := mul_le_mul hP₂_le (show 1 + ((max L₁ L₂ : ℕ) : ℝ) / (p₂_min : ℝ) ≤ 2 by linarith)
        (by positivity) (by positivity)
      linarith
    have hm := mul_le_mul hD₃_le
      (mul_le_mul (mul_le_mul_of_nonneg_left hsqP1 (by norm_num : (0 : ℝ) ≤ 2)) hP2
        (by positivity) (by positivity))
      (by positivity) (by positivity)
    rw [show (3 / θ₃) * (n : ℝ) ^ α *
        (2 * (Real.sqrt (2 * (r₁ : ℝ)) * (n : ℝ) ^ (θ₁ / 2)) * (2 * (n : ℝ) ^ θ₂)) =
      (3 / θ₃) * (4 * Real.sqrt (2 * (r₁ : ℝ))) * (n : ℝ) ^ (α + θ₁ / 2 + θ₂) by
        rw [Real.rpow_add hn_pos, Real.rpow_add hn_pos]; ring] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le h1n (le_trans (le_max_right _ _) (le_max_right _ _)))
      (by positivity))
  have hlog_part : (D₃ : ℝ) * (((Nat.log 2 D₁ + 1 : ℕ) : ℝ) *
      (4 * (P₁.card : ℝ) * (D₂ : ℝ) +
        2 * Real.sqrt (2 * (r₁ : ℝ) * (P₁.card : ℝ)) *
          ((P₂.card : ℝ) * (1 + ((max L₁ L₂ : ℕ) : ℝ) / (p₂_min : ℝ))))) ≤
      (3 / θ₃) * (C_log * (4 * (3 / θ₂) + 4 * Real.sqrt (2 * (r₁ : ℝ)))) *
        Real.log (n : ℝ) * (n : ℝ) ^ γ_cap := by
    have hrew : (D₃ : ℝ) * (((Nat.log 2 D₁ + 1 : ℕ) : ℝ) *
        (4 * (P₁.card : ℝ) * (D₂ : ℝ) +
          2 * Real.sqrt (2 * (r₁ : ℝ) * (P₁.card : ℝ)) *
            ((P₂.card : ℝ) * (1 + ((max L₁ L₂ : ℕ) : ℝ) / (p₂_min : ℝ))))) =
        ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) *
          (4 * ((D₃ : ℝ) * ((P₁.card : ℝ) * (D₂ : ℝ))) +
            (D₃ : ℝ) * (2 * Real.sqrt (2 * (r₁ : ℝ) * (P₁.card : ℝ)) *
              ((P₂.card : ℝ) * (1 + ((max L₁ L₂ : ℕ) : ℝ) / (p₂_min : ℝ))))) := by ring
    rw [hrew]
    have hm := mul_le_mul hl1 (show 4 * ((D₃ : ℝ) * ((P₁.card : ℝ) * (D₂ : ℝ))) +
        (D₃ : ℝ) * (2 * Real.sqrt (2 * (r₁ : ℝ) * (P₁.card : ℝ)) *
          ((P₂.card : ℝ) * (1 + ((max L₁ L₂ : ℕ) : ℝ) / (p₂_min : ℝ)))) ≤
        (3 / θ₃) * (4 * (3 / θ₂) + 4 * Real.sqrt (2 * (r₁ : ℝ))) * (n : ℝ) ^ γ_cap by linarith)
      (by positivity) (by positivity)
    linarith
  have hnonlog_le : ((3 / θ₁) * (3 / θ₂) * (3 / θ₃) + (3 / θ₂) +
      (3 / θ₃) * ((3 / θ₁) * (3 / θ₂) + (3 / θ₁) + (3 / θ₂))) * (n : ℝ) ^ γ_cap ≤
      ((3 / θ₁) * (3 / θ₂) * (3 / θ₃) + (3 / θ₂) +
        (3 / θ₃) * ((3 / θ₁) * (3 / θ₂) + (3 / θ₁) + (3 / θ₂))) *
        Real.log (n : ℝ) * (n : ℝ) ^ γ_cap := by
    have hpos : (0 : ℝ) ≤ ((3 / θ₁) * (3 / θ₂) * (3 / θ₃) + (3 / θ₂) +
        (3 / θ₃) * ((3 / θ₁) * (3 / θ₂) + (3 / θ₁) + (3 / θ₂))) * (n : ℝ) ^ γ_cap := by
      positivity
    nlinarith only [hlog1, hpos]
  have hdist : (D₃ : ℝ) * ((D₁ : ℝ) * (D₂ : ℝ) + (D₁ : ℝ) * (P₂.card : ℝ) +
      (P₁.card : ℝ) * (D₂ : ℝ) + ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) *
        (4 * (P₁.card : ℝ) * (D₂ : ℝ) +
          2 * Real.sqrt (2 * (r₁ : ℝ) * (P₁.card : ℝ)) *
            ((P₂.card : ℝ) * (1 + ((max L₁ L₂ : ℕ) : ℝ) / (p₂_min : ℝ))))) =
      (D₃ : ℝ) * ((D₁ : ℝ) * (D₂ : ℝ)) + (D₃ : ℝ) * ((D₁ : ℝ) * (P₂.card : ℝ)) +
      (D₃ : ℝ) * ((P₁.card : ℝ) * (D₂ : ℝ)) +
      (D₃ : ℝ) * (((Nat.log 2 D₁ + 1 : ℕ) : ℝ) *
        (4 * (P₁.card : ℝ) * (D₂ : ℝ) +
          2 * Real.sqrt (2 * (r₁ : ℝ) * (P₁.card : ℝ)) *
            ((P₂.card : ℝ) * (1 + ((max L₁ L₂ : ℕ) : ℝ) / (p₂_min : ℝ))))) := by ring
  linarith

/-! ### 2. Halted Sliced 4-Band Subgraph -> Outer-Fiber Pigeonhole -> 4-Way Closure -/

private theorem sliced_fourBand_halted_contradiction
    {β τ_rest θ₁ θ₂ θ₃ θ₄ η_V C_log : ℝ}
    {T_max₄ s₄ n L₁ L₂ L₃ D₄ Δ : ℕ}
    {Z_rest : Finset ℤ} {a₁ a₂ a₃ : ℤ} {P₁ P₂ P₃ P₄ : Finset ℕ}
    {U' : Finset ((ℤ × ℕ) × (ℕ × ℕ))} {G' : Finset (((ℤ × ℕ) × (ℕ × ℕ)) × ℕ)}
    {T' : Finset ((ℕ × ℕ × ℕ) × ℕ)}
    (hClog : 0 < C_log) (hsum : θ₁ + θ₂ + θ₃ + θ₄ = 1)
    (hn : 4 ≤ n) (hL₃ : 1 ≤ L₃) (hZ1 : 1 ≤ Z_rest.card)
    (hZ_le : (Z_rest.card : ℝ) ≤ (n : ℝ) ^ τ_rest)
    (hL123F_le : ((L₁ * L₂ * L₃ * Z_rest.card : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β))
    (hP₁_sub : P₁ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁))
    (hP₂_sub : P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂))
    (hP₃_sub : P₃ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₃))
    (hdisj12 : Disjoint P₁ P₂) (hdisj13 : Disjoint P₁ P₃) (hdisj23 : Disjoint P₂ P₃)
    (hP₁_nd : ∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁)
    (hP₂_nd1 : ∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁) (hP₃_nd : ∀ p ∈ P₃, ¬ (p : ℤ) ∣ a₁)
    (hP₁_ge : (1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ) ≤ (P₁.card : ℝ))
    (hP₂_ge : (1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ) ≤ (P₂.card : ℝ))
    (hP₃_ge : (1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ) ≤ (P₃.card : ℝ))
    (hP₄_ge : (1 / 8) * (n : ℝ) ^ θ₄ / Real.log (n : ℝ) ≤ (P₄.card : ℝ))
    (hP₄_le : (P₄.card : ℝ) ≤ (n : ℝ) ^ θ₄)
    (hl4 : ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hU_sub : U' ⊆ (Z_rest ×ˢ Finset.range L₃) ×ˢ (Finset.range L₁ ×ˢ Finset.range L₂))
    (hT_sub : T' ⊆ (P₁ ×ˢ (P₂ ×ˢ P₃)) ×ˢ P₄)
    (hdeg : ∀ zu ∈ U', (P₄.filter fun p₄ ↦ (zu, p₄) ∈ G').card < 2 * Δ)
    (hwit : ∀ q ∈ T', ∃ zu ∈ U',
      (q.1.1 : ℤ) ∣ (zu.1.1 + a₃ * (zu.1.2 : ℤ)) + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ) ∧
      (q.1.2.1 : ℤ) ∣ (zu.1.1 + a₃ * (zu.1.2 : ℤ)) + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ) ∧
      (q.1.2.2 : ℤ) ∣ (zu.1.1 + a₃ * (zu.1.2 : ℤ)) + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ) ∧
      (zu, q.2) ∈ G')
    (hΔ_pow : (Δ : ℝ) ^ 3 ≤ (s₄ : ℝ) * ((n : ℝ) ^ (-(η_V / 4))) ^ (-3 : ℝ) * (P₄.card : ℝ) ^ 2)
    (hT'_lb : P₁.card * P₂.card * P₃.card * P₄.card ≤
      2 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * T'.card)
    (hV_n : 8 * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + 1) *
        ((s₄ : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 * θ₄ / 3 + η_V / 4)) *
        ((n : ℝ) ^ (θ₄ / 3 - η_V / 2) + 1) <
      (1 / 8) * (n : ℝ) ^ θ₄ / Real.log (n : ℝ))
    (hPig_n : (n : ℝ) ^ (θ₄ / 3 - η_V) + (n : ℝ) ^ τ_rest < (n : ℝ) ^ (θ₄ / 3 - η_V / 2))
    (hPack_n : 343 * (n : ℝ) ^ (2 * β) < (1 / 8) * (n : ℝ) ^ (1 - 2 * θ₄ / 3 - η_V))
    (hM1_n : ∀ (V : ℕ) (cOf : ℕ × ℕ × ℕ → ℤ) (M₁ : Finset (ℕ × ℕ × ℕ)),
      2 ≤ V → (n : ℝ) ^ (θ₄ / 3 - η_V) < ((V - 1 : ℕ) : ℝ) * (Z_rest.card : ℝ) →
      M₁ ⊆ P₁ ×ˢ (P₂ ×ˢ P₃) →
      (∀ e ∈ M₁, V ≤ ((box3 L₁ L₂ L₃).filter fun u ↦
        (e.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
        (e.2.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
        (e.2.2 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)).card) →
      (∀ e ∈ M₁, ¬ IsNonCollinear3 ((box3 L₁ L₂ L₃).filter fun u ↦
        (e.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
        (e.2.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
        (e.2.2 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ))) →
      P₁.card * P₂.card * P₃.card ≤ 16 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * M₁.card → False)
    (hM2_n : ∀ (V : ℕ) (cOf : ℕ × ℕ × ℕ → ℤ) (M₂ : Finset (ℕ × ℕ × ℕ)),
      1 ≤ V → (n : ℝ) ^ (θ₄ / 3 - η_V) < (V : ℝ) * (Z_rest.card : ℝ) →
      M₂ ⊆ P₁ ×ˢ (P₂ ×ˢ P₃) →
      (∀ e ∈ M₂,
        let Se := (box3 L₁ L₂ L₃).filter fun u ↦
          (e.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
          (e.2.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
          (e.2.2 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)
        V ≤ Se.card ∧ IsNonCollinear3 Se ∧
        ∃ (nv : ℤ × ℤ × ℤ) (dv : ℤ), IsPrimVec3 nv ∧ (nv.1 ≠ 0 ∨ nv.2.1 ≠ 0) ∧
          ∀ u ∈ Se, onPlane3 nv dv u) →
      P₁.card * P₂.card * P₃.card ≤ 16 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * M₂.card → False) :
    False := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hF_pos : (0 : ℝ) < (Z_rest.card : ℝ) := by exact_mod_cast hZ1
  have hP₁_pos : 0 < P₁.card := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hP₁_ge)
  have hP₂_pos : 0 < P₂.card := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hP₂_ge)
  have hP₃_pos : 0 < P₃.card := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hP₃_ge)
  have hP₄_pos : 0 < P₄.card := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hP₄_ge)
  let f_sl : (ℤ × ℕ) × (ℕ × ℕ) → ℤ :=
    fun zu ↦ (zu.1.1 + a₃ * (zu.1.2 : ℤ)) + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ)
  obtain ⟨hM_card, hM_mult⟩ := heavy_triples_extract_3d (f := f_sl) hT_sub hdeg hwit
  set M := (P₁ ×ˢ (P₂ ×ˢ P₃)).filter fun e ↦
    T'.card ≤ 2 * (P₁ ×ˢ (P₂ ×ˢ P₃)).card * (P₄.filter fun p₄ ↦ (e, p₄) ∈ T').card
  have hM_sub : M ⊆ P₁ ×ˢ (P₂ ×ˢ P₃) := Finset.filter_subset _ _
  have hM_lb : P₁.card * P₂.card * P₃.card ≤ 4 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * M.card := by
    have hmul : P₁.card * P₂.card * P₃.card * P₄.card ≤
        4 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * M.card * P₄.card := by
      calc P₁.card * P₂.card * P₃.card * P₄.card
          ≤ 2 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * T'.card := hT'_lb
        _ ≤ 2 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * (2 * P₄.card * M.card) :=
            Nat.mul_le_mul_left _ hM_card
        _ = 4 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * M.card * P₄.card := by ring
    exact Nat.le_of_mul_le_mul_right hmul hP₄_pos
  have hΔ_le : (Δ : ℝ) ≤ (s₄ : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 * θ₄ / 3 + η_V / 4) := by
    have h1 : (Δ : ℝ) ^ 3 ≤ (s₄ : ℝ) * (n : ℝ) ^ (2 * θ₄ + 3 * η_V / 4) := by
      have hlam : ((n : ℝ) ^ (-(η_V / 4))) ^ (-3 : ℝ) = (n : ℝ) ^ (3 * η_V / 4) := by
        rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
      have hP2 : (P₄.card : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * θ₄) := by
        have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hP₄_le 2
        rwa [← Real.rpow_natCast ((n : ℝ) ^ θ₄), ← Real.rpow_mul hn_pos.le,
          show θ₄ * ((2 : ℕ) : ℝ) = 2 * θ₄ by ring] at h
      calc (Δ : ℝ) ^ 3
          ≤ (s₄ : ℝ) * (n : ℝ) ^ (3 * η_V / 4) * (P₄.card : ℝ) ^ 2 := by rwa [hlam] at hΔ_pow
        _ ≤ (s₄ : ℝ) * (n : ℝ) ^ (3 * η_V / 4) * (n : ℝ) ^ (2 * θ₄) :=
            mul_le_mul_of_nonneg_left hP2 (by positivity)
        _ = (s₄ : ℝ) * (n : ℝ) ^ (2 * θ₄ + 3 * η_V / 4) := by
            rw [mul_assoc, ← Real.rpow_add hn_pos]; congr 2; ring
    have h3 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast (Δ : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg _),
      show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one,
      Real.mul_rpow (Nat.cast_nonneg _) (by positivity), ← Real.rpow_mul hn_pos.le,
      show (2 * θ₄ + 3 * η_V / 4) * (1 / 3 : ℝ) = 2 * θ₄ / 3 + η_V / 4 by ring] at h3
    exact h3
  set V_tot := ⌊(n : ℝ) ^ (θ₄ / 3 - η_V / 2)⌋₊ + 1
  have hVtot_gt : (n : ℝ) ^ (θ₄ / 3 - η_V / 2) < (V_tot : ℝ) := by
    dsimp only [V_tot]; push_cast; exact Nat.lt_floor_add_one _
  have hVtot_le : (V_tot : ℝ) ≤ (n : ℝ) ^ (θ₄ / 3 - η_V / 2) + 1 := by
    dsimp only [V_tot]; push_cast
    linarith [Nat.floor_le (show (0 : ℝ) ≤ (n : ℝ) ^ (θ₄ / 3 - η_V / 2) by positivity)]
  have hM_tot : ∀ e ∈ M, V_tot ≤
      (((Z_rest ×ˢ Finset.range L₃) ×ˢ (Finset.range L₁ ×ˢ Finset.range L₂)).filter fun zu ↦
        (e.1 : ℤ) ∣ f_sl zu ∧ (e.2.1 : ℤ) ∣ f_sl zu ∧ (e.2.2 : ℤ) ∣ f_sl zu).card := fun e he ↦ by
    set Se_tot := ((Z_rest ×ˢ Finset.range L₃) ×ˢ (Finset.range L₁ ×ˢ Finset.range L₂)).filter
      fun zu ↦ (e.1 : ℤ) ∣ f_sl zu ∧ (e.2.1 : ℤ) ∣ f_sl zu ∧ (e.2.2 : ℤ) ∣ f_sl zu
    have hU_le : (U'.filter fun zu ↦ (e.1 : ℤ) ∣ f_sl zu ∧ (e.2.1 : ℤ) ∣ f_sl zu ∧
        (e.2.2 : ℤ) ∣ f_sl zu).card ≤ Se_tot.card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hU_sub)
    have hP4_bd : P₄.card ≤ 8 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * Δ * Se_tot.card := by
      have hmul : P₁.card * P₂.card * P₃.card * P₄.card ≤
          P₁.card * P₂.card * P₃.card *
            (8 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * Δ * Se_tot.card) := by
        calc P₁.card * P₂.card * P₃.card * P₄.card
            ≤ 2 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * T'.card := hT'_lb
          _ ≤ 2 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) *
                (4 * (P₁.card * P₂.card * P₃.card) * Δ * Se_tot.card) :=
              Nat.mul_le_mul_left _ ((hM_mult e he).trans (Nat.mul_le_mul_left _ hU_le))
          _ = P₁.card * P₂.card * P₃.card *
                (8 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * Δ * Se_tot.card) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (Nat.mul_pos hP₁_pos hP₂_pos) hP₃_pos)
    by_contra hlt; push Not at hlt
    have hP4_r : (P₄.card : ℝ) ≤
        8 * ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ^ (T_max₄ + 1) * (Δ : ℝ) * (V_tot : ℝ) := by
      have h1 : P₄.card ≤ 8 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * Δ * V_tot :=
        hP4_bd.trans (Nat.mul_le_mul_left _ hlt.le)
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
        (Nat.cast_le (α := ℝ)).mpr h1
    have hK4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hl4 (T_max₄ + 1)
    have hprod := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hK4
      (by norm_num : (0 : ℝ) ≤ 8)) hΔ_le (Nat.cast_nonneg _) (by positivity))
      hVtot_le (Nat.cast_nonneg _) (by positivity)
    exact not_lt_of_ge (hP₄_ge.trans (hP4_r.trans hprod)) hV_n
  -- Outer-fiber pigeonhole over Z_rest: extract a single uniform V ≥ 2 and per-triple slice cOf e.
  set V := ⌊(n : ℝ) ^ (θ₄ / 3 - η_V) / (Z_rest.card : ℝ)⌋₊ + 2
  have hV2 : 2 ≤ V := by omega
  have hV1F_gt : (n : ℝ) ^ (θ₄ / 3 - η_V) < ((V - 1 : ℕ) : ℝ) * (Z_rest.card : ℝ) := by
    have hsub : V - 1 = ⌊(n : ℝ) ^ (θ₄ / 3 - η_V) / (Z_rest.card : ℝ)⌋₊ + 1 := by omega
    rw [hsub]; push_cast
    exact (div_lt_iff₀ hF_pos).mp (Nat.lt_floor_add_one _)
  have hVF_gt : (n : ℝ) ^ (θ₄ / 3 - η_V) < (V : ℝ) * (Z_rest.card : ℝ) :=
    hV1F_gt.trans (mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : V - 1 < V)) hF_pos)
  have hV1F_lt_tot : (V - 1) * Z_rest.card < V_tot := by
    have h1 : ((V - 1 : ℕ) : ℝ) * (Z_rest.card : ℝ) ≤
        (n : ℝ) ^ (θ₄ / 3 - η_V) + (n : ℝ) ^ τ_rest := by
      have hsub : V - 1 = ⌊(n : ℝ) ^ (θ₄ / 3 - η_V) / (Z_rest.card : ℝ)⌋₊ + 1 := by omega
      rw [hsub]; push_cast
      have hfl := Nat.floor_le (show (0 : ℝ) ≤ (n : ℝ) ^ (θ₄ / 3 - η_V) / (Z_rest.card : ℝ) by
        positivity)
      have hm := mul_le_mul_of_nonneg_right hfl hF_pos.le
      rw [div_mul_cancel₀ _ hF_pos.ne'] at hm
      linarith
    have hr : (((V - 1) * Z_rest.card : ℕ) : ℝ) < (V_tot : ℝ) := by
      rw [Nat.cast_mul]; exact (h1.trans_lt hPig_n).trans hVtot_gt
    exact_mod_cast hr
  have hex_slice : ∀ e ∈ M, ∃ z ∈ Z_rest, V ≤ ((box3 L₁ L₂ L₃).filter fun u ↦
      (e.1 : ℤ) ∣ z + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
      (e.2.1 : ℤ) ∣ z + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
      (e.2.2 : ℤ) ∣ z + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)).card := by
    intro e he
    set Se_tot := ((Z_rest ×ˢ Finset.range L₃) ×ˢ (Finset.range L₁ ×ˢ Finset.range L₂)).filter
      fun zu ↦ (e.1 : ℤ) ∣ f_sl zu ∧ (e.2.1 : ℤ) ∣ f_sl zu ∧ (e.2.2 : ℤ) ∣ f_sl zu
    have htot_eq : Se_tot.card = ∑ z ∈ Z_rest, ((box3 L₁ L₂ L₃).filter fun u ↦
        (e.1 : ℤ) ∣ z + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
        (e.2.1 : ℤ) ∣ z + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
        (e.2.2 : ℤ) ∣ z + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)).card := by
      let φ : ℤ × (ℕ × ℕ × ℕ) → (ℤ × ℕ) × (ℕ × ℕ) :=
        fun p ↦ ((p.1, p.2.2.2), (p.2.1, p.2.2.1))
      have hφ_inj : Function.Injective φ := fun ⟨z₁, x₁, y₁, w₁⟩ ⟨z₂, x₂, y₂, w₂⟩ h ↦ by
        simp only [φ, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h; rfl
      have hbi : Se_tot = Z_rest.biUnion fun z ↦
          ((box3 L₁ L₂ L₃).filter fun u ↦
            (e.1 : ℤ) ∣ z + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
            (e.2.1 : ℤ) ∣ z + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
            (e.2.2 : ℤ) ∣ z + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)).image
            fun u ↦ φ (z, u) := by
        ext ⟨⟨z, w⟩, ⟨x, y⟩⟩
        simp only [Se_tot, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
          Finset.mem_image, box3, φ, Prod.mk.injEq, f_sl]
        constructor
        · rintro ⟨⟨⟨hz, hw⟩, ⟨hx, hy⟩⟩, h1, h2, h3⟩
          have hrew : z + a₁ * (x : ℤ) + a₂ * (y : ℤ) + a₃ * (w : ℤ) =
              z + a₃ * (w : ℤ) + a₁ * (x : ℤ) + a₂ * (y : ℤ) := by ring
          exact ⟨z, hz, (x, y, w), ⟨⟨hx, hy, hw⟩, hrew ▸ h1, hrew ▸ h2, hrew ▸ h3⟩,
            ⟨rfl, rfl⟩, rfl, rfl⟩
        · rintro ⟨z', hz', ⟨x', y', w'⟩, ⟨⟨hx', hy', hw'⟩, h1, h2, h3⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
          have hrew : z' + a₃ * (w' : ℤ) + a₁ * (x' : ℤ) + a₂ * (y' : ℤ) =
              z' + a₁ * (x' : ℤ) + a₂ * (y' : ℤ) + a₃ * (w' : ℤ) := by ring
          exact ⟨⟨⟨hz', hw'⟩, ⟨hx', hy'⟩⟩, hrew ▸ h1, hrew ▸ h2, hrew ▸ h3⟩
      rw [hbi, Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun z _ ↦
          Finset.card_image_of_injective _ fun u v h ↦ (Prod.mk.inj (hφ_inj h)).2
      · intro z₁ _ z₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨u₁, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨u₂, _, heq⟩
        exact hne (Prod.mk.inj (hφ_inj heq)).1.symm
    by_contra hall; push Not at hall
    have hsum_le : Se_tot.card ≤ Z_rest.card * (V - 1) := by
      rw [htot_eq]
      calc ∑ z ∈ Z_rest, _
          ≤ ∑ _z ∈ Z_rest, (V - 1) := Finset.sum_le_sum fun z hz ↦ by
              have := hall z hz; omega
        _ = Z_rest.card * (V - 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hge := hM_tot e he
    nlinarith
  let cOf : ℕ × ℕ × ℕ → ℤ := fun e ↦ if he : e ∈ M then (hex_slice e he).choose else 0
  have hM_sol : ∀ e ∈ M, V ≤ ((box3 L₁ L₂ L₃).filter fun u ↦
      (e.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
      (e.2.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
      (e.2.2 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)).card := by
    intro e he
    have hc : cOf e = (hex_slice e he).choose := by simp only [cOf, he, dite_true]
    rw [hc]; exact (hex_slice e he).choose_spec.2
  -- Helper: every e ∈ M has m = e.1 * e.2.1 * e.2.2 coprime to a₁ and V * m > 343 * L₁ * L₂ * L₃.
  have hM_cop_pack : ∀ e ∈ M,
      let m := e.1 * e.2.1 * e.2.2
      Nat.Coprime m a₁.natAbs ∧ IsCoprime (m : ℤ) a₁ ∧
      ((box3 L₁ L₂ L₃).filter fun u ↦
        (e.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
        (e.2.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
        (e.2.2 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)) =
        ((box3 L₁ L₂ L₃).filter fun u ↦
          (m : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)) ∧
      343 * (L₁ * L₂ * L₃) < V * m := fun e he ↦ by
    rcases Finset.mem_product.mp (hM_sub he) with ⟨hp1, hp23⟩
    rcases Finset.mem_product.mp hp23 with ⟨hp2, hp3⟩
    have hpr1 := mem_scaledPrimeBand_prime (hP₁_sub hp1)
    have hpr2 := mem_scaledPrimeBand_prime (hP₂_sub hp2)
    have hpr3 := mem_scaledPrimeBand_prime (hP₃_sub hp3)
    have hne12 : e.1 ≠ e.2.1 := fun h ↦ Finset.disjoint_left.mp hdisj12 hp1 (h ▸ hp2)
    have hne13 : e.1 ≠ e.2.2 := fun h ↦ Finset.disjoint_left.mp hdisj13 hp1 (h ▸ hp3)
    have hne23 : e.2.1 ≠ e.2.2 := fun h ↦ Finset.disjoint_left.mp hdisj23 hp2 (h ▸ hp3)
    have hc12 : IsCoprime (e.1 : ℤ) (e.2.1 : ℤ) :=
      ((Nat.coprime_primes hpr1 hpr2).mpr hne12).isCoprime
    have hc13 : IsCoprime (e.1 : ℤ) (e.2.2 : ℤ) :=
      ((Nat.coprime_primes hpr1 hpr3).mpr hne13).isCoprime
    have hc23 : IsCoprime (e.2.1 : ℤ) (e.2.2 : ℤ) :=
      ((Nat.coprime_primes hpr2 hpr3).mpr hne23).isCoprime
    have hcop_nat : Nat.Coprime (e.1 * e.2.1 * e.2.2) a₁.natAbs :=
      ((hpr1.coprime_iff_not_dvd.mpr fun h ↦ hP₁_nd _ hp1 (Int.ofNat_dvd_left.mpr h)).mul_left
        (hpr2.coprime_iff_not_dvd.mpr fun h ↦ hP₂_nd1 _ hp2 (Int.ofNat_dvd_left.mpr h))).mul_left
        (hpr3.coprime_iff_not_dvd.mpr fun h ↦ hP₃_nd _ hp3 (Int.ofNat_dvd_left.mpr h))
    have hcop_int : IsCoprime ((e.1 * e.2.1 * e.2.2 : ℕ) : ℤ) a₁ := by
      have h := hcop_nat.isCoprime
      rcases Int.natAbs_eq a₁ with ha | ha
      · rw [ha]; exact h
      · rw [ha]; exact h.neg_right
    have heq_set : ((box3 L₁ L₂ L₃).filter fun u ↦
        (e.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
        (e.2.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
        (e.2.2 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)) =
        ((box3 L₁ L₂ L₃).filter fun u ↦
          ((e.1 * e.2.1 * e.2.2 : ℕ) : ℤ) ∣
            cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)) := by
      ext u; simp only [Finset.mem_filter, Nat.cast_mul]
      refine and_congr_right fun _ ↦ ⟨fun ⟨h1, h2, h3⟩ ↦
        (hc13.mul_left hc23).mul_dvd (hc12.mul_dvd h1 h2) h3, fun h ↦
        ⟨dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) h,
         dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) h,
         dvd_trans (dvd_mul_left _ _) h⟩⟩
    have hgt1 := mem_scaledPrimeBand_gt (hP₁_sub hp1)
    have hgt2 := mem_scaledPrimeBand_gt (hP₂_sub hp2)
    have hgt3 := mem_scaledPrimeBand_gt (hP₃_sub hp3)
    have hVFm_gt : (1 / 8 : ℝ) * (n : ℝ) ^ (1 - 2 * θ₄ / 3 - η_V) <
        ((V * (e.1 * e.2.1 * e.2.2) : ℕ) : ℝ) * (Z_rest.card : ℝ) := by
      have hm := mul_lt_mul'' hVF_gt
        (mul_lt_mul'' (mul_lt_mul'' hgt1 hgt2 (by positivity) (by positivity))
          hgt3 (by positivity) (by positivity))
        (by positivity) (by positivity)
      have hrew : ((V : ℝ) * (Z_rest.card : ℝ)) * ((e.1 : ℝ) * (e.2.1 : ℝ) * (e.2.2 : ℝ)) =
          ((V * (e.1 * e.2.1 * e.2.2) : ℕ) : ℝ) * (Z_rest.card : ℝ) := by push_cast; ring
      rw [hrew] at hm
      refine lt_of_eq_of_lt ?_ hm
      rw [show (n : ℝ) ^ (θ₄ / 3 - η_V) * ((1 / 2 : ℝ) * (n : ℝ) ^ θ₁ *
          ((1 / 2 : ℝ) * (n : ℝ) ^ θ₂) * ((1 / 2 : ℝ) * (n : ℝ) ^ θ₃)) =
        (1 / 8 : ℝ) * ((n : ℝ) ^ (θ₄ / 3 - η_V) * (n : ℝ) ^ θ₁ * (n : ℝ) ^ θ₂ * (n : ℝ) ^ θ₃) by
          ring, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      congr 2; linarith
    have hL_r : ((343 * (L₁ * L₂ * L₃) : ℕ) : ℝ) * (Z_rest.card : ℝ) <
        ((V * (e.1 * e.2.1 * e.2.2) : ℕ) : ℝ) * (Z_rest.card : ℝ) := by
      have hrew : ((343 * (L₁ * L₂ * L₃) : ℕ) : ℝ) * (Z_rest.card : ℝ) =
          343 * ((L₁ * L₂ * L₃ * Z_rest.card : ℕ) : ℝ) := by push_cast; ring
      rw [hrew]
      exact (mul_le_mul_of_nonneg_left hL123F_le (by norm_num)).trans_lt (hPack_n.trans hVFm_gt)
    exact ⟨hcop_nat, hcop_int, heq_set, Nat.cast_lt.mp (lt_of_mul_lt_mul_right hL_r hF_pos.le)⟩
  -- Branch M₀ = ∅: no e ∈ M can be non-coplanar.
  have hM_cop : ∀ e ∈ M, ¬ IsNonCoplanar3 ((box3 L₁ L₂ L₃).filter fun u ↦
      (e.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
      (e.2.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
      (e.2.2 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)) :=
      fun e he hnc ↦ by
    obtain ⟨_, hcop_int, heq_set, hVm_gt⟩ := hM_cop_pack e he
    have hV_le := hM_sol e he
    rw [heq_set] at hnc hV_le
    have hpack := branch_M0_packing_bound hcop_int hnc
    have := (Nat.mul_le_mul_right _ hV_le).trans hpack
    omega
  -- Split M into M₁ (collinear) and M₂ (coplanar non-collinear); M₂_horiz is packed out.
  set M₁ := M.filter fun e ↦ ¬ IsNonCollinear3 ((box3 L₁ L₂ L₃).filter fun u ↦
    (e.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
    (e.2.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
    (e.2.2 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ))
  set M₂ := M.filter fun e ↦ IsNonCollinear3 ((box3 L₁ L₂ L₃).filter fun u ↦
    (e.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
    (e.2.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
    (e.2.2 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ))
  have hM_split : M.card ≤ M₁.card + M₂.card := by
    have hsub : M ⊆ M₁ ∪ M₂ := fun e he ↦ by
      by_cases hnc : IsNonCollinear3 ((box3 L₁ L₂ L₃).filter fun u ↦
          (e.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
          (e.2.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
          (e.2.2 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, hnc⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hnc⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  by_cases hM1_big : M.card ≤ 2 * M₁.card
  · exact hM1_n V cOf M₁ hV2 hV1F_gt
      ((Finset.filter_subset _ _).trans hM_sub)
      (fun e he ↦ hM_sol e (Finset.mem_filter.mp he).1)
      (fun e he ↦ (Finset.mem_filter.mp he).2)
      (hM_lb.trans (calc 4 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * M.card
          ≤ 4 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * (2 * M₁.card) :=
            Nat.mul_le_mul_left _ hM1_big
        _ = 8 * ((Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * M₁.card) := by ring
        _ ≤ 16 * ((Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * M₁.card) :=
            Nat.mul_le_mul_right _ (by decide)
        _ = 16 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * M₁.card := by ring))
  · have hM2_big : M.card ≤ 2 * M₂.card := by omega
    have hM2_spec : ∀ e ∈ M₂,
        let Se := (box3 L₁ L₂ L₃).filter fun u ↦
          (e.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
          (e.2.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
          (e.2.2 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)
        V ≤ Se.card ∧ IsNonCollinear3 Se ∧
        ∃ (nv : ℤ × ℤ × ℤ) (dv : ℤ), IsPrimVec3 nv ∧ (nv.1 ≠ 0 ∨ nv.2.1 ≠ 0) ∧
          ∀ u ∈ Se, onPlane3 nv dv u := fun e he ↦ by
      rcases Finset.mem_filter.mp he with ⟨heM, hnc⟩
      refine ⟨hM_sol e heM, hnc, ?_⟩
      obtain ⟨nv, dv, hprim, hon⟩ := exists_plane_of_coplanar3 hnc (hM_cop e heM)
      refine ⟨nv, dv, hprim, ?_, hon⟩
      by_contra hhoriz; push Not at hhoriz
      have hn3_pos : 0 < nv.2.2 := by
        rcases hprim.2 with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> omega
      have hn3_eq1 : nv.2.2 = 1 := by
        have hg := hprim.1
        rw [hhoriz.1, hhoriz.2] at hg
        simp only [Int.natAbs_zero, Nat.gcd_zero_left] at hg; omega
      set Se := (box3 L₁ L₂ L₃).filter fun u ↦
        (e.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
        (e.2.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
        (e.2.2 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)
      have hSe_pos : 0 < Se.card := lt_of_lt_of_le (by omega) (hM_sol e heM)
      obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hSe_pos
      obtain ⟨hcop_nat, _, heq_set, hVm_gt⟩ := hM_cop_pack e heM
      have hSe_sub : Se ⊆ (box3 L₁ L₂ L₃).filter fun u ↦
          u.2.2 = u₀.2.2 ∧
          ((e.1 * e.2.1 * e.2.2 : ℕ) : ℤ) ∣
            cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) := fun u hu ↦ by
        have hu' : u ∈ (box3 L₁ L₂ L₃).filter fun u ↦
            ((e.1 * e.2.1 * e.2.2 : ℕ) : ℤ) ∣
              cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) := by
          rwa [← heq_set]
        have hz1 := hon u hu; have hz0 := hon u₀ hu₀
        unfold onPlane3 at hz1 hz0; rw [hhoriz.1, hhoriz.2, hn3_eq1] at hz1 hz0
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu').1, by omega,
          (Finset.mem_filter.mp hu').2⟩
      have hpack := branch_M2_horiz_packing_bound hcop_nat hSe_sub hnc
      have hL12_le : 4 * (L₁ * L₂) ≤ 343 * (L₁ * L₂ * L₃) := by
        have h1 : L₁ * L₂ ≤ L₁ * L₂ * L₃ := Nat.le_mul_of_pos_right _ (by omega)
        calc 4 * (L₁ * L₂) ≤ 4 * (L₁ * L₂ * L₃) := Nat.mul_le_mul_left 4 h1
          _ ≤ 343 * (L₁ * L₂ * L₃) := Nat.mul_le_mul_right _ (by decide)
      have := (Nat.mul_le_mul_right _ (hM_sol e heM)).trans (hpack.trans hL12_le)
      omega
    exact hM2_n V cOf M₂ (by omega) hVF_gt
      ((Finset.filter_subset _ _).trans hM_sub) hM2_spec
      (hM_lb.trans (calc 4 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * M.card
          ≤ 4 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * (2 * M₂.card) :=
            Nat.mul_le_mul_left _ hM2_big
        _ = 8 * ((Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * M₂.card) := by ring
        _ ≤ 16 * ((Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * M₂.card) :=
            Nat.mul_le_mul_right _ (by decide)
        _ = 16 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * M₂.card := by ring))

/-- Fixed-`n` instantiation of the sliced-2D potential drop and Branch `M₁`/`M₂` elimination. -/
private theorem sliced_fourBand_fixed_n_contradiction
    {α β τ₃ τ_rest θ₁ θ₂ θ₃ θ₄ η_V C_log γ_cap C_cap : ℝ} {T_max₄ s₄ r₁ n : ℕ}
    {Z_rest : Finset ℤ} {L₁ L₂ L₃ H D₁ D₂ D₃ D₄ : ℕ} {a₁ a₂ a₃ : ℤ}
    {P₁ P₂ P₃ P₄ : Finset ℕ}
    (hClog : 0 < C_log)
    (hθ₃_pos : 0 < θ₃) (hθ₁_pos : 0 < θ₁) (hθ₂_pos : 0 < θ₂)
    (hsum : θ₁ + θ₂ + θ₃ + θ₄ = 1)
    (hCcap_nn : 0 ≤ C_cap)
    (hγ_eq : γ_cap = max (max (3 * α) (θ₁ + θ₃ + α))
      (max (max (2 * α + θ₂) (θ₁ + 2 * α)) (α + θ₁ / 2 + θ₂)))
    (hCcap_eq : C_cap = (3 / θ₁) * (3 / θ₂) * (3 / θ₃) + (3 / θ₂) +
      (3 / θ₃) * ((3 / θ₁) * (3 / θ₂) + (3 / θ₁) + (3 / θ₂) +
        C_log * (4 * (3 / θ₂) + 4 * Real.sqrt (2 * (r₁ : ℝ)))))
    (hn : 4 ≤ n) (hlog1 : 1 ≤ Real.log (n : ℝ))
    (hml : (n : ℝ) ^ β < (1 / 2) * (n : ℝ) ^ θ₂)
    (hhalt_n : (n : ℝ) ^ (2 * β) * ((3 / θ₄) * (n : ℝ) ^ α) * ((n : ℝ) ^ (-(η_V / 4))) ^ T_max₄ < 1)
    (hSurv_n : 2 * (n : ℝ) ^ (τ₃ + τ_rest) * (C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap + 1) *
        (T_max₄ : ℝ) * (C_log * Real.log (n : ℝ)) ^ T_max₄ <
      ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
      ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)) *
      ((1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ)))
    (hV_n : 8 * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + 1) *
        ((s₄ : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 * θ₄ / 3 + η_V / 4)) *
        ((n : ℝ) ^ (θ₄ / 3 - η_V / 2) + 1) <
      (1 / 8) * (n : ℝ) ^ θ₄ / Real.log (n : ℝ))
    (hPig_n : (n : ℝ) ^ (θ₄ / 3 - η_V) + (n : ℝ) ^ τ_rest < (n : ℝ) ^ (θ₄ / 3 - η_V / 2))
    (hPack_n : 343 * (n : ℝ) ^ (2 * β) < (1 / 8) * (n : ℝ) ^ (1 - 2 * θ₄ / 3 - η_V))
    (hs4_n : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ 2 * (n : ℝ) ^ (2 * β) →
      ((scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₄)).filter fun p ↦ p ∣ m).card ≤ s₄)
    (hr1_n : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ 1 * (n : ℝ) ^ β →
      ((scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁)).filter fun p ↦ p ∣ m).card ≤ r₁)
    (hD₁_le : (D₁ : ℝ) ≤ (3 / θ₁) * (n : ℝ) ^ α)
    (hD₂_le : (D₂ : ℝ) ≤ (3 / θ₂) * (n : ℝ) ^ α)
    (hD₃_le : (D₃ : ℝ) ≤ (3 / θ₃) * (n : ℝ) ^ α)
    (hD₄_le : (D₄ : ℝ) ≤ (3 / θ₄) * (n : ℝ) ^ α)
    (hl1 : ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hl4 : ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hP₁_sub : P₁ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁))
    (hP₂_sub : P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂))
    (hP₃_sub : P₃ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₃))
    (hP₄_sub : P₄ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₄))
    (hdisj12 : Disjoint P₁ P₂) (hdisj13 : Disjoint P₁ P₃) (hdisj23 : Disjoint P₂ P₃)
    (hP₁_na1 : ∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁) (hP₂_na1 : ∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁)
    (hP₃_na1 : ∀ p ∈ P₃, ¬ (p : ℤ) ∣ a₁) (hP₄_na1 : ∀ p ∈ P₄, ¬ (p : ℤ) ∣ a₁)
    (hP₁_ge : (1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ) ≤ (P₁.card : ℝ))
    (hP₁_le : (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁)
    (hP₂_ge : (1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ) ≤ (P₂.card : ℝ))
    (hP₂_le : (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂)
    (hP₃_ge : (1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ) ≤ (P₃.card : ℝ))
    (hP₃_le : (P₃.card : ℝ) ≤ (n : ℝ) ^ θ₃)
    (hP₄_ge : (1 / 8) * (n : ℝ) ^ θ₄ / Real.log (n : ℝ) ≤ (P₄.card : ℝ))
    (hP₄_le : (P₄.card : ℝ) ≤ (n : ℝ) ^ θ₄)
    (hcap_du : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ 8 * (n : ℝ) ^ (2 : ℕ) * Real.exp ((n : ℝ) ^ α) →
      (P₁.filter fun p ↦ p ∣ m).card ≤ D₁ ∧ (P₂.filter fun p ↦ p ∣ m).card ≤ D₂ ∧
      (P₃.filter fun p ↦ p ∣ m).card ≤ D₃)
    (hcap4_raw : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ 1 * Real.exp ((n : ℝ) ^ α) →
      ((scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₄)).filter fun p ↦ p ∣ m).card ≤ D₄)
    (hZ1 : 1 ≤ Z_rest.card) (hZ_le : (Z_rest.card : ℝ) ≤ (n : ℝ) ^ τ_rest)
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hL₃ : 1 ≤ L₃)
    (hH_exp : (H : ℝ) ≤ Real.exp ((n : ℝ) ^ α))
    (hL₁_le : (L₁ : ℝ) ≤ (n : ℝ) ^ β) (hL₂_le : (L₂ : ℝ) ≤ (n : ℝ) ^ β)
    (hL₃_le : (L₃ : ℝ) ≤ (n : ℝ) ^ τ₃)
    (hL123F_le : ((L₁ * L₂ * L₃ * Z_rest.card : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β))
    (hB_val : ∀ z ∈ Z_rest, ∀ u ∈ box3 L₁ L₂ L₃,
      0 < z + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
        z + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ≤ H)
    (hcov_i : ∀ i : ℕ, 1 ≤ i → i ≤ n →
      ∃ z ∈ Z_rest, ∃ u ∈ box3 L₁ L₂ L₃,
        (i : ℤ) ∣ z + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ))
    (hM1_n : ∀ (V : ℕ) (cOf : ℕ × ℕ × ℕ → ℤ) (M₁ : Finset (ℕ × ℕ × ℕ)),
      2 ≤ V → (n : ℝ) ^ (θ₄ / 3 - η_V) < ((V - 1 : ℕ) : ℝ) * (Z_rest.card : ℝ) →
      M₁ ⊆ P₁ ×ˢ (P₂ ×ˢ P₃) →
      (∀ e ∈ M₁, V ≤ ((box3 L₁ L₂ L₃).filter fun u ↦
        (e.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
        (e.2.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
        (e.2.2 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)).card) →
      (∀ e ∈ M₁, ¬ IsNonCollinear3 ((box3 L₁ L₂ L₃).filter fun u ↦
        (e.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
        (e.2.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
        (e.2.2 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ))) →
      P₁.card * P₂.card * P₃.card ≤ 16 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * M₁.card → False)
    (hM2_n : ∀ (V : ℕ) (cOf : ℕ × ℕ × ℕ → ℤ) (M₂ : Finset (ℕ × ℕ × ℕ)),
      1 ≤ V → (n : ℝ) ^ (θ₄ / 3 - η_V) < (V : ℝ) * (Z_rest.card : ℝ) →
      M₂ ⊆ P₁ ×ˢ (P₂ ×ˢ P₃) →
      (∀ e ∈ M₂,
        let Se := (box3 L₁ L₂ L₃).filter fun u ↦
          (e.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
          (e.2.1 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
          (e.2.2 : ℤ) ∣ cOf e + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)
        V ≤ Se.card ∧ IsNonCollinear3 Se ∧
        ∃ (nv : ℤ × ℤ × ℤ) (dv : ℤ), IsPrimVec3 nv ∧ (nv.1 ≠ 0 ∨ nv.2.1 ≠ 0) ∧
          ∀ u ∈ Se, onPlane3 nv dv u) →
      P₁.card * P₂.card * P₃.card ≤ 16 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * M₂.card → False) :
    False := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  set Z := Z_rest ×ˢ Finset.range L₃
  set B₂ := Finset.range L₁ ×ˢ Finset.range L₂
  let f_sl : (ℤ × ℕ) × (ℕ × ℕ) → ℤ :=
    fun zu ↦ (zu.1.1 + a₃ * (zu.1.2 : ℤ)) + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ)
  have hcap₄_sl : ∀ z ∈ Z, ∀ u ∈ B₂, (P₄.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f_sl (z, u)).card ≤ D₄ := by
    intro z hz u hu
    rcases Finset.mem_product.mp hz with ⟨hzr, hw⟩
    rcases Finset.mem_product.mp hu with ⟨hx, hy⟩
    have hu3 : (u.1, u.2, z.2) ∈ box3 L₁ L₂ L₃ :=
      Finset.mem_product.mpr ⟨hx, Finset.mem_product.mpr ⟨hy, hw⟩⟩
    have hv := hB_val z.1 hzr (u.1, u.2, z.2) hu3
    dsimp only at hv
    have hrew : f_sl (z, u) = z.1 + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) + a₃ * (z.2 : ℤ) := by
      dsimp only [f_sl]; ring
    have heq : (P₄.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f_sl (z, u)) =
        P₄.filter fun p ↦ p ∣ (f_sl (z, u)).natAbs := by
      ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
    rw [heq]
    refine (Finset.card_le_card (Finset.filter_subset_filter _ hP₄_sub)).trans
      (hcap4_raw _ (by omega) ?_)
    rw [one_mul]; exact (Nat.cast_le.mpr (by omega : (f_sl (z, u)).natAbs ≤ H)).trans hH_exp
  have hL12_le : ((L₁ * L₂ : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β) := by
    have hnat : L₁ * L₂ ≤ L₁ * L₂ * L₃ * Z_rest.card :=
      (Nat.le_mul_of_pos_right _ (by omega : 0 < L₃)).trans
        (Nat.le_mul_of_pos_right _ (by omega : 0 < Z_rest.card))
    exact (Nat.cast_le.mpr hnat).trans hL123F_le
  have htriple_sl : ∀ z ∈ Z, ∀ u ∈ B₂, ∀ v ∈ B₂, ∀ w ∈ B₂, det2 u v w ≠ 0 →
      (P₄.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f_sl (z, u) ∧ (p : ℤ) ∣ f_sl (z, v) ∧
        (p : ℤ) ∣ f_sl (z, w)).card ≤ s₄ := fun z _ u hu v hv w hw hdet ↦
    noncollinear_det2_divisors_le
      (fun p hp ↦ mem_scaledPrimeBand_prime (hP₄_sub hp)) hP₄_na1
      (fun m hm0 hmle ↦ (Finset.card_le_card (Finset.filter_subset_filter _ hP₄_sub)).trans
        (hs4_n m hm0 ((Nat.cast_le.mpr hmle).trans (by
          rw [Nat.cast_mul, Nat.cast_ofNat]
          exact mul_le_mul_of_nonneg_left hL12_le (by norm_num)))))
      hu hv hw hdet
  set p₂_min := ⌊(1 / 2 : ℝ) * (n : ℝ) ^ θ₂⌋₊ + 1
  have hp₂_gt : (1 / 2 : ℝ) * (n : ℝ) ^ θ₂ < (p₂_min : ℝ) := by
    dsimp only [p₂_min]; push_cast; exact Nat.lt_floor_add_one _
  have hmax_lt : max L₁ L₂ < p₂_min := by
    have hmax_r : ((max L₁ L₂ : ℕ) : ℝ) ≤ (n : ℝ) ^ β := by
      rw [Nat.cast_max]; exact max_le hL₁_le hL₂_le
    exact_mod_cast (hmax_r.trans_lt hml).trans hp₂_gt
  set C_line := ⌊C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap⌋₊
  have hline_sl : ∀ z ∈ Z, ∀ ℓ : (ℤ × ℤ) × ℤ, IsPrimDir ℓ.1 →
      ((P₁ ×ˢ (P₂ ×ˢ P₃)).filter fun e ↦
        ∃ u ∈ B₂.filter (onLine ℓ),
          (e.1 : ℤ) ∣ f_sl (z, u) ∧ (e.2.1 : ℤ) ∣ f_sl (z, u) ∧
            (e.2.2 : ℤ) ∣ f_sl (z, u)).card ≤ C_line := by
    intro z hz ℓ hprimℓ
    rcases Finset.mem_product.mp hz with ⟨hzr, hw⟩
    have hcapH : ∀ m : ℕ, 0 < m → m ≤ H →
        (P₁.filter fun p ↦ p ∣ m).card ≤ D₁ ∧ (P₂.filter fun p ↦ p ∣ m).card ≤ D₂ ∧
        (P₃.filter fun p ↦ p ∣ m).card ≤ D₃ := fun m hm0 hmH ↦ by
      refine hcap_du m hm0 ?_
      have h1 : (m : ℝ) ≤ (H : ℝ) := by exact_mod_cast hmH
      have h8 : (1 : ℝ) ≤ 8 * (n : ℝ) ^ (2 : ℕ) := by
        have : (1 : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := one_le_pow₀ h1n; linarith
      exact h1.trans (hH_exp.trans (le_mul_of_one_le_left (Real.exp_nonneg _) h8))
    have hr1_t : ∀ t : ℕ, 0 < t → t < max L₁ L₂ → (P₁.filter fun p ↦ p ∣ t).card ≤ r₁ := by
      intro t ht0 htlt
      have hmax_r : ((max L₁ L₂ : ℕ) : ℝ) ≤ 1 * (n : ℝ) ^ β := by
        rw [one_mul, Nat.cast_max]; exact max_le hL₁_le hL₂_le
      exact (Finset.card_le_card (Finset.filter_subset_filter _ hP₁_sub)).trans
        (hr1_n t ht0 ((Nat.cast_le.mpr htlt.le).trans hmax_r))
    have hval_z : ∀ u ∈ B₂, 0 < (z.1 + a₃ * (z.2 : ℤ)) + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ∧
        (z.1 + a₃ * (z.2 : ℤ)) + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ≤ H := fun u hu ↦ by
      rcases Finset.mem_product.mp hu with ⟨hx, hy⟩
      have hu3 : (u.1, u.2, z.2) ∈ box3 L₁ L₂ L₃ :=
        Finset.mem_product.mpr ⟨hx, Finset.mem_product.mpr ⟨hy, hw⟩⟩
      have hv := hB_val z.1 hzr (u.1, u.2, z.2) hu3
      have hrew : (z.1 + a₃ * (z.2 : ℤ)) + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) =
          z.1 + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) + a₃ * (z.2 : ℤ) := by ring
      rwa [hrew]
    have hlc := line_triple_capacity_bound (D₁ := D₁) (D₂ := D₂) (D₃ := D₃) (p₂_min := p₂_min)
      (r₁ := r₁) (c := z.1 + a₃ * (z.2 : ℤ)) hL₁ hL₂ (Nat.succ_pos _) hmax_lt hprimℓ
      (fun p hp ↦ mem_scaledPrimeBand_prime (hP₁_sub hp))
      (fun p hp ↦ mem_scaledPrimeBand_prime (hP₂_sub hp))
      (fun p hp ↦ Nat.succ_le_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hP₂_sub hp)).1).1)
      hval_z
      (fun m hm0 hmH ↦ (hcapH m hm0 hmH).1)
      (fun m hm0 hmH ↦ (hcapH m hm0 hmH).2.1)
      (fun m hm0 hmH ↦ (hcapH m hm0 hmH).2.2)
      hr1_t
    have hreal := line_triple_cap_real_bound (r₁ := r₁) hn hlog1 hθ₁_pos hθ₂_pos hθ₃_pos
      (Nat.succ_pos _) hmax_lt hP₁_le hP₂_le hP₃_le hD₁_le hD₂_le hD₃_le hl1
    rw [← hCcap_eq, ← hγ_eq] at hreal
    exact Nat.le_floor (hlc.trans hreal)
  have hcov₀ : ∀ q ∈ (P₁ ×ˢ (P₂ ×ˢ P₃)) ×ˢ P₄,
      ∃ zu ∈ Z ×ˢ B₂, (q.1.1 : ℤ) ∣ f_sl zu ∧ (q.1.2.1 : ℤ) ∣ f_sl zu ∧
        (q.1.2.2 : ℤ) ∣ f_sl zu ∧ (q.2 : ℤ) ∣ f_sl zu := by
    intro q hq
    rcases Finset.mem_product.mp hq with ⟨h123, hp4⟩
    rcases Finset.mem_product.mp h123 with ⟨hp1, h23⟩
    rcases Finset.mem_product.mp h23 with ⟨hp2, hp3⟩
    have hpr1 := mem_scaledPrimeBand_prime (hP₁_sub hp1)
    have hpr2 := mem_scaledPrimeBand_prime (hP₂_sub hp2)
    have hpr3 := mem_scaledPrimeBand_prime (hP₃_sub hp3)
    have hpr4 := mem_scaledPrimeBand_prime (hP₄_sub hp4)
    have hprod_le : q.1.1 * q.1.2.1 * q.1.2.2 * q.2 ≤ n := by
      have hle_r : ((q.1.1 * q.1.2.1 * q.1.2.2 * q.2 : ℕ) : ℝ) ≤ (n : ℝ) := by
        push_cast
        have hm := mul_le_mul (mul_le_mul (mul_le_mul
          (mem_scaledPrimeBand_le (by positivity) (hP₁_sub hp1))
          (mem_scaledPrimeBand_le (by positivity) (hP₂_sub hp2))
          (by positivity) (by positivity))
          (mem_scaledPrimeBand_le (by positivity) (hP₃_sub hp3)) (by positivity) (by positivity))
          (mem_scaledPrimeBand_le (by positivity) (hP₄_sub hp4)) (by positivity) (by positivity)
        refine hm.trans_eq ?_
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
          hsum, Real.rpow_one]
      exact_mod_cast hle_r
    obtain ⟨z, hz, u, hu, hd⟩ := hcov_i (q.1.1 * q.1.2.1 * q.1.2.2 * q.2)
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hpr1.pos hpr2.pos) hpr3.pos) hpr4.pos) hprod_le
    rcases Finset.mem_product.mp hu with ⟨hx, hyw⟩
    rcases Finset.mem_product.mp hyw with ⟨hy, hw⟩
    have hrew : f_sl ((z, u.2.2), (u.1, u.2.1)) =
        z + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) := by dsimp only [f_sl]; ring
    rw [← hrew, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at hd
    exact ⟨((z, u.2.2), (u.1, u.2.1)),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hz, hw⟩, Finset.mem_product.mpr ⟨hx, hy⟩⟩,
      dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) hd,
      dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) hd,
      dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hd,
      dvd_trans (dvd_mul_left _ _) hd⟩
  have hhalt_sl : (((Z ×ˢ B₂).card * D₄ : ℕ) : ℝ) * ((n : ℝ) ^ (-(η_V / 4))) ^ T_max₄ < 1 := by
    have hcard : (Z ×ˢ B₂).card = L₁ * L₂ * L₃ * Z_rest.card := by
      simp only [Z, B₂, Finset.card_product, Finset.card_range]; ring
    rw [hcard, Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul hL123F_le hD₄_le (Nat.cast_nonneg _) (by positivity)) (by positivity)).trans_lt
      hhalt_n
  have hP₄_pos : 0 < P₄.card := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hP₄_ge)
  have hsurv_half : 2 * (Z.card * C_line * T_max₄ * (Nat.log 2 D₄ + 1) ^ T_max₄) <
      P₁.card * P₂.card * P₃.card := by
    have hZcard_r : (Z.card : ℝ) ≤ (n : ℝ) ^ (τ₃ + τ_rest) := by
      have hcard : Z.card = Z_rest.card * L₃ := by
        simp only [Z, Finset.card_product, Finset.card_range]
      rw [hcard, Nat.cast_mul]
      have hm := mul_le_mul hZ_le hL₃_le (by positivity) (by positivity)
      rw [← Real.rpow_add hn_pos, add_comm] at hm; exact hm
    have hCl_r : (C_line : ℝ) ≤ C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap + 1 :=
      (Nat.floor_le (by positivity)).trans (by linarith)
    have hK4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hl4 T_max₄
    have hLHS : ((2 * (Z.card * C_line * T_max₄ * (Nat.log 2 D₄ + 1) ^ T_max₄) : ℕ) : ℝ) ≤
        2 * (n : ℝ) ^ (τ₃ + τ_rest) * (C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap + 1) *
          (T_max₄ : ℝ) * (C_log * Real.log (n : ℝ)) ^ T_max₄ := by
      push_cast
      have h1 := mul_le_mul
        (mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hZcard_r (by norm_num : (0 : ℝ) ≤ 2)) hCl_r
            (by positivity) (by positivity))
          (Nat.cast_nonneg T_max₄))
        hK4 (by positivity) (by positivity)
      simpa only [mul_assoc, Nat.cast_add, Nat.cast_one] using h1
    have hRHS : ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
        ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)) *
        ((1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ)) ≤
        ((P₁.card * P₂.card * P₃.card : ℕ) : ℝ) := by
      push_cast
      exact mul_le_mul (mul_le_mul hP₁_ge hP₂_ge (by positivity) (Nat.cast_nonneg _)) hP₃_ge
        (by positivity) (by positivity)
    exact_mod_cast (hLHS.trans_lt hSurv_n).trans_le hRHS
  have hsurv_4 : Z.card * P₄.card * C_line * T_max₄ * (Nat.log 2 D₄ + 1) ^ T_max₄ <
      P₁.card * P₂.card * P₃.card * P₄.card := by
    have h1 := Nat.mul_lt_mul_of_pos_right hsurv_half hP₄_pos
    have h2 : Z.card * P₄.card * C_line * T_max₄ * (Nat.log 2 D₄ + 1) ^ T_max₄ ≤
        2 * (Z.card * C_line * T_max₄ * (Nat.log 2 D₄ + 1) ^ T_max₄) * P₄.card := by
      have : 2 * (Z.card * C_line * T_max₄ * (Nat.log 2 D₄ + 1) ^ T_max₄) * P₄.card =
          2 * (Z.card * P₄.card * C_line * T_max₄ * (Nat.log 2 D₄ + 1) ^ T_max₄) := by ring
      omega
    exact lt_of_le_of_lt h2 h1
  obtain ⟨U', G', T', Δ, hU_sub, _, hT_sub, _, hdeg, hwit, hΔ_pow, hT'_raw⟩ :=
    sliced_potential_drop_iteration_fourBand (Z := Z) (B₂ := B₂) (f := f_sl)
      (lam := (n : ℝ) ^ (-(η_V / 4))) (D₄ := D₄) (s₄ := s₄) (C_line := C_line) (T_max := T_max₄)
      (by positivity) hcap₄_sl htriple_sl hline_sl hcov₀ hhalt_sl hsurv_4
  have hT'_lb : P₁.card * P₂.card * P₃.card * P₄.card ≤
      2 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * T'.card := by
    have h2 : 2 * (Z.card * P₄.card * C_line * T_max₄ * (Nat.log 2 D₄ + 1) ^ T_max₄) ≤
        P₁.card * P₂.card * P₃.card * P₄.card := by
      have h1 := Nat.mul_lt_mul_of_pos_right hsurv_half hP₄_pos
      have heq : 2 * (Z.card * C_line * T_max₄ * (Nat.log 2 D₄ + 1) ^ T_max₄) * P₄.card =
          2 * (Z.card * P₄.card * C_line * T_max₄ * (Nat.log 2 D₄ + 1) ^ T_max₄) := by ring
      omega
    have hmul2 : 2 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * T'.card =
        2 * ((Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * T'.card) := by ring
    omega
  exact sliced_fourBand_halted_contradiction hClog hsum hn hL₃ hZ1 hZ_le hL123F_le
    hP₁_sub hP₂_sub hP₃_sub hdisj12 hdisj13 hdisj23 hP₁_na1 hP₂_na1 hP₃_na1
    hP₁_ge hP₂_ge hP₃_ge hP₄_ge hP₄_le hl4
    hU_sub hT_sub hdeg hwit hΔ_pow hT'_lb hV_n hPig_n hPack_n hM1_n hM2_n

private theorem eventually_4band_halt {α β θ₄ η_V : ℝ} {T_max₄ : ℕ}
    (hθ₄ : 0 < θ₄) (hη : 0 < η_V) (hT : (2 * β + α + 1) / (η_V / 4) < (T_max₄ : ℝ)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ (2 * β) * ((3 / θ₄) * (n : ℝ) ^ α) * ((n : ℝ) ^ (-(η_V / 4))) ^ T_max₄ < 1 := by
  have hη₀ : 0 < η_V / 4 := by linarith
  have hexp : 2 * β + α - (T_max₄ : ℝ) * (η_V / 4) < 0 := by
    have := (div_lt_iff₀ hη₀).mp hT; linarith
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ),
    eventually_rpow_lt_const_mul_rpow (γ₁ := 2 * β + α - (T_max₄ : ℝ) * (η_V / 4)) (γ₂ := 0)
      (c := θ₄ / 3) (by positivity) hexp] with n hn h
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [Real.rpow_zero] at h
  have hm := mul_lt_mul_of_pos_left h (show (0 : ℝ) < 3 / θ₄ by positivity)
  rw [show 3 / θ₄ * (θ₄ / 3 * 1) = 1 by field_simp] at hm
  refine lt_of_eq_of_lt ?_ hm
  rw [← Real.rpow_natCast ((n : ℝ) ^ (-(η_V / 4))), ← Real.rpow_mul hn_pos.le,
    show (n : ℝ) ^ (2 * β) * ((3 / θ₄) * (n : ℝ) ^ α) * (n : ℝ) ^ (-(η_V / 4) * (T_max₄ : ℝ)) =
      (3 / θ₄) * ((n : ℝ) ^ (2 * β) * (n : ℝ) ^ α * (n : ℝ) ^ (-(η_V / 4) * (T_max₄ : ℝ))) by
        ring,
    ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
  congr 2; ring

private theorem eventually_4band_surv {τ₃ τ_rest θ₁ θ₂ θ₃ γ_cap C_cap C_log : ℝ} {T_max₄ : ℕ}
    (hClog : 0 < C_log) (hCcap : 0 ≤ C_cap) (hT : 1 ≤ T_max₄) (hγ_nn : 0 ≤ γ_cap)
    (hγ_surv : τ₃ + τ_rest + γ_cap < θ₁ + θ₂ + θ₃) :
    ∀ᶠ n : ℕ in Filter.atTop,
      2 * (n : ℝ) ^ (τ₃ + τ_rest) * (C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap + 1) *
        (T_max₄ : ℝ) * (C_log * Real.log (n : ℝ)) ^ T_max₄ <
      ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
      ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)) *
      ((1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ)) := by
  set Cs : ℝ := 2 * (C_cap + 1) * (T_max₄ : ℝ) * C_log ^ T_max₄
  have hCs_pos : 0 < Cs := by
    have hT_pos : (0 : ℝ) < (T_max₄ : ℝ) := by exact_mod_cast (by omega : 0 < T_max₄)
    dsimp only [Cs]; positivity
  have hlt := eventually_polylog_rpow_lt (T_max₄ + 4) (γ₁ := τ₃ + τ_rest + γ_cap)
    (γ₂ := θ₁ + θ₂ + θ₃) (c := 1 / (512 * Cs)) (by positivity) hγ_surv
  have hlog1 := tendsto_natCast_atTop_atTop.eventually
    (Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ))
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hlog1, hlt] with n hn hlog1 h
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hpow_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) * (n : ℝ) ^ γ_cap :=
    one_le_mul_of_one_le_of_one_le hlog1 (Real.one_le_rpow h1n hγ_nn)
  rw [show ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) *
      ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)) *
      ((1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ)) =
    (1 / 512) * (n : ℝ) ^ (θ₁ + θ₂ + θ₃) / (Real.log (n : ℝ)) ^ 3 by
      rw [Real.rpow_add hn_pos, Real.rpow_add hn_pos]; ring]
  refine (lt_div_iff₀ (by positivity : 0 < (Real.log (n : ℝ)) ^ 3)).mpr ?_
  have hm := mul_lt_mul_of_pos_left h hCs_pos
  rw [show Cs * (1 / (512 * Cs) * (n : ℝ) ^ (θ₁ + θ₂ + θ₃)) =
    (1 / 512) * (n : ℝ) ^ (θ₁ + θ₂ + θ₃) by field_simp [hCs_pos.ne']] at hm
  have hbr : C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap + 1 ≤
      (C_cap + 1) * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap := by linarith
  have hLHS : 2 * (n : ℝ) ^ (τ₃ + τ_rest) * (C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap + 1) *
      (T_max₄ : ℝ) * (C_log * Real.log (n : ℝ)) ^ T_max₄ * (Real.log (n : ℝ)) ^ 3 ≤
      Cs * ((Real.log (n : ℝ)) ^ (T_max₄ + 4) * (n : ℝ) ^ (τ₃ + τ_rest + γ_cap)) := by
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hbr (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) ^ (τ₃ + τ_rest)))
          (Nat.cast_nonneg T_max₄))
        (by positivity : (0 : ℝ) ≤ (C_log * Real.log (n : ℝ)) ^ T_max₄))
      (by positivity : (0 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3)
    refine h1.trans_eq ?_
    rw [mul_pow, show (Real.log (n : ℝ)) ^ (T_max₄ + 4) =
        Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ T_max₄ * (Real.log (n : ℝ)) ^ 3 by
          rw [← pow_succ', ← pow_add],
      Real.rpow_add hn_pos (τ₃ + τ_rest) γ_cap]
    dsimp only [Cs]; ring
  exact hLHS.trans_lt hm

private theorem eventually_4band_V {θ₄ η_V C_log : ℝ} {T_max₄ s₄ : ℕ}
    (hClog : 0 < C_log) (hηV : 0 < η_V) (hη_lt : η_V < θ₄ / 3) (hs4 : 1 ≤ s₄) :
    ∀ᶠ n : ℕ in Filter.atTop,
      8 * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + 1) *
        ((s₄ : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 * θ₄ / 3 + η_V / 4)) *
        ((n : ℝ) ^ (θ₄ / 3 - η_V / 2) + 1) <
      (1 / 8) * (n : ℝ) ^ θ₄ / Real.log (n : ℝ) := by
  set Cv : ℝ := 16 * C_log ^ (T_max₄ + 1) * (s₄ : ℝ) ^ (1 / 3 : ℝ)
  have hCv_pos : 0 < Cv := by
    have hs4_pos : (0 : ℝ) < (s₄ : ℝ) := by exact_mod_cast (by omega : 0 < s₄)
    dsimp only [Cv]; positivity
  have hlt := eventually_polylog_rpow_lt (T_max₄ + 2) (γ₁ := θ₄ - η_V / 4) (γ₂ := θ₄)
    (c := 1 / (8 * Cv)) (by positivity) (by linarith)
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hlt] with n hn h
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (θ₄ / 3 - η_V / 2) :=
    Real.one_le_rpow h1n (by linarith)
  refine (lt_div_iff₀ hlog_pos).mpr ?_
  have hm := mul_lt_mul_of_pos_left h hCv_pos
  rw [show Cv * (1 / (8 * Cv) * (n : ℝ) ^ θ₄) = (1 / 8) * (n : ℝ) ^ θ₄ by
    field_simp [hCv_pos.ne']] at hm
  have hle : 8 * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + 1) *
      ((s₄ : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 * θ₄ / 3 + η_V / 4)) *
      ((n : ℝ) ^ (θ₄ / 3 - η_V / 2) + 1) * Real.log (n : ℝ) ≤
      Cv * ((Real.log (n : ℝ)) ^ (T_max₄ + 2) * (n : ℝ) ^ (θ₄ - η_V / 4)) := by
    have h2 : (n : ℝ) ^ (θ₄ / 3 - η_V / 2) + 1 ≤ 2 * (n : ℝ) ^ (θ₄ / 3 - η_V / 2) := by linarith
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8)
        (pow_nonneg (mul_nonneg hClog.le hlog_pos.le) (T_max₄ + 1)))
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg s₄) (1 / 3 : ℝ))
          (Real.rpow_nonneg hn_pos.le (2 * θ₄ / 3 + η_V / 4))))) hlog_pos.le
    refine h1.trans_eq ?_
    rw [mul_pow, show (Real.log (n : ℝ)) ^ (T_max₄ + 2) =
        (Real.log (n : ℝ)) ^ (T_max₄ + 1) * Real.log (n : ℝ) by rw [pow_succ],
      show θ₄ - η_V / 4 = (2 * θ₄ / 3 + η_V / 4) + (θ₄ / 3 - η_V / 2) by ring,
      Real.rpow_add hn_pos (2 * θ₄ / 3 + η_V / 4) (θ₄ / 3 - η_V / 2)]
    dsimp only [Cv]; ring
  exact hle.trans_lt hm

/-! ### 3. Unified Sliced 4-Band Asymptotic Contradiction Engine -/

/-- **Unified Sliced-2D to 3D-Dual 4-Band Asymptotic Contradiction Engine:**
For any band configuration `α < θ₄ < θ₃ < θ₁ < θ₂` with `θ₁ + θ₂ + θ₃ + θ₄ = 1`, `v₄ = θ₄ / 3`,
and independent dual-box parameters `(k₁, k₃, k_sh)`, eventually NO outer-fiber sliced 3D box
`Z_rest ×ˢ box3 L₁ L₂ L₃` with `|Z_rest| ≤ n ^ τ_rest`, `L₁, L₂ ≤ n ^ β`, `L₃ ≤ n ^ τ₃`,
`L₁ * L₂ * L₃ * |Z_rest| ≤ n ^ (2 * β)`, and values in `(0, exp(n ^ α)]` can cover multiples of
every `1 ≤ i ≤ n`. -/
public theorem eventually_sliced_fourBand_contradiction
    {α β τ₃ τ_rest θ₁ θ₂ θ₃ θ₄ η_V : ℝ} {k₁ k₃ k_sh : ℕ}
    (hk₁ : 2 ≤ k₁) (hk₃ : 2 ≤ k₃) (hksh : 2 ≤ k_sh)
    (hα : 0 < α) (hτ₃ : 0 ≤ τ₃) (hτr : 0 ≤ τ_rest) (hβ : 0 < β) (hηV : 0 < η_V)
    (hθ₄ : α < θ₄) (hθ₃ : θ₄ < θ₃) (hθ₁ : θ₃ < θ₁) (hθ₂ : θ₁ < θ₂)
    (hsum : θ₁ + θ₂ + θ₃ + θ₄ = 1)
    (hβ_th2 : β < θ₂)
    (hτ_lt_α : τ₃ + τ_rest < α)
    (hSurv1 : τ₃ + τ_rest + α < θ₁)
    (hηV_lt : η_V < θ₄ / 3)
    (hτr_v4 : τ_rest < θ₄ / 3 - η_V / 2)
    (hM0_pack : 2 * β < 1 - 2 * θ₄ / 3 - η_V)
    (hB1 : β + τ₃ + 3 * α < θ₁ + θ₂ + θ₃)
    (hKer : 2 * β + τ_rest < 1 - α + θ₄ / 3 - η_V)
    (hτ_lt : τ₃ + τ_rest < θ₄ / 3 + θ₃ / 3 - η_V)
    (hLine : max (τ₃ + τ_rest - θ₄ / 3 + η_V) 0 +
      max (max (2 * α + max (β + τ_rest - θ₄ / 3 + η_V) 0) (θ₁ + α))
        (max (θ₁ / 2 + θ₂) (θ₁ / 2 + max (β + τ_rest - θ₄ / 3 + η_V) 0)) < θ₁ + θ₂)
    (hPack : 2 * β + 2 * τ_rest - θ₄ + 3 * η_V < θ₁ + θ₂ + θ₃ / 3)
    (hStep : max (β + τ_rest - θ₄ / 3 + η_V) 0 +
      max (τ₃ + τ_rest - θ₄ / 3 + η_V) 0 < θ₁ + θ₂ + θ₃ / 3)
    (hM1_1 : 2 * β + τ₃ + 3 * τ_rest - 4 * (θ₄ / 3) - 2 * θ₃ / 3 + 4 * η_V < θ₁ + θ₂)
    (hM1_2 : ((k_sh - 1 : ℕ) : ℝ) *
      (2 * β + τ₃ + 3 * τ_rest - 4 * (θ₄ / 3) - 2 * θ₃ / 3 + 4 * η_V) + α < (k_sh : ℝ) * θ₂)
    (hM1_k : 2 * β + τ₃ + 3 * τ_rest - 4 * (θ₄ / 3) - 2 * θ₃ / 3 + 4 * η_V < (k_sh : ℝ) * θ₁)
    (hQ2 : β + τ₃ + τ_rest < θ₄ / 3 - η_V + θ₂)
    (hGmax : 2 * β + τ₃ + τ_rest - 1 + α - θ₄ / 3 + η_V < θ₃)
    (hDu_1 : 2 * β + τ₃ + τ_rest - 2 * (θ₄ / 3) + 3 * η_V < (k₁ : ℝ) * θ₁)
    (hDu_3 : 2 * β + τ₃ + τ_rest - 2 * (θ₄ / 3) + 3 * η_V < (k₃ : ℝ) * θ₃)
    (hDu_2 : (((k₁ - 1) * (k₃ - 1) - 1 : ℕ) : ℝ) *
        (2 * β + τ₃ + τ_rest - 2 * (θ₄ / 3) + 3 * η_V) + ((k₁ + k₃ : ℕ) : ℝ) * α <
      ((k₁ * k₃ : ℕ) : ℝ) * θ₂)
    (hKer_1 : 4 * β + τ_rest - 1 + α - 2 * (θ₄ / 3) + 3 * η_V < (k₁ : ℝ) * θ₁)
    (hKer_3 : 4 * β + τ_rest - 1 + α - 2 * (θ₄ / 3) + 3 * η_V < (k₃ : ℝ) * θ₃)
    (hKer_2 : (((k₁ - 1) * (k₃ - 1) - 1 : ℕ) : ℝ) *
        (4 * β + τ_rest - 1 + α - 2 * (θ₄ / 3) + 3 * η_V) + ((k₁ + k₃ : ℕ) : ℝ) * α <
      ((k₁ * k₃ : ℕ) : ℝ) * θ₂) :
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
  have hθ₄_pos : 0 < θ₄ := hα.trans hθ₄
  have hθ₃_pos : 0 < θ₃ := hθ₄_pos.trans hθ₃
  have hθ₁_pos : 0 < θ₁ := hθ₃_pos.trans hθ₁
  have hθ₂_pos : 0 < θ₂ := hθ₁_pos.trans hθ₂
  have hα_lt1 : α < 1 := by linarith only [hα, hθ₄, hθ₃, hθ₁, hθ₂, hsum]
  set C_log : ℝ := 1 / Real.log 2 + 1
  have hClog : 0 < C_log := by
    have : 0 < Real.log 2 := Real.log_pos one_lt_two
    dsimp only [C_log]; positivity
  set T_max₄ : ℕ := ⌊(2 * β + α + 1) / (η_V / 4)⌋₊ + 1
  set s₄ : ℕ := ⌊2 * β / θ₄⌋₊ + 1
  set r₁ : ℕ := ⌊β / θ₁⌋₊ + 1
  have hs₄_gt : 2 * β < ((s₄ + 1 : ℕ) : ℝ) * θ₄ := by
    have hlt := (div_lt_iff₀ hθ₄_pos).mp (Nat.lt_floor_add_one (2 * β / θ₄))
    push_cast [s₄]; linarith only [hlt, hθ₄_pos]
  have hr₁_gt : β < ((r₁ + 1 : ℕ) : ℝ) * θ₁ := by
    have hlt := (div_lt_iff₀ hθ₁_pos).mp (Nat.lt_floor_add_one (β / θ₁))
    push_cast [r₁]; linarith only [hlt, hθ₁_pos]
  have hT4_gt : (2 * β + α + 1) / (η_V / 4) < (T_max₄ : ℝ) := by
    push_cast [T_max₄]; exact Nat.lt_floor_add_one _
  have hhalt_ev := eventually_4band_halt hθ₄_pos hηV hT4_gt
  set γ_cap := max (max (3 * α) (θ₁ + θ₃ + α))
    (max (max (2 * α + θ₂) (θ₁ + 2 * α)) (α + θ₁ / 2 + θ₂))
  set C_cap : ℝ := (3 / θ₁) * (3 / θ₂) * (3 / θ₃) + (3 / θ₂) +
    (3 / θ₃) * ((3 / θ₁) * (3 / θ₂) + (3 / θ₁) + (3 / θ₂) +
      C_log * (4 * (3 / θ₂) + 4 * Real.sqrt (2 * (r₁ : ℝ))))
  have hCcap_nn : 0 ≤ C_cap := by dsimp only [C_cap]; positivity
  have hγ_cap_nn : 0 ≤ γ_cap := le_trans (by positivity : (0 : ℝ) ≤ 3 * α)
    (le_trans (le_max_left _ _) (le_max_left _ _))
  have hγ_surv : τ₃ + τ_rest + γ_cap < θ₁ + θ₂ + θ₃ := by
    have hlt : γ_cap < θ₁ + θ₂ + θ₃ - (τ₃ + τ_rest) := by
      simp only [γ_cap, max_lt_iff]
      exact ⟨⟨by linarith only [hθ₄, hθ₃, hθ₁, hθ₂, hSurv1],
        by linarith only [hα, hθ₄, hθ₃, hθ₁, hθ₂, hSurv1]⟩,
        ⟨⟨by linarith only [hα, hθ₄, hθ₃, hθ₁, hSurv1],
          by linarith only [hα, hθ₄, hθ₃, hθ₁, hθ₂, hSurv1]⟩,
        by linarith only [hθ₄, hθ₃, hτ_lt_α, hSurv1]⟩⟩
    linarith only [hlt]
  have hSurv_ev := eventually_4band_surv (T_max₄ := T_max₄) hClog hCcap_nn (Nat.succ_pos _)
    hγ_cap_nn hγ_surv
  have hV_ev := eventually_4band_V (T_max₄ := T_max₄) (s₄ := s₄) hClog hηV hηV_lt (Nat.succ_pos _)
  have hPig_ev : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ (θ₄ / 3 - η_V) + (n : ℝ) ^ τ_rest < (n : ℝ) ^ (θ₄ / 3 - η_V / 2) := by
    filter_upwards [
      eventually_rpow_lt_const_mul_rpow (γ₁ := θ₄ / 3 - η_V) (γ₂ := θ₄ / 3 - η_V / 2)
        (c := 1 / 2) (by norm_num) (by linarith only [hηV]),
      eventually_rpow_lt_const_mul_rpow (γ₁ := τ_rest) (γ₂ := θ₄ / 3 - η_V / 2)
        (c := 1 / 2) (by norm_num) hτr_v4] with n h1 h2
    linarith only [h1, h2]
  have hPack_ev := eventually_rpow_lt_const_mul_rpow (γ₁ := 2 * β)
    (γ₂ := 1 - 2 * θ₄ / 3 - η_V) (c := 1 / 2744) (by norm_num) hM0_pack
  have hMaxL_ev := eventually_rpow_lt_const_mul_rpow (γ₁ := β) (γ₂ := θ₂)
    (c := 1 / 2) (by norm_num) hβ_th2
  have hdisj31_ev := eventually_rpow_lt_const_mul_rpow (γ₁ := θ₃) (γ₂ := θ₁)
    (c := 1 / 2) (by norm_num) hθ₁
  have hdisj12_ev := eventually_rpow_lt_const_mul_rpow (γ₁ := θ₁) (γ₂ := θ₂)
    (c := 1 / 2) (by norm_num) hθ₂
  -- Derive M₁'s flat-box and side hypotheses from M₂'s dual-box hypotheses.
  have hFlat_le_Du : 2 * β + τ_rest - 2 * (θ₄ / 3) + 2 * η_V ≤
      2 * β + τ₃ + τ_rest - 2 * (θ₄ / 3) + 3 * η_V := by linarith only [hτ₃, hηV]
  have hFlat1 : 2 * β + τ_rest - 2 * (θ₄ / 3) + 2 * η_V < (k₁ : ℝ) * θ₁ :=
    lt_of_le_of_lt hFlat_le_Du hDu_1
  have hFlat3 : 2 * β + τ_rest - 2 * (θ₄ / 3) + 2 * η_V < (k₃ : ℝ) * θ₃ :=
    lt_of_le_of_lt hFlat_le_Du hDu_3
  have hFlat2 : (((k₁ - 1) * (k₃ - 1) - 1 : ℕ) : ℝ) *
      (2 * β + τ_rest - 2 * (θ₄ / 3) + 2 * η_V) + ((k₁ + k₃ : ℕ) : ℝ) * α <
      ((k₁ * k₃ : ℕ) : ℝ) * θ₂ :=
    lt_of_le_of_lt (add_le_add
      (mul_le_mul_of_nonneg_left hFlat_le_Du (Nat.cast_nonneg _)) le_rfl) hDu_2
  have hMax2 : max β τ₃ + τ_rest < θ₄ / 3 - η_V + θ₂ := by
    have hm : max β τ₃ ≤ β + τ₃ := max_le (by linarith only [hτ₃]) (by linarith only [hβ])
    linarith only [hm, hQ2]
  have hL3_min : τ₃ + τ_rest < θ₄ / 3 - η_V + min θ₁ θ₃ := by
    rw [min_eq_right hθ₁.le]; linarith only [hτ_lt, hθ₃_pos]
  have hGmax_min : 2 * β + τ₃ + τ_rest - 1 + α - θ₄ / 3 + η_V < min θ₁ (min θ₂ θ₃) := by
    rw [min_eq_right (hθ₁.trans hθ₂).le, min_eq_right hθ₁.le]; exact hGmax
  have hBrM1_ev := eventually_close_branch_M1 (k₁ := k₁) (k₃ := k₃) (k_sh := k_sh)
    (T_max₄ := T_max₄) (C_log := C_log) (v₄ := θ₄ / 3)
    hk₁ hk₃ hksh hα hβ hηV hClog (hθ₄.trans (hθ₃.trans hθ₁))
    (hθ₄.trans (hθ₃.trans (hθ₁.trans hθ₂))) (hθ₄.trans hθ₃)
    hB1 hKer hMax2 hL3_min hτ_lt hFlat1 hFlat3 hFlat2 hLine (by linarith only [hPack])
    hStep hM1_1 hM1_2 hM1_k
  have hBrM2_ev := eventually_close_branch_M2_nonhoriz (k₁ := k₁) (k₃ := k₃)
    (T_max₄ := T_max₄) (C_log := C_log) (v₄ := θ₄ / 3)
    hk₁ hk₃ hα hτ₃ hτr hβ hηV hClog (hθ₄.trans (hθ₃.trans hθ₁))
    (hθ₄.trans (hθ₃.trans (hθ₁.trans hθ₂))) (hθ₄.trans hθ₃)
    (by linarith only [hθ₄_pos, hθ₃_pos, hθ₁_pos, hsum])
    (by linarith only [hθ₄_pos, hθ₃_pos, hθ₁_pos, hθ₂_pos, hsum])
    hKer hQ2 hGmax_min hDu_1 hDu_3 hDu_2 hKer_1 hKer_3 hKer_2
  have hlog1 := tendsto_natCast_atTop_atTop.eventually
    (Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ))
  have hPack343 : ∀ᶠ n : ℕ in Filter.atTop,
      343 * (n : ℝ) ^ (2 * β) < (1 / 8) * (n : ℝ) ^ (1 - 2 * θ₄ / 3 - η_V) := by
    filter_upwards [hPack_ev] with n hpk
    have hm := mul_lt_mul_of_pos_left hpk (by norm_num : (0 : ℝ) < 343)
    rwa [show 343 * (1 / 2744 * (n : ℝ) ^ (1 - 2 * θ₄ / 3 - η_V)) =
      (1 / 8) * (n : ℝ) ^ (1 - 2 * θ₄ / 3 - η_V) by ring] at hm
  have hEv1 := (Filter.eventually_ge_atTop (4 : ℕ)).and
    (hlog1.and (hdisj31_ev.and (hdisj12_ev.and hMaxL_ev)))
  have hEv2 := hhalt_ev.and (hSurv_ev.and (hV_ev.and (hPig_ev.and hPack343)))
  have hEv3 := (eventually_band_divisors_const_le (θ := θ₄) (γ_m := 2 * β) (s := s₄) (C_m := 2)
      (by norm_num) hs₄_gt).and
    (eventually_band_divisors_const_le (θ := θ₁) (γ_m := β) (s := r₁) (C_m := 1)
      one_pos hr₁_gt)
  have hEv4 := (eventually_log_divisor_cd_cap_le (C_d := 3) (by norm_num) hα_lt1 hθ₁_pos).and
    ((eventually_log_divisor_cd_cap_le (C_d := 3) (by norm_num) hα_lt1 hθ₂_pos).and
      ((eventually_log_divisor_cd_cap_le (C_d := 3) (by norm_num) hα_lt1 hθ₃_pos).and
        ((eventually_log_divisor_cd_cap_le (C_d := 3) (by norm_num) hα_lt1 hθ₄_pos).and
          ((eventually_log_divisor_cd_cap_le (C_d := 5) (by norm_num) hα_lt1 hθ₁_pos).and
            ((eventually_log_divisor_cd_cap_le (C_d := 5) (by norm_num) hα_lt1 hθ₂_pos).and
              (eventually_log_divisor_cd_cap_le (C_d := 5) (by norm_num) hα_lt1 hθ₃_pos))))))
  have hEv5 := (eventually_scaledPrimeBand_divisors_le_poly_exp (C_p := 8) (c_e := 1) (d_p := 2)
      (by norm_num) one_pos hα hθ₁_pos).and
    ((eventually_scaledPrimeBand_divisors_le_poly_exp (C_p := 8) (c_e := 1) (d_p := 2)
        (by norm_num) one_pos hα hθ₂_pos).and
      ((eventually_scaledPrimeBand_divisors_le_poly_exp (C_p := 8) (c_e := 1) (d_p := 2)
          (by norm_num) one_pos hα hθ₃_pos).and
        ((eventually_scaledPrimeBand_divisors_le_mul_exp (C_m := 1) one_pos hα hθ₄_pos).and
          ((eventually_scaledPrimeBand_divisors_le_poly_exp (C_p := 16) (c_e := 2) (d_p := 3)
              (by norm_num) (by norm_num) hα hθ₁_pos).and
            ((eventually_scaledPrimeBand_divisors_le_poly_exp (C_p := 16) (c_e := 2) (d_p := 3)
                (by norm_num) (by norm_num) hα hθ₂_pos).and
              (eventually_scaledPrimeBand_divisors_le_poly_exp (C_p := 16) (c_e := 2) (d_p := 3)
                (by norm_num) (by norm_num) hα hθ₃_pos))))))
  have hEv6 := (eventually_filtered3_band_card_bounds (θ := θ₁) hα (hθ₄.trans (hθ₃.trans hθ₁))
      (by linarith only [hθ₄_pos, hθ₃_pos, hθ₂_pos, hsum])).and
    ((eventually_filtered3_band_card_bounds (θ := θ₂) hα
        (hθ₄.trans (hθ₃.trans (hθ₁.trans hθ₂)))
        (by linarith only [hθ₄_pos, hθ₃_pos, hθ₁_pos, hsum])).and
      ((eventually_filtered3_band_card_bounds (θ := θ₃) hα (hθ₄.trans hθ₃)
          (by linarith only [hθ₄_pos, hθ₁_pos, hθ₂_pos, hsum])).and
        (eventually_filtered3_band_card_bounds (θ := θ₄) hα hθ₄
          (by linarith only [hθ₃_pos, hθ₁_pos, hθ₂_pos, hsum]))))
  have hEv7 := (eventually_chebyshev_sliced_image_lower_bound hα).and (hBrM1_ev.and hBrM2_ev)
  refine (hEv1.and (hEv2.and (hEv3.and (hEv4.and (hEv5.and (hEv6.and hEv7)))))).mono fun n h ↦ ?_
  rcases h with ⟨⟨hn, hlog1, hd31, hd12, hml⟩, ⟨hhalt_n, hSurv_n, hV_n, hPig_n, hPack_n⟩,
    ⟨hs4_n, hr1_n⟩, ⟨hl1, hl2, hl3, hl4, hl1k, hl2k, hl3k⟩,
    ⟨c1, c2, c3, hcap4_raw, c1k, c2k, c3k⟩, ⟨hf1, hf2, hf3, hf4⟩, ⟨hIm_ev, hM1_n, hM2_n⟩⟩
  intro Z_rest L₁ L₂ L₃ H a₁ a₂ a₃ hZ1 hZ_le hL₁ hL₂ hL₃ ha₁_pos ha₁_H ha₂_neg ha₂_H ha₃_ne ha₃_H
    hH_exp hL₁_le hL₂_le hL₃_le hL123F_le hB_val hcov_i
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hImF_ge := hIm_ev Z_rest L₁ L₂ L₃ H a₁ a₂ a₃ hH_exp hB_val hcov_i
  have ha1_exp : (a₁.natAbs : ℝ) ≤ Real.exp ((n : ℝ) ^ α) := (Nat.cast_le.mpr ha₁_H).trans hH_exp
  have ha2_exp : (a₂.natAbs : ℝ) ≤ Real.exp ((n : ℝ) ^ α) := (Nat.cast_le.mpr ha₂_H).trans hH_exp
  have ha3_exp : (a₃.natAbs : ℝ) ≤ Real.exp ((n : ℝ) ^ α) := (Nat.cast_le.mpr ha₃_H).trans hH_exp
  let filt (θ : ℝ) := (scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ)).filter
    fun (p : ℕ) ↦ ¬ (p : ℤ) ∣ a₁ ∧ ¬ (p : ℤ) ∣ a₂ ∧ ¬ (p : ℤ) ∣ a₃
  set P₁ := filt θ₁; set P₂ := filt θ₂; set P₃ := filt θ₃; set P₄ := filt θ₄
  obtain ⟨hP₁_ge, hP₁_le⟩ := hf1 a₁ a₂ a₃ (by omega) ha1_exp (by omega) ha2_exp (by omega) ha3_exp
  obtain ⟨hP₂_ge, hP₂_le⟩ := hf2 a₁ a₂ a₃ (by omega) ha1_exp (by omega) ha2_exp (by omega) ha3_exp
  obtain ⟨hP₃_ge, hP₃_le⟩ := hf3 a₁ a₂ a₃ (by omega) ha1_exp (by omega) ha2_exp (by omega) ha3_exp
  obtain ⟨hP₄_ge, hP₄_le⟩ := hf4 a₁ a₂ a₃ (by omega) ha1_exp (by omega) ha2_exp (by omega) ha3_exp
  have hP₁s : P₁ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁) := Finset.filter_subset _ _
  have hP₂s : P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂) := Finset.filter_subset _ _
  have hP₃s : P₃ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₃) := Finset.filter_subset _ _
  have hP₄s : P₄ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₄) := Finset.filter_subset _ _
  have hdisj : ∀ {A B : Finset ℕ} {γa γb : ℝ},
      A ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ γa) → B ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ γb) →
      (n : ℝ) ^ γa < (1 / 2 : ℝ) * (n : ℝ) ^ γb → Disjoint A B := fun hA hB hlt ↦
    Finset.disjoint_left.mpr fun p hpA hpB ↦ by
      have h1 := mem_scaledPrimeBand_le (by positivity) (hA hpA)
      have h2 := mem_scaledPrimeBand_gt (hB hpB); linarith only [h1, h2, hlt]
  have hdisj12 : Disjoint P₁ P₂ := hdisj hP₁s hP₂s hd12
  have hdisj13 : Disjoint P₁ P₃ := (hdisj hP₃s hP₁s hd31).symm
  have hdisj23 : Disjoint P₂ P₃ := (hdisj hP₃s hP₂s (hd31.trans_le (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le h1n hθ₂.le) (by norm_num)))).symm
  let Dcap (c θ : ℝ) := ⌊(c / θ) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊
  set D₁ := Dcap 3 θ₁; set D₂ := Dcap 3 θ₂; set D₃ := Dcap 3 θ₃; set D₄ := Dcap 3 θ₄
  set D₁k := Dcap 5 θ₁; set D₂k := Dcap 5 θ₂; set D₃k := Dcap 5 θ₃
  have hD_le : ∀ {C_d θ : ℝ}, 0 < C_d → 0 < θ → (Dcap C_d θ : ℝ) ≤ (C_d / θ) * (n : ℝ) ^ α :=
    fun hCd hθ ↦ (Nat.floor_le (by positivity)).trans (div_le_self (by positivity) hlog1)
  have h21 : (2 : ℝ) * 1 + 1 = 3 := by norm_num
  have h22 : (2 : ℝ) * 2 + 1 = 5 := by norm_num
  have hcap_du : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ 8 * (n : ℝ) ^ (2 : ℕ) * Real.exp ((n : ℝ) ^ α) →
      (P₁.filter fun p ↦ p ∣ m).card ≤ D₁ ∧ (P₂.filter fun p ↦ p ∣ m).card ≤ D₂ ∧
      (P₃.filter fun p ↦ p ∣ m).card ≤ D₃ := fun m h0 hle ↦
    ⟨(Finset.card_le_card (Finset.filter_subset_filter _ hP₁s)).trans
        (by simpa only [one_mul, h21] using c1 m h0 (by simpa using hle)),
     (Finset.card_le_card (Finset.filter_subset_filter _ hP₂s)).trans
        (by simpa only [one_mul, h21] using c2 m h0 (by simpa using hle)),
     (Finset.card_le_card (Finset.filter_subset_filter _ hP₃s)).trans
        (by simpa only [one_mul, h21] using c3 m h0 (by simpa using hle))⟩
  have hcap_ker : ∀ m : ℕ, 0 < m →
      (m : ℝ) ≤ 16 * (n : ℝ) ^ (3 : ℕ) * Real.exp (2 * (n : ℝ) ^ α) →
      (P₁.filter fun p ↦ p ∣ m).card ≤ D₁k ∧ (P₂.filter fun p ↦ p ∣ m).card ≤ D₂k ∧
      (P₃.filter fun p ↦ p ∣ m).card ≤ D₃k := fun m h0 hle ↦
    ⟨(Finset.card_le_card (Finset.filter_subset_filter _ hP₁s)).trans
        (by simpa only [h22] using c1k m h0 hle),
     (Finset.card_le_card (Finset.filter_subset_filter _ hP₂s)).trans
        (by simpa only [h22] using c2k m h0 hle),
     (Finset.card_le_card (Finset.filter_subset_filter _ hP₃s)).trans
        (by simpa only [h22] using c3k m h0 hle)⟩
  have hcap6H : ∀ m : ℕ, 0 < m → m ≤ 6 * H →
      (P₁.filter fun p ↦ p ∣ m).card ≤ D₁ ∧ (P₂.filter fun p ↦ p ∣ m).card ≤ D₂ ∧
      (P₃.filter fun p ↦ p ∣ m).card ≤ D₃ := fun m hm0 hm6 ↦ hcap_du m hm0 (by
    have h1 : (m : ℝ) ≤ 6 * (H : ℝ) := by exact_mod_cast hm6
    have h2 : (6 : ℝ) ≤ 8 * (n : ℝ) ^ (2 : ℕ) := by
      have hsq : (1 : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := one_le_pow₀ h1n; linarith only [hsq]
    exact h1.trans (mul_le_mul h2 hH_exp (Nat.cast_nonneg _) (by positivity)))
  obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by omega : 0 < Z_rest.card)
  exact sliced_fourBand_fixed_n_contradiction hClog hθ₃_pos hθ₁_pos hθ₂_pos hsum
    hCcap_nn rfl rfl hn hlog1 hml hhalt_n hSurv_n hV_n hPig_n hPack_n hs4_n hr1_n
    (hD_le (by norm_num) hθ₁_pos) (hD_le (by norm_num) hθ₂_pos)
    (hD_le (by norm_num) hθ₃_pos) (hD_le (by norm_num) hθ₄_pos) hl1 hl4
    hP₁s hP₂s hP₃s hP₄s hdisj12 hdisj13 hdisj23
    (fun p hp ↦ (Finset.mem_filter.mp hp).2.1) (fun p hp ↦ (Finset.mem_filter.mp hp).2.1)
    (fun p hp ↦ (Finset.mem_filter.mp hp).2.1) (fun p hp ↦ (Finset.mem_filter.mp hp).2.1)
    hP₁_ge hP₁_le hP₂_ge hP₂_le hP₃_ge hP₃_le hP₄_ge hP₄_le hcap_du hcap4_raw
    hZ1 hZ_le hL₁ hL₂ hL₃ hH_exp hL₁_le hL₂_le hL₃_le hL123F_le hB_val hcov_i
    (fun V cOf M₁ hV2 hV1F hM1s hM1sol hM1col hM1lb ↦
      hM1_n L₁ L₂ L₃ Z_rest.card H D₁ D₂ D₃ D₄ V c₀ a₁ a₂ a₃ cOf P₁ P₂ P₃ M₁
        hL₁ hL₂ hL₃ hV2 hZ1 hZ_le hV1F hL₁_le hL₂_le hL₃_le hL123F_le hImF_ge
        hP₁s hP₂s hP₃s hdisj12 hdisj13
        (fun p hp ↦ (Finset.mem_filter.mp hp).2.1) (fun p hp ↦ (Finset.mem_filter.mp hp).2.1)
        (fun p hp ↦ (Finset.mem_filter.mp hp).2.2.1) (fun p hp ↦ (Finset.mem_filter.mp hp).2.1)
        hP₁_ge hP₁_le hP₂_ge hP₂_le hP₃_ge hP₃_le (hB_val c₀ hc₀)
        (fun m h0 h6 ↦ (hcap6H m h0 h6).1) (fun m h0 h6 ↦ (hcap6H m h0 h6).2.1)
        (fun m h0 h6 ↦ (hcap6H m h0 h6).2.2)
        (hD_le (by norm_num) hθ₁_pos) (hD_le (by norm_num) hθ₂_pos) (hD_le (by norm_num) hθ₃_pos)
        hl1 hl2 hl3 hl4 hM1s hM1sol hM1col hM1lb)
    (fun V cOf M₂ hV1 hVF hM2s hM2sp hM2lb ↦
      hM2_n L₁ L₂ L₃ Z_rest.card H D₁ D₂ D₃ D₁k D₂k D₃k D₄ V a₁ a₂ a₃ cOf P₁ P₂ P₃ M₂
        hL₁ hL₂ hL₃ hV1 hZ1 hZ_le hVF ha₁_pos ha₁_H ha₂_neg ha₂_H ha₃_ne ha₃_H hH_exp
        hL₁_le hL₂_le hL₃_le hL123F_le hImF_ge hP₁s hP₂s hP₃s hdisj13
        (fun p hp ↦ (Finset.mem_filter.mp hp).2.1) (fun p hp ↦ (Finset.mem_filter.mp hp).2.1)
        (fun p hp ↦ (Finset.mem_filter.mp hp).2.2.1) (fun p hp ↦ (Finset.mem_filter.mp hp).2.1)
        hP₁_ge hP₁_le hP₂_ge hP₂_le hP₃_ge hP₃_le hcap_du hcap_ker
        (hD_le (by norm_num) hθ₁_pos) (hD_le (by norm_num) hθ₂_pos) (hD_le (by norm_num) hθ₃_pos)
        (hD_le (by norm_num) hθ₁_pos) (hD_le (by norm_num) hθ₂_pos) (hD_le (by norm_num) hθ₃_pos)
        hl1 hl2 hl3 hl1k hl2k hl3k hl4 hM2s hM2sp hM2lb)

end Papers.rank2_umans_wang_refutation

end
