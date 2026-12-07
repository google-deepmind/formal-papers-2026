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
import Papers.rank2_umans_wang_refutation.Rank3BranchBAsymptotics
import Papers.rank2_umans_wang_refutation.Rank3BranchM1Asymptotics
import Papers.rank2_umans_wang_refutation.Rank3BranchM2Asymptotics
import Papers.rank2_umans_wang_refutation.Rank3BranchSetup
import Papers.rank2_umans_wang_refutation.Rank3DualBoxAsymptotics
import Papers.rank2_umans_wang_refutation.Rank3PlaneGeometry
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
# Unconditional 4-Band Nested Rank-3 Super-Chebyshev Refutations Beyond `τ = α / 3`

This flagship module proves the first unconditional **4-band nested 3D-to-2D** super-Chebyshev
refutation of Umans and Wang's Strong Divisor Conjecture for thin-box rank-3 GAP pairs
(`S.dim + T.dim ≤ 3`, `gapRank2FiberCount S T ≤ n ^ τ`), breaking BOTH Chebyshev's
`2 * β = 1 - α` barrier AND the `τ = α / 3` 3-band ceiling all the way up to
`τ < α / 2 - (5 / 2) * α ^ 2`.

## Main results

* `Papers.rank2_umans_wang_refutation.ThinBoxRank3StrongDivisorConjecture`: thin-box rank-3
  specialization of Umans and Wang's Strong Divisor Conjecture (`S.dim + T.dim ≤ 3` and
  `gapRank2FiberCount S T ≤ n ^ τ`).
* `Papers.rank2_umans_wang_refutation.rank3_fourBand_superChebyshev_master`: general 4-band
  parametric master refutation closing all 6 branches (B1 bad `p₄` horizontal forcing, B2 good `p₄`
  sub-Chebyshev 2D slice, B3 `M₀` 3D non-coplanar packing, B4 `M₁` collinear recursive sliced
  3-prime, B5 `M₂` horizontal 2D packing, B6 `M₂` non-horizontal 2D dual projection).
* `Papers.rank2_umans_wang_refutation.rank3_fourBand_superChebyshev_refutation`: explicit
  unconditional parametric refutation across ALL `0 < α < 1 / 15`,
  `0 ≤ τ < α / 2 - (5 / 2) * α ^ 2`, `2 * β < 1 - (97 / 100) * α`, and
  `2 * β + τ < 1 - α / 2 - (5 / 2) * α ^ 2`.
* `Papers.rank2_umans_wang_refutation.rank3_fourBand_breaks_track2_ceiling`: explicit corollary
  breaking BOTH Chebyshev (`2 * β > 1 - α`) and `τ = α / 3` for every `0 < α < 1 / 15` and every
  `α / 3 < τ < α / 2 - (5 / 2) * α ^ 2`.
* `rank3_fourBand_concrete_one_hundredth`, `rank3_fourBand_concrete_one_fiftieth`,
  `rank3_fourBand_concrete_one_twentyfifth`, `rank3_fourBand_concrete_one_twentieth`: crisp
  rational super-Chebyshev refutations at `α = 1/100 (τ = 0.45*α)`, `α = 1/50 (τ = 0.40*α)`,
  `α = 1/25 (τ = 0.375*α)`, and `α = 1/20 (τ = 0.375*α)`.
-/

public section

namespace Papers.rank2_umans_wang_refutation

open PaperLib.Nat
open scoped BigOperators

/-! ### 1. Thin-Box Rank-3 Conjecture and Rank-2 Subsumption -/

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

/-! ### 2. Polynomial-Exponential Divisor Caps and Chebyshev Image Lower Bound -/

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

private theorem eventually_chebyshev_image_lower_bound {α : ℝ} (hα : 0 < α) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (L₁ L₂ L₃ H : ℕ) (c a₁ a₂ a₃ : ℤ),
        (H : ℝ) ≤ Real.exp ((n : ℝ) ^ α) →
        (∀ u ∈ box3 L₁ L₂ L₃,
          0 < c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
            c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ≤ H) →
        (∀ i : ℕ, 1 ≤ i → i ≤ n →
          ∃ u ∈ box3 L₁ L₂ L₃,
            (i : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)) →
        (1 / 12 : ℝ) * (n : ℝ) ^ (1 - α) ≤
          (((box3 L₁ L₂ L₃).image fun u ↦
            c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)).card : ℝ) := by
  have hband := tendsto_natCast_atTop_atTop.eventually
    (eventually_card_scaledPrimeBand_ge (lam := 1 / 2) (c := 1 / 4) (by norm_num) (by norm_num)
      (by norm_num))
  have hdiv := eventually_scaledPrimeBand_divisors_le_mul_exp (C_m := 1) (α := α) (θ := 1)
    one_pos hα one_pos
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hband, hdiv]
    with n hn hraw hdvd L₁ L₂ L₃ H c a₁ a₂ a₃ hH hval hcov
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set Pfull := scaledPrimeBand (1 / 2) (n : ℝ)
  set f : ℕ × ℕ × ℕ → ℤ := fun u ↦ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)
  set Im := (box3 L₁ L₂ L₃).image f
  have hPfull_eq : scaledPrimeBand (1 / 2) ((n : ℝ) ^ (1 : ℝ)) = Pfull := by
    simp only [Pfull, Real.rpow_one]
  set Dfull := ⌊(3 / 1 : ℝ) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊
  have hsub : Pfull ⊆ Im.biUnion fun v ↦ Pfull.filter fun p ↦ p ∣ v.natAbs := by
    intro p hp
    have hpr : Nat.Prime p := mem_scaledPrimeBand_prime hp
    have hp_le : p ≤ n := by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
      simpa only [Nat.floor_natCast] using this
    obtain ⟨u, hu, hd⟩ := hcov p hpr.one_le hp_le
    exact Finset.mem_biUnion.mpr ⟨f u, Finset.mem_image_of_mem f hu,
      Finset.mem_filter.mpr ⟨hp, Int.ofNat_dvd_left.mp hd⟩⟩
  have hcard_le : Pfull.card ≤ Im.card * Dfull := by
    calc Pfull.card
        ≤ ∑ v ∈ Im, (Pfull.filter fun p ↦ p ∣ v.natAbs).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ Im, Dfull := Finset.sum_le_sum fun v hv ↦ by
            rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
            have hvu : 0 < f u ∧ f u ≤ H := hval u hu
            have hm_pos : 0 < (f u).natAbs := by omega
            have hm_le : ((f u).natAbs : ℝ) ≤ 1 * Real.exp ((n : ℝ) ^ α) := by
              rw [one_mul]; exact ((Nat.cast_le.mpr (by omega : (f u).natAbs ≤ H))).trans hH
            rw [← hPfull_eq]; exact hdvd _ hm_pos hm_le
      _ = Im.card * Dfull := by rw [Finset.sum_const, smul_eq_mul]
  have hDfull_le : (Dfull : ℝ) ≤ 3 * (n : ℝ) ^ α / Real.log (n : ℝ) := by
    refine (Nat.floor_le (by positivity)).trans_eq (by ring)
  have hmul_r : (1 / 4 : ℝ) * (n : ℝ) / Real.log (n : ℝ) ≤
      (Im.card : ℝ) * (3 * (n : ℝ) ^ α / Real.log (n : ℝ)) := by
    have h1 : (Pfull.card : ℝ) ≤ (Im.card : ℝ) * (Dfull : ℝ) := by exact_mod_cast hcard_le
    exact hraw.trans (h1.trans (mul_le_mul_of_nonneg_left hDfull_le (Nat.cast_nonneg _)))
  have hcancel : (1 / 4 : ℝ) * (n : ℝ) ≤ (Im.card : ℝ) * (3 * (n : ℝ) ^ α) := by
    have hm := mul_le_mul_of_nonneg_right hmul_r hlog_pos.le
    rw [div_mul_cancel₀ _ hlog_pos.ne', mul_assoc, div_mul_cancel₀ _ hlog_pos.ne'] at hm
    exact hm
  have hdiv3 : (1 / 12 : ℝ) * ((n : ℝ) / (n : ℝ) ^ α) ≤ (Im.card : ℝ) := by
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 3 * (n : ℝ) ^ α by positivity)
    calc (1 / 12 : ℝ) * ((n : ℝ) / (n : ℝ) ^ α) * (3 * (n : ℝ) ^ α)
        = (1 / 4 : ℝ) * (n : ℝ) := by field_simp; ring
      _ ≤ (Im.card : ℝ) * (3 * (n : ℝ) ^ α) := hcancel
  have hsub_eq : (n : ℝ) / (n : ℝ) ^ α = (n : ℝ) ^ (1 - α) := by
    rw [Real.rpow_sub hn_pos 1 α, Real.rpow_one]
  rwa [hsub_eq] at hdiv3

/-! ### 3. Branch A (Halted 3D Subgraph) Closure and 4-Band Core Refutation -/

private theorem rank3_fourBand_branch_A_contradiction
    {α β τ θ₁ θ₂ θ₃ θ₄ η_V C_log : ℝ} {T_max₄ s₄ n L₁ L₂ L₃ H D₁ D₂ D₃ D₁k D₂k D₃k D₄ Δ : ℕ}
    {c a₁ a₂ a₃ : ℤ} {P₁ P₂ P₃ P₄ : Finset ℕ}
    {U' : Finset (ℕ × ℕ × ℕ)} {G' : Finset ((ℕ × ℕ × ℕ) × ℕ)}
    {T' : Finset ((ℕ × ℕ × ℕ) × ℕ)}
    (_hθ₄_pos : 0 < θ₄) (_hηV : 0 < η_V) (hClog : 0 < C_log) (hsum : θ₁ + θ₂ + θ₃ + θ₄ = 1)
    (hn : 4 ≤ n) (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hL₃ : 1 ≤ L₃)
    (ha₁_pos : 0 < a₁) (ha₁_H : a₁.natAbs ≤ H)
    (ha₂_neg : a₂ < 0) (ha₂_H : a₂.natAbs ≤ H)
    (ha₃_ne : a₃ ≠ 0) (ha₃_H : a₃.natAbs ≤ H)
    (hH_exp : (H : ℝ) ≤ Real.exp ((n : ℝ) ^ α))
    (hL₁_le : (L₁ : ℝ) ≤ (n : ℝ) ^ β) (hL₂_le : (L₂ : ℝ) ≤ (n : ℝ) ^ β)
    (hL₃_le : (L₃ : ℝ) ≤ (n : ℝ) ^ τ) (hL123_le : ((L₁ * L₂ * L₃ : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β))
    (hIm_ge : (1 / 12 : ℝ) * (n : ℝ) ^ (1 - α) ≤
      (((box3 L₁ L₂ L₃).image fun u ↦
        c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)).card : ℝ))
    (hP₁_sub : P₁ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁))
    (hP₂_sub : P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂))
    (hP₃_sub : P₃ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₃))
    (hdisj12 : Disjoint P₁ P₂) (hdisj13 : Disjoint P₁ P₃) (hdisj23 : Disjoint P₂ P₃)
    (hP₁_nd : ∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁)
    (hP₂_nd1 : ∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁) (hP₂_nd2 : ∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₂)
    (hP₃_nd : ∀ p ∈ P₃, ¬ (p : ℤ) ∣ a₁)
    (hP₁_ge : (1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ) ≤ (P₁.card : ℝ))
    (hP₁_le : (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁)
    (hP₂_ge : (1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ) ≤ (P₂.card : ℝ))
    (hP₂_le : (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂)
    (hP₃_ge : (1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ) ≤ (P₃.card : ℝ))
    (hP₃_le : (P₃.card : ℝ) ≤ (n : ℝ) ^ θ₃)
    (hP₄_ge : (1 / 8) * (n : ℝ) ^ θ₄ / Real.log (n : ℝ) ≤ (P₄.card : ℝ))
    (hP₄_le : (P₄.card : ℝ) ≤ (n : ℝ) ^ θ₄)
    (hB_val : ∀ u ∈ box3 L₁ L₂ L₃,
      0 < c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
        c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ≤ H)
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
    (hU_sub : U' ⊆ box3 L₁ L₂ L₃) (hT_sub : T' ⊆ (P₁ ×ˢ (P₂ ×ˢ P₃)) ×ˢ P₄)
    (hdeg : ∀ u ∈ U', (P₄.filter fun p₄ ↦ (u, p₄) ∈ G').card < 2 * Δ)
    (hwit : ∀ q ∈ T', ∃ u ∈ U',
      (q.1.1 : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
      (q.1.2.1 : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
      (q.1.2.2 : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
      (u, q.2) ∈ G')
    (hΔ_pow : (Δ : ℝ) ^ 4 ≤ (s₄ : ℝ) * ((n : ℝ) ^ (-(η_V / 4))) ^ (-4 : ℝ) * (P₄.card : ℝ) ^ 3)
    (hT'_lb : P₁.card * P₂.card * P₃.card * P₄.card ≤
      2 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * T'.card)
    (hV_n : 8 * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + 1) *
        ((s₄ : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 * θ₄ / 4 + η_V / 4)) *
        ((n : ℝ) ^ (θ₄ / 4 - η_V) + 2) <
      (1 / 8) * (n : ℝ) ^ θ₄ / Real.log (n : ℝ))
    (hPack_n : 343 * (n : ℝ) ^ (2 * β) < (1 / 8) * (n : ℝ) ^ (1 - 3 * θ₄ / 4 - η_V))
    (hM1_n : ∀ (L₁ L₂ L₃ H D₁ D₂ D₃ D₄ V : ℕ) (c a₁ a₂ a₃ : ℤ) (P₁ P₂ P₃ : Finset ℕ)
      (M₁ : Finset (ℕ × ℕ × ℕ)),
      1 ≤ L₁ → 1 ≤ L₂ → 1 ≤ L₃ → 2 ≤ V → (n : ℝ) ^ (θ₄ / 4 - η_V) < ((V - 1 : ℕ) : ℝ) →
      (L₁ : ℝ) ≤ (n : ℝ) ^ β → (L₂ : ℝ) ≤ (n : ℝ) ^ β → (L₃ : ℝ) ≤ (n : ℝ) ^ τ →
      ((L₁ * L₂ * L₃ : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β) →
      (1 / 12 : ℝ) * (n : ℝ) ^ (1 - α) ≤
        (((box3 L₁ L₂ L₃).image fun u ↦
          c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)).card : ℝ) →
      P₁ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁) →
      P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂) →
      P₃ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₃) →
      Disjoint P₁ P₂ → Disjoint P₁ P₃ →
      (∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁) → (∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁) → (∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₂) →
      (∀ p ∈ P₃, ¬ (p : ℤ) ∣ a₁) →
      (1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ) ≤ (P₁.card : ℝ) → (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁ →
      (1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ) ≤ (P₂.card : ℝ) → (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂ →
      (1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ) ≤ (P₃.card : ℝ) → (P₃.card : ℝ) ≤ (n : ℝ) ^ θ₃ →
      (∀ u ∈ box3 L₁ L₂ L₃,
        0 < c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
          c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ≤ H) →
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
        (e.1 : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
        (e.2.1 : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
        (e.2.2 : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)).card) →
      (∀ e ∈ M₁, ¬ IsNonCollinear3 ((box3 L₁ L₂ L₃).filter fun u ↦
        (e.1 : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
        (e.2.1 : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
        (e.2.2 : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ))) →
      P₁.card * P₂.card * P₃.card ≤ 16 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * M₁.card → False)
    (hM2_n : ∀ (L₁ L₂ L₃ H D₁ D₂ D₃ D₁k D₂k D₃k D₄ V : ℕ) (c a₁ a₂ a₃ : ℤ)
      (P₁ P₂ P₃ : Finset ℕ) (M₂ : Finset (ℕ × ℕ × ℕ)),
      1 ≤ L₁ → 1 ≤ L₂ → 1 ≤ L₃ → 1 ≤ V → (n : ℝ) ^ (θ₄ / 4 - η_V) < (V : ℝ) →
      0 < a₁ → a₁.natAbs ≤ H → a₂ < 0 → a₂.natAbs ≤ H → a₃ ≠ 0 → a₃.natAbs ≤ H →
      (H : ℝ) ≤ Real.exp ((n : ℝ) ^ α) →
      (L₁ : ℝ) ≤ (n : ℝ) ^ β → (L₂ : ℝ) ≤ (n : ℝ) ^ β → (L₃ : ℝ) ≤ (n : ℝ) ^ τ →
      ((L₁ * L₂ * L₃ : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β) →
      (1 / 12 : ℝ) * (n : ℝ) ^ (1 - α) ≤
        (((box3 L₁ L₂ L₃).image fun u ↦
          c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)).card : ℝ) →
      P₁ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁) →
      P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂) →
      P₃ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₃) →
      Disjoint P₁ P₃ →
      (∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁) → (∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁) → (∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₂) →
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
          (e.1 : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
          (e.2.1 : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) ∧
          (e.2.2 : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)
        V ≤ Se.card ∧ IsNonCollinear3 Se ∧
        ∃ (nv : ℤ × ℤ × ℤ) (dv : ℤ), IsPrimVec3 nv ∧ (nv.1 ≠ 0 ∨ nv.2.1 ≠ 0) ∧
          ∀ u ∈ Se, onPlane3 nv dv u) →
      P₁.card * P₂.card * P₃.card ≤ 16 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * M₂.card → False) :
    False := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hP₁_pos : 0 < P₁.card := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hP₁_ge)
  have hP₂_pos : 0 < P₂.card := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hP₂_ge)
  have hP₃_pos : 0 < P₃.card := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hP₃_ge)
  have hP₄_pos : 0 < P₄.card := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hP₄_ge)
  let f : ℕ × ℕ × ℕ → ℤ := fun u ↦ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)
  obtain ⟨hM_card, hM_mult⟩ := heavy_triples_extract_3d hT_sub hdeg hwit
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
  -- Bound Δ from Δ^4 ≤ s₄ * n^η_V * |P₄|^3 and set V := ⌊n^(θ₄/4 - η_V)⌋₊ + 2.
  have hΔ_le : (Δ : ℝ) ≤ (s₄ : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 * θ₄ / 4 + η_V / 4) := by
    have h1 : (Δ : ℝ) ^ 4 ≤ (s₄ : ℝ) * (n : ℝ) ^ (3 * θ₄ + η_V) := by
      have hlam : ((n : ℝ) ^ (-(η_V / 4))) ^ (-4 : ℝ) = (n : ℝ) ^ η_V := by
        rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
      have hP3 : (P₄.card : ℝ) ^ 3 ≤ (n : ℝ) ^ (3 * θ₄) := by
        have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hP₄_le 3
        rwa [← Real.rpow_natCast ((n : ℝ) ^ θ₄), ← Real.rpow_mul hn_pos.le,
          show θ₄ * ((3 : ℕ) : ℝ) = 3 * θ₄ by ring] at h
      calc (Δ : ℝ) ^ 4
          ≤ (s₄ : ℝ) * (n : ℝ) ^ η_V * (P₄.card : ℝ) ^ 3 := by rwa [hlam] at hΔ_pow
        _ ≤ (s₄ : ℝ) * (n : ℝ) ^ η_V * (n : ℝ) ^ (3 * θ₄) :=
            mul_le_mul_of_nonneg_left hP3 (by positivity)
        _ = (s₄ : ℝ) * (n : ℝ) ^ (3 * θ₄ + η_V) := by
            rw [Real.rpow_add hn_pos]; ring
    have h4 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (Δ : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg _),
      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one,
      Real.mul_rpow (Nat.cast_nonneg _) (by positivity), ← Real.rpow_mul hn_pos.le,
      show (3 * θ₄ + η_V) * (1 / 4 : ℝ) = 3 * θ₄ / 4 + η_V / 4 by ring] at h4
    exact h4
  set V := ⌊(n : ℝ) ^ (θ₄ / 4 - η_V)⌋₊ + 2
  have hV2 : 2 ≤ V := by omega
  have hV1_gt : (n : ℝ) ^ (θ₄ / 4 - η_V) < ((V - 1 : ℕ) : ℝ) := by
    have : V - 1 = ⌊(n : ℝ) ^ (θ₄ / 4 - η_V)⌋₊ + 1 := by omega
    rw [this]; push_cast; exact Nat.lt_floor_add_one _
  have hV_gt : (n : ℝ) ^ (θ₄ / 4 - η_V) < (V : ℝ) :=
    hV1_gt.trans (by exact_mod_cast (by omega : V - 1 < V))
  have hV_le_r : (V : ℝ) ≤ (n : ℝ) ^ (θ₄ / 4 - η_V) + 2 := by
    dsimp only [V]; push_cast
    linarith [Nat.floor_le (show (0 : ℝ) ≤ (n : ℝ) ^ (θ₄ / 4 - η_V) by positivity)]
  have hM_sol : ∀ e ∈ M, V ≤ ((box3 L₁ L₂ L₃).filter fun u ↦
      (e.1 : ℤ) ∣ f u ∧ (e.2.1 : ℤ) ∣ f u ∧ (e.2.2 : ℤ) ∣ f u).card := fun e he ↦ by
    set Se := (box3 L₁ L₂ L₃).filter fun u ↦
      (e.1 : ℤ) ∣ f u ∧ (e.2.1 : ℤ) ∣ f u ∧ (e.2.2 : ℤ) ∣ f u
    have hU_le : (U'.filter fun u ↦ (e.1 : ℤ) ∣ f u ∧ (e.2.1 : ℤ) ∣ f u ∧
        (e.2.2 : ℤ) ∣ f u).card ≤ Se.card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hU_sub)
    have hP4_bd : P₄.card ≤ 8 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * Δ * Se.card := by
      have hmul : P₁.card * P₂.card * P₃.card * P₄.card ≤
          P₁.card * P₂.card * P₃.card * (8 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * Δ * Se.card) := by
        calc P₁.card * P₂.card * P₃.card * P₄.card
            ≤ 2 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * T'.card := hT'_lb
          _ ≤ 2 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) *
                (4 * (P₁.card * P₂.card * P₃.card) * Δ * Se.card) :=
              Nat.mul_le_mul_left _ ((hM_mult e he).trans (Nat.mul_le_mul_left _ hU_le))
          _ = P₁.card * P₂.card * P₃.card *
                (8 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * Δ * Se.card) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (Nat.mul_pos hP₁_pos hP₂_pos) hP₃_pos)
    by_contra hlt; push Not at hlt
    have hP4_r : (P₄.card : ℝ) ≤
        8 * ((Nat.log 2 D₄ + 1 : ℕ) : ℝ) ^ (T_max₄ + 1) * (Δ : ℝ) * (V : ℝ) := by
      have h1 : P₄.card ≤ 8 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * Δ * V :=
        hP4_bd.trans (Nat.mul_le_mul_left _ hlt.le)
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
        (Nat.cast_le (α := ℝ)).mpr h1
    have hK4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hl4 (T_max₄ + 1)
    have hprod := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hK4
      (by norm_num : (0 : ℝ) ≤ 8)) hΔ_le (Nat.cast_nonneg _) (by positivity))
      hV_le_r (Nat.cast_nonneg _) (by positivity)
    exact not_lt_of_ge (hP₄_ge.trans (hP4_r.trans hprod)) hV_n
  -- Helper: every e ∈ M has m = e.1 * e.2.1 * e.2.2 coprime to a₁ and V * m > 343 * L₁ * L₂ * L₃.
  have hM_cop_pack : ∀ e ∈ M,
      let m := e.1 * e.2.1 * e.2.2
      Nat.Coprime m a₁.natAbs ∧ IsCoprime (m : ℤ) a₁ ∧
      ((box3 L₁ L₂ L₃).filter fun u ↦ (e.1 : ℤ) ∣ f u ∧ (e.2.1 : ℤ) ∣ f u ∧ (e.2.2 : ℤ) ∣ f u) =
        ((box3 L₁ L₂ L₃).filter fun u ↦ (m : ℤ) ∣ f u) ∧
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
        (e.1 : ℤ) ∣ f u ∧ (e.2.1 : ℤ) ∣ f u ∧ (e.2.2 : ℤ) ∣ f u) =
        ((box3 L₁ L₂ L₃).filter fun u ↦ ((e.1 * e.2.1 * e.2.2 : ℕ) : ℤ) ∣ f u) := by
      ext u; simp only [Finset.mem_filter, Nat.cast_mul]
      refine and_congr_right fun _ ↦ ⟨fun ⟨h1, h2, h3⟩ ↦
        (hc13.mul_left hc23).mul_dvd (hc12.mul_dvd h1 h2) h3, fun h ↦
        ⟨dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) h,
         dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) h,
         dvd_trans (dvd_mul_left _ _) h⟩⟩
    have hgt1 := mem_scaledPrimeBand_gt (hP₁_sub hp1)
    have hgt2 := mem_scaledPrimeBand_gt (hP₂_sub hp2)
    have hgt3 := mem_scaledPrimeBand_gt (hP₃_sub hp3)
    have hVm_gt : (1 / 8 : ℝ) * (n : ℝ) ^ (1 - 3 * θ₄ / 4 - η_V) <
        ((V * (e.1 * e.2.1 * e.2.2) : ℕ) : ℝ) := by
      push_cast
      have hm := mul_lt_mul'' hV_gt
        (mul_lt_mul'' (mul_lt_mul'' hgt1 hgt2 (by positivity) (by positivity))
          hgt3 (by positivity) (by positivity))
        (by positivity) (by positivity)
      refine lt_of_eq_of_lt ?_ hm
      rw [show (n : ℝ) ^ (θ₄ / 4 - η_V) * ((1 / 2 : ℝ) * (n : ℝ) ^ θ₁ *
          ((1 / 2 : ℝ) * (n : ℝ) ^ θ₂) * ((1 / 2 : ℝ) * (n : ℝ) ^ θ₃)) =
        (1 / 8 : ℝ) * ((n : ℝ) ^ (θ₄ / 4 - η_V) * (n : ℝ) ^ θ₁ * (n : ℝ) ^ θ₂ * (n : ℝ) ^ θ₃) by
          ring, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      congr 2; linarith
    have hL_r : ((343 * (L₁ * L₂ * L₃) : ℕ) : ℝ) < ((V * (e.1 * e.2.1 * e.2.2) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact (mul_le_mul_of_nonneg_left hL123_le (by norm_num)).trans_lt (hPack_n.trans hVm_gt)
    exact ⟨hcop_nat, hcop_int, heq_set, Nat.cast_lt.mp hL_r⟩
  -- Branch B3 (M₀ = ∅): no e ∈ M can be non-coplanar.
  have hM_cop : ∀ e ∈ M, ¬ IsNonCoplanar3 ((box3 L₁ L₂ L₃).filter fun u ↦
      (e.1 : ℤ) ∣ f u ∧ (e.2.1 : ℤ) ∣ f u ∧ (e.2.2 : ℤ) ∣ f u) := fun e he hnc ↦ by
    obtain ⟨_, hcop_int, heq_set, hVm_gt⟩ := hM_cop_pack e he
    have hV_le := hM_sol e he
    rw [heq_set] at hnc hV_le
    have hpack := branch_M0_packing_bound hcop_int hnc
    have := (Nat.mul_le_mul_right _ hV_le).trans hpack
    omega
  -- Split M into M₁ (collinear) and M₂ (coplanar non-collinear); B5 forces M₂ non-horizontal.
  set M₁ := M.filter fun e ↦ ¬ IsNonCollinear3 ((box3 L₁ L₂ L₃).filter fun u ↦
    (e.1 : ℤ) ∣ f u ∧ (e.2.1 : ℤ) ∣ f u ∧ (e.2.2 : ℤ) ∣ f u)
  set M₂ := M.filter fun e ↦ IsNonCollinear3 ((box3 L₁ L₂ L₃).filter fun u ↦
    (e.1 : ℤ) ∣ f u ∧ (e.2.1 : ℤ) ∣ f u ∧ (e.2.2 : ℤ) ∣ f u)
  have hM_split : M.card ≤ M₁.card + M₂.card := by
    have hsub : M ⊆ M₁ ∪ M₂ := fun e he ↦ by
      by_cases hnc : IsNonCollinear3 ((box3 L₁ L₂ L₃).filter fun u ↦
          (e.1 : ℤ) ∣ f u ∧ (e.2.1 : ℤ) ∣ f u ∧ (e.2.2 : ℤ) ∣ f u)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, hnc⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hnc⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcap6H : ∀ m : ℕ, 0 < m → m ≤ 6 * H →
      (P₁.filter fun p ↦ p ∣ m).card ≤ D₁ ∧ (P₂.filter fun p ↦ p ∣ m).card ≤ D₂ ∧
      (P₃.filter fun p ↦ p ∣ m).card ≤ D₃ := fun m hm0 hm6 ↦ by
    refine hcap_du m hm0 ?_
    have h1 : (m : ℝ) ≤ 6 * (H : ℝ) := by exact_mod_cast hm6
    have h2 : (6 : ℝ) ≤ 8 * (n : ℝ) ^ (2 : ℕ) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n))
      linarith
    exact h1.trans (mul_le_mul h2 hH_exp (Nat.cast_nonneg _) (by positivity))
  by_cases hM1_big : M.card ≤ 2 * M₁.card
  · exact hM1_n L₁ L₂ L₃ H D₁ D₂ D₃ D₄ V c a₁ a₂ a₃ P₁ P₂ P₃ M₁
      hL₁ hL₂ hL₃ hV2 hV1_gt hL₁_le hL₂_le hL₃_le hL123_le hIm_ge
      hP₁_sub hP₂_sub hP₃_sub hdisj12 hdisj13 hP₁_nd hP₂_nd1 hP₂_nd2 hP₃_nd
      hP₁_ge hP₁_le hP₂_ge hP₂_le hP₃_ge hP₃_le hB_val
      (fun m hm0 hm6 ↦ (hcap6H m hm0 hm6).1)
      (fun m hm0 hm6 ↦ (hcap6H m hm0 hm6).2.1)
      (fun m hm0 hm6 ↦ (hcap6H m hm0 hm6).2.2)
      hD₁_le hD₂_le hD₃_le hl1 hl2 hl3 hl4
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
          (e.1 : ℤ) ∣ f u ∧ (e.2.1 : ℤ) ∣ f u ∧ (e.2.2 : ℤ) ∣ f u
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
        (e.1 : ℤ) ∣ f u ∧ (e.2.1 : ℤ) ∣ f u ∧ (e.2.2 : ℤ) ∣ f u
      have hSe_pos : 0 < Se.card := lt_of_lt_of_le (by omega) (hM_sol e heM)
      obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hSe_pos
      obtain ⟨hcop_nat, _, heq_set, hVm_gt⟩ := hM_cop_pack e heM
      have hSe_sub : Se ⊆ (box3 L₁ L₂ L₃).filter fun u ↦
          u.2.2 = u₀.2.2 ∧ ((e.1 * e.2.1 * e.2.2 : ℕ) : ℤ) ∣ f u := fun u hu ↦ by
        have hu' : u ∈ (box3 L₁ L₂ L₃).filter fun u ↦ ((e.1 * e.2.1 * e.2.2 : ℕ) : ℤ) ∣ f u := by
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
    exact hM2_n L₁ L₂ L₃ H D₁ D₂ D₃ D₁k D₂k D₃k D₄ V c a₁ a₂ a₃ P₁ P₂ P₃ M₂
      hL₁ hL₂ hL₃ (by omega) hV_gt ha₁_pos ha₁_H ha₂_neg ha₂_H ha₃_ne ha₃_H hH_exp
      hL₁_le hL₂_le hL₃_le hL123_le hIm_ge
      hP₁_sub hP₂_sub hP₃_sub hdisj13 hP₁_nd hP₂_nd1 hP₂_nd2 hP₃_nd
      hP₁_ge hP₁_le hP₂_ge hP₂_le hP₃_ge hP₃_le hcap_du hcap_ker
      hD₁_le hD₂_le hD₃_le hD₁k_le hD₂k_le hD₃k_le hl1 hl2 hl3 hl1k hl2k hl3k hl4
      ((Finset.filter_subset _ _).trans hM_sub) hM2_spec
      (hM_lb.trans (calc 4 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * M.card
          ≤ 4 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * (2 * M₂.card) :=
            Nat.mul_le_mul_left _ hM2_big
        _ = 8 * ((Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * M₂.card) := by ring
        _ ≤ 16 * ((Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * M₂.card) :=
            Nat.mul_le_mul_right _ (by decide)
        _ = 16 * (Nat.log 2 D₄ + 1) ^ (T_max₄ + 1) * M₂.card := by ring))

private theorem rank3_fourBand_superChebyshev_bands
    {α β τ θ₁ θ₂ θ₃ θ₄ η_V : ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hα : 0 < α) (hτ : 0 ≤ τ) (hβ : 0 < β) (hηV : 0 < η_V)
    (hθ₄ : α < θ₄) (hθ₁ : θ₄ < θ₁) (hθ₃ : θ₁ < θ₃) (hθ₂ : θ₃ < θ₂)
    (hsum : θ₁ + θ₂ + θ₃ + θ₄ = 1)
    (hηV_lt : η_V < θ₄ / 4)
    (hM0_pack : 2 * β < 1 - 3 * θ₄ / 4 - η_V)
    (hB1 : β + τ + 3 * α < θ₁ + θ₂ + θ₃)
    (hB_Line1 : 2 * α + β < θ₁ + θ₂)
    (hB_Line2 : β < θ₁ / 2 + θ₂)
    (hB_Step : β < θ₁ + θ₂ + θ₃ / 3)
    (hB_Pack : 2 * β < 1 - 2 * θ₃ / 3)
    (hB_Yes4 : 2 * β < 1 - θ₁ / 2 - θ₃ / 3)
    (hB_Term3 : 2 * β < θ₁ + 2 * θ₂ + 2 * θ₃ / 3 - α)
    (hKer : 2 * β < 1 - α + θ₄ / 4 - η_V)
    (hMax2 : β < θ₄ / 4 - η_V + θ₂)
    (hL3_1 : τ < θ₄ / 4 - η_V + θ₁)
    (hτ_lt : τ < θ₄ / 4 + θ₃ / 3 - η_V)
    (hFlat1 : 2 * β - θ₄ / 2 + 2 * η_V < (k : ℝ) * θ₁)
    (hFlat2 : ((k - 2 : ℕ) : ℝ) * (2 * β - θ₄ / 2 + 2 * η_V) + 2 * α < (k : ℝ) * θ₂)
    (hB4_line1 : β + τ + 2 * α - θ₄ / 2 + 2 * η_V < θ₁ + θ₂)
    (hB4_line1_z : β + 2 * α - θ₄ / 4 + η_V < θ₁ + θ₂)
    (hB4_line2 : τ + α - θ₄ / 4 + η_V < θ₂)
    (hB4_line3 : τ - θ₄ / 4 + η_V < θ₁ / 2)
    (hB4_line4 : β + τ - θ₄ / 2 + 2 * η_V < θ₁ / 2 + θ₂)
    (hB4_pack : 2 * β - 3 * θ₄ / 4 + 3 * η_V < 1 - θ₄ - 2 * θ₃ / 3)
    (hB4_step : β + τ - θ₄ / 2 + 2 * η_V < θ₁ + θ₂ + θ₃ / 3)
    (hM1_1 : 2 * β + τ - θ₄ - 2 * θ₃ / 3 + 4 * η_V < θ₁ + θ₂)
    (hM1_2 : ((k - 1 : ℕ) : ℝ) * (2 * β + τ - θ₄ - 2 * θ₃ / 3 + 4 * η_V) + α < (k : ℝ) * θ₂)
    (hM1_k : 2 * β + τ - θ₄ - 2 * θ₃ / 3 + 4 * η_V < (k : ℝ) * θ₁)
    (h4α : 4 * α < 1 - θ₄)
    (hQ2 : β + τ < θ₄ / 4 - η_V + θ₂)
    (hGmax : 2 * β + τ - 1 + α - θ₄ / 4 + η_V < θ₁)
    (hDu1 : 2 * β + τ - θ₄ / 2 + 3 * η_V < (k : ℝ) * θ₁)
    (hDu2 : ((k - 2 : ℕ) : ℝ) * (2 * β + τ - θ₄ / 2 + 3 * η_V) + 2 * α < (k : ℝ) * θ₂)
    (hKer1 : 4 * β - 1 + α - θ₄ / 2 + 3 * η_V < (k : ℝ) * θ₁)
    (hKer2 : ((k - 2 : ℕ) : ℝ) * (4 * β - 1 + α - θ₄ / 2 + 3 * η_V) + 2 * α < (k : ℝ) * θ₂) :
    ¬ ThinBoxRank3StrongDivisorConjecture τ α β := by
  intro ⟨_, _, _, hconj⟩
  have hθ₄_pos : 0 < θ₄ := by linarith
  have hθ₁_pos : 0 < θ₁ := by linarith
  have hθ₃_pos : 0 < θ₃ := by linarith
  have hθ₂_pos : 0 < θ₂ := by linarith
  have hα_lt1 : α < 1 := by linarith
  set C_log : ℝ := 1 / Real.log 2 + 1
  have hClog : 0 < C_log := by
    have : 0 < Real.log 2 := Real.log_pos one_lt_two
    dsimp only [C_log]; positivity
  set η₀ : ℝ := η_V / 4
  have hη₀_pos : 0 < η₀ := by dsimp only [η₀]; linarith
  set T_max₄ : ℕ := ⌊(2 * β + α + 1) / η₀⌋₊ + 1
  have hT4_ge1 : 1 ≤ T_max₄ := Nat.succ_pos _
  set s₄ : ℕ := ⌊2 * β / θ₄⌋₊ + 1
  have hs₄_gt : 2 * β < ((s₄ + 1 : ℕ) : ℝ) * θ₄ := by
    have := (div_lt_iff₀ hθ₄_pos).mp (Nat.lt_floor_add_one (2 * β / θ₄))
    push_cast [s₄]; linarith
  have hT4_gt : (2 * β + α + 1) / η₀ < (T_max₄ : ℝ) := by
    push_cast [T_max₄]; exact Nat.lt_floor_add_one _
  have hhalt_ev : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ (2 * β) * ((3 / θ₄) * (n : ℝ) ^ α) * ((n : ℝ) ^ (-η₀)) ^ T_max₄ < 1 := by
    have hexp : 2 * β + α - (T_max₄ : ℝ) * η₀ < 0 := by
      have := (div_lt_iff₀ hη₀_pos).mp hT4_gt; linarith
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ),
      eventually_rpow_lt_const_mul_rpow (γ₁ := 2 * β + α - (T_max₄ : ℝ) * η₀) (γ₂ := 0)
        (c := θ₄ / 3) (by positivity) hexp] with n hn h
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [Real.rpow_zero] at h
    have hm := mul_lt_mul_of_pos_left h (show (0 : ℝ) < 3 / θ₄ by positivity)
    rw [show 3 / θ₄ * (θ₄ / 3 * 1) = 1 by field_simp] at hm
    refine lt_of_eq_of_lt ?_ hm
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-η₀)), ← Real.rpow_mul hn_pos.le,
      show (n : ℝ) ^ (2 * β) * ((3 / θ₄) * (n : ℝ) ^ α) * (n : ℝ) ^ (-η₀ * (T_max₄ : ℝ)) =
        (3 / θ₄) * ((n : ℝ) ^ (2 * β) * (n : ℝ) ^ α * (n : ℝ) ^ (-η₀ * (T_max₄ : ℝ))) by ring,
      ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    congr 2; ring
  have hV_ev : ∀ᶠ n : ℕ in Filter.atTop,
      8 * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + 1) *
        ((s₄ : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 * θ₄ / 4 + η_V / 4)) *
        ((n : ℝ) ^ (θ₄ / 4 - η_V) + 2) <
      (1 / 8) * (n : ℝ) ^ θ₄ / Real.log (n : ℝ) := by
    set Cv : ℝ := 24 * C_log ^ (T_max₄ + 1) * (s₄ : ℝ) ^ (1 / 4 : ℝ)
    have hCv_pos : 0 < Cv := by
      have hs4_pos : (0 : ℝ) < (s₄ : ℝ) := by exact_mod_cast (by omega : 0 < s₄)
      dsimp only [Cv]; positivity
    have hlt := eventually_polylog_rpow_lt (T_max₄ + 2) (γ₁ := θ₄ - 3 * η_V / 4) (γ₂ := θ₄)
      (c := 1 / (8 * Cv)) (by positivity) (by linarith)
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hlt] with n hn h
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (θ₄ / 4 - η_V) :=
      Real.one_le_rpow h1n (by linarith)
    refine (lt_div_iff₀ hlog_pos).mpr ?_
    have hm := mul_lt_mul_of_pos_left h hCv_pos
    have hCv_ne : Cv ≠ 0 := hCv_pos.ne'
    rw [show Cv * (1 / (8 * Cv) * (n : ℝ) ^ θ₄) = (1 / 8) * (n : ℝ) ^ θ₄ by
      field_simp [hCv_ne]] at hm
    have hle : 8 * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + 1) *
        ((s₄ : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 * θ₄ / 4 + η_V / 4)) *
        ((n : ℝ) ^ (θ₄ / 4 - η_V) + 2) * Real.log (n : ℝ) ≤
        Cv * ((Real.log (n : ℝ)) ^ (T_max₄ + 2) * (n : ℝ) ^ (θ₄ - 3 * η_V / 4)) := by
      have h2 : (n : ℝ) ^ (θ₄ / 4 - η_V) + 2 ≤ 3 * (n : ℝ) ^ (θ₄ / 4 - η_V) := by linarith
      calc 8 * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + 1) *
              ((s₄ : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 * θ₄ / 4 + η_V / 4)) *
              ((n : ℝ) ^ (θ₄ / 4 - η_V) + 2) * Real.log (n : ℝ)
          ≤ 8 * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + 1) *
              ((s₄ : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 * θ₄ / 4 + η_V / 4)) *
              (3 * (n : ℝ) ^ (θ₄ / 4 - η_V)) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2
              (mul_nonneg (mul_nonneg (by norm_num)
                (pow_nonneg (mul_nonneg hClog.le hlog_pos.le) _))
                (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)))) hlog_pos.le
        _ = Cv * ((Real.log (n : ℝ)) ^ (T_max₄ + 2) * (n : ℝ) ^ (θ₄ - 3 * η_V / 4)) := by
            rw [mul_pow, show (Real.log (n : ℝ)) ^ (T_max₄ + 2) =
                (Real.log (n : ℝ)) ^ (T_max₄ + 1) * Real.log (n : ℝ) by rw [pow_succ],
              show θ₄ - 3 * η_V / 4 = (3 * θ₄ / 4 + η_V / 4) + (θ₄ / 4 - η_V) by ring,
              Real.rpow_add hn_pos (3 * θ₄ / 4 + η_V / 4) (θ₄ / 4 - η_V)]
            dsimp only [Cv]; ring
    exact hle.trans_lt hm
  have hPack_ev := eventually_rpow_lt_const_mul_rpow (γ₁ := 2 * β)
    (γ₂ := 1 - 3 * θ₄ / 4 - η_V) (c := 1 / 2744) (by norm_num) hM0_pack
  have hdisj41_ev := eventually_rpow_lt_const_mul_rpow (γ₁ := θ₄) (γ₂ := θ₁)
    (c := 1 / 2) (by norm_num) hθ₁
  have hdisj13_ev := eventually_rpow_lt_const_mul_rpow (γ₁ := θ₁) (γ₂ := θ₃)
    (c := 1 / 2) (by norm_num) hθ₃
  have hdisj32_ev := eventually_rpow_lt_const_mul_rpow (γ₁ := θ₃) (γ₂ := θ₂)
    (c := 1 / 2) (by norm_num) hθ₂
  have hBrB_ev := eventually_close_branch_B (T_max₄ := T_max₄) (C_log := C_log)
    hα hτ hβ hClog hT4_ge1 hθ₄ hθ₁ hθ₃ hθ₂ hsum hB1 hB_Line1 hB_Line2 hB_Step
    hB_Pack hB_Yes4 hB_Term3
  have hBrM1_ev := eventually_close_branch_M1 (k := k) (T_max₄ := T_max₄) (C_log := C_log)
    hk hα hτ hβ hηV hClog hθ₄ hθ₁ hθ₃ hθ₂ hsum hB1 hKer hMax2 hL3_1 hτ_lt
    hFlat1 hFlat2 hB4_line1 hB4_line1_z hB4_line2 hB4_line3 hB4_line4 hB4_pack hB4_step
    hM1_1 hM1_2 hM1_k
  have hBrM2_ev := eventually_close_branch_M2_nonhoriz (k := k) (T_max₄ := T_max₄) (C_log := C_log)
    hk hα hτ hβ hηV hClog hθ₄ hθ₁ hθ₃ hθ₂ hsum h4α hKer hQ2 hGmax hDu1 hDu2 hKer1 hKer2
  have hev_all : ∀ᶠ n : ℕ in Filter.atTop,
      4 ≤ n ∧ 1 ≤ Real.log (n : ℝ) ∧
      ((n : ℝ) ^ θ₄ < (1 / 2) * (n : ℝ) ^ θ₁ ∧
        (n : ℝ) ^ θ₁ < (1 / 2) * (n : ℝ) ^ θ₃ ∧
        (n : ℝ) ^ θ₃ < (1 / 2) * (n : ℝ) ^ θ₂) ∧
      ((n : ℝ) ^ (2 * β) * ((3 / θ₄) * (n : ℝ) ^ α) * ((n : ℝ) ^ (-η₀)) ^ T_max₄ < 1) ∧
      (8 * (C_log * Real.log (n : ℝ)) ^ (T_max₄ + 1) *
          ((s₄ : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 * θ₄ / 4 + η_V / 4)) *
          ((n : ℝ) ^ (θ₄ / 4 - η_V) + 2) <
        (1 / 8) * (n : ℝ) ^ θ₄ / Real.log (n : ℝ)) ∧
      (343 * (n : ℝ) ^ (2 * β) < (1 / 8) * (n : ℝ) ^ (1 - 3 * θ₄ / 4 - η_V)) ∧
      (∀ m : ℕ, 0 < m → (m : ℝ) ≤ 6 * (n : ℝ) ^ (2 * β) →
        ((scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₄)).filter fun p ↦ p ∣ m).card ≤ s₄) ∧
      (((Nat.log 2 ⌊(3 / θ₁) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤
          C_log * Real.log (n : ℝ) ∧
        ((Nat.log 2 ⌊(3 / θ₂) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤
          C_log * Real.log (n : ℝ) ∧
        ((Nat.log 2 ⌊(3 / θ₃) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤
          C_log * Real.log (n : ℝ) ∧
        ((Nat.log 2 ⌊(3 / θ₄) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤
          C_log * Real.log (n : ℝ) ∧
        ((Nat.log 2 ⌊(5 / θ₁) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤
          C_log * Real.log (n : ℝ) ∧
        ((Nat.log 2 ⌊(5 / θ₂) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤
          C_log * Real.log (n : ℝ) ∧
        ((Nat.log 2 ⌊(5 / θ₃) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤
          C_log * Real.log (n : ℝ)) := by
    have hlog1 := tendsto_natCast_atTop_atTop.eventually
      (Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ))
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hlog1,
      hdisj41_ev, hdisj13_ev, hdisj32_ev, hhalt_ev, hV_ev, hPack_ev,
      eventually_band_divisors_const_le (θ := θ₄) (γ_m := 2 * β) (s := s₄) (C_m := 6)
        (by norm_num) hs₄_gt,
      eventually_log_divisor_cd_cap_le (C_d := 3) (by norm_num) hα_lt1 hθ₁_pos,
      eventually_log_divisor_cd_cap_le (C_d := 3) (by norm_num) hα_lt1 hθ₂_pos,
      eventually_log_divisor_cd_cap_le (C_d := 3) (by norm_num) hα_lt1 hθ₃_pos,
      eventually_log_divisor_cd_cap_le (C_d := 3) (by norm_num) hα_lt1 hθ₄_pos,
      eventually_log_divisor_cd_cap_le (C_d := 5) (by norm_num) hα_lt1 hθ₁_pos,
      eventually_log_divisor_cd_cap_le (C_d := 5) (by norm_num) hα_lt1 hθ₂_pos,
      eventually_log_divisor_cd_cap_le (C_d := 5) (by norm_num) hα_lt1 hθ₃_pos]
      with n hn hl1g hd41 hd13 hd32 hha hv hpk hs4 l1 l2 l3 l4 l1k l2k l3k
    refine ⟨hn, hl1g, ⟨hd41, hd13, hd32⟩, hha, hv, ?_, hs4, l1, l2, l3, l4, l1k, l2k, l3k⟩
    have hm := mul_lt_mul_of_pos_left hpk (by norm_num : (0 : ℝ) < 343)
    rwa [show 343 * (1 / 2744 * (n : ℝ) ^ (1 - 3 * θ₄ / 4 - η_V)) =
      (1 / 8) * (n : ℝ) ^ (1 - 3 * θ₄ / 4 - η_V) by ring] at hm
  have hev_caps : ∀ᶠ n : ℕ in Filter.atTop,
      (∀ m : ℕ, 0 < m → (m : ℝ) ≤ 8 * (n : ℝ) ^ (2 : ℕ) * Real.exp ((n : ℝ) ^ α) →
        ((scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁)).filter fun p ↦ p ∣ m).card ≤
          ⌊(3 / θ₁) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ ∧
        ((scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂)).filter fun p ↦ p ∣ m).card ≤
          ⌊(3 / θ₂) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ ∧
        ((scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₃)).filter fun p ↦ p ∣ m).card ≤
          ⌊(3 / θ₃) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊) ∧
      (∀ m : ℕ, 0 < m → (m : ℝ) ≤ 1 * Real.exp ((n : ℝ) ^ α) →
        ((scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₄)).filter fun p ↦ p ∣ m).card ≤
          ⌊(3 / θ₄) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊) ∧
      (∀ m : ℕ, 0 < m → (m : ℝ) ≤ 16 * (n : ℝ) ^ (3 : ℕ) * Real.exp (2 * (n : ℝ) ^ α) →
        ((scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁)).filter fun p ↦ p ∣ m).card ≤
          ⌊(5 / θ₁) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ ∧
        ((scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂)).filter fun p ↦ p ∣ m).card ≤
          ⌊(5 / θ₂) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ ∧
        ((scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₃)).filter fun p ↦ p ∣ m).card ≤
          ⌊(5 / θ₃) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊) := by
    filter_upwards [
      eventually_scaledPrimeBand_divisors_le_poly_exp (C_p := 8) (c_e := 1) (d_p := 2)
        (by norm_num) one_pos hα hθ₁_pos,
      eventually_scaledPrimeBand_divisors_le_poly_exp (C_p := 8) (c_e := 1) (d_p := 2)
        (by norm_num) one_pos hα hθ₂_pos,
      eventually_scaledPrimeBand_divisors_le_poly_exp (C_p := 8) (c_e := 1) (d_p := 2)
        (by norm_num) one_pos hα hθ₃_pos,
      eventually_scaledPrimeBand_divisors_le_mul_exp (C_m := 1) one_pos hα hθ₄_pos,
      eventually_scaledPrimeBand_divisors_le_poly_exp (C_p := 16) (c_e := 2) (d_p := 3)
        (by norm_num) (by norm_num) hα hθ₁_pos,
      eventually_scaledPrimeBand_divisors_le_poly_exp (C_p := 16) (c_e := 2) (d_p := 3)
        (by norm_num) (by norm_num) hα hθ₂_pos,
      eventually_scaledPrimeBand_divisors_le_poly_exp (C_p := 16) (c_e := 2) (d_p := 3)
        (by norm_num) (by norm_num) hα hθ₃_pos]
      with n c1 c2 c3 c4 c1k c2k c3k
    refine ⟨fun m h0 hle ↦ ⟨?_, ?_, ?_⟩, c4, fun m h0 hle ↦ ⟨?_, ?_, ?_⟩⟩
    · simpa only [one_mul, show (2 : ℝ) * 1 + 1 = 3 by norm_num] using c1 m h0 (by simpa using hle)
    · simpa only [one_mul, show (2 : ℝ) * 1 + 1 = 3 by norm_num] using c2 m h0 (by simpa using hle)
    · simpa only [one_mul, show (2 : ℝ) * 1 + 1 = 3 by norm_num] using c3 m h0 (by simpa using hle)
    · simpa only [show (2 : ℝ) * 2 + 1 = 5 by norm_num] using c1k m h0 hle
    · simpa only [show (2 : ℝ) * 2 + 1 = 5 by norm_num] using c2k m h0 hle
    · simpa only [show (2 : ℝ) * 2 + 1 = 5 by norm_num] using c3k m h0 hle
  have hev_final : ∀ᶠ n : ℕ in Filter.atTop,
      (∀ S T : GeneralizedAP, S.dim + T.dim ≤ 3 →
        (gapRank2FiberCount S T : ℝ) ≤ (n : ℝ) ^ τ →
        ∀ δ : ℝ, IsStrongDivisorPair n α β δ S T → False) := by
    filter_upwards [hev_all, hev_caps,
      eventually_filtered3_band_card_bounds (θ := θ₁) hα (by linarith) (by linarith),
      eventually_filtered3_band_card_bounds (θ := θ₂) hα (by linarith) (by linarith),
      eventually_filtered3_band_card_bounds (θ := θ₃) hα (by linarith) (by linarith),
      eventually_filtered3_band_card_bounds (θ := θ₄) hα hθ₄ (by linarith),
      eventually_chebyshev_image_lower_bound hα, hBrB_ev, hBrM1_ev, hBrM2_ev]
      with n ⟨hn, hlog1, ⟨hd41, hd13, hd32⟩, hhalt_n, hV_n, hPack_n, hs4_n,
        hl1, hl2, hl3, hl4, hl1k, hl2k, hl3k⟩
      ⟨hcap_du_raw, hcap4_raw, hcap_ker_raw⟩
      hf1 hf2 hf3 hf4 hIm_ev hB_n hM1_n hM2_n S T hrank hfib δ hpair
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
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
    have hL123_le : ((L₁ * L₂ * L₃ : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β) := by
      rw [hLprod, Nat.cast_mul]
      have hm := mul_le_mul hpair.2.2.2.2.2.2.2.2.1 hpair.2.2.2.2.2.2.2.2.2.1
        (Nat.cast_nonneg _) (by positivity)
      rwa [← Real.rpow_add hn_pos, ← two_mul] at hm
    let f : ℕ × ℕ × ℕ → ℤ := fun u ↦ c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ)
    have hcov_i : ∀ i : ℕ, 1 ≤ i → i ≤ n → ∃ u ∈ box3 L₁ L₂ L₃, (i : ℤ) ∣ f u := fun i hi1 hin ↦ by
      obtain ⟨_, ⟨s, hs, t, ht, rfl⟩, hd⟩ := hpair.2.2.2.2.2.2.2.2.2.2.2 i hi1 hin
      obtain ⟨u, hu, heq⟩ := hrepr s hs t ht
      exact ⟨u, hu, by dsimp only [f]; rwa [← heq]⟩
    have hIm_ge := hIm_ev L₁ L₂ L₃ H c a₁ a₂ a₃ hH_exp hB_val hcov_i
    have ha1_exp : (a₁.natAbs : ℝ) ≤ Real.exp ((n : ℝ) ^ α) := (Nat.cast_le.mpr ha₁_H).trans hH_exp
    have ha2_exp : (a₂.natAbs : ℝ) ≤ Real.exp ((n : ℝ) ^ α) := (Nat.cast_le.mpr ha₂_H).trans hH_exp
    have ha3_exp : (a₃.natAbs : ℝ) ≤ Real.exp ((n : ℝ) ^ α) := (Nat.cast_le.mpr ha₃_H).trans hH_exp
    set P₁ := (scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁)).filter
      fun (p : ℕ) ↦ ¬ (p : ℤ) ∣ a₁ ∧ ¬ (p : ℤ) ∣ a₂ ∧ ¬ (p : ℤ) ∣ a₃
    set P₂ := (scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂)).filter
      fun (p : ℕ) ↦ ¬ (p : ℤ) ∣ a₁ ∧ ¬ (p : ℤ) ∣ a₂ ∧ ¬ (p : ℤ) ∣ a₃
    set P₃ := (scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₃)).filter
      fun (p : ℕ) ↦ ¬ (p : ℤ) ∣ a₁ ∧ ¬ (p : ℤ) ∣ a₂ ∧ ¬ (p : ℤ) ∣ a₃
    set P₄ := (scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₄)).filter
      fun (p : ℕ) ↦ ¬ (p : ℤ) ∣ a₁ ∧ ¬ (p : ℤ) ∣ a₂ ∧ ¬ (p : ℤ) ∣ a₃
    obtain ⟨hP₁_ge, hP₁_le⟩ := hf1 a₁ a₂ a₃ (by omega) ha1_exp (by omega) ha2_exp (by omega) ha3_exp
    obtain ⟨hP₂_ge, hP₂_le⟩ := hf2 a₁ a₂ a₃ (by omega) ha1_exp (by omega) ha2_exp (by omega) ha3_exp
    obtain ⟨hP₃_ge, hP₃_le⟩ := hf3 a₁ a₂ a₃ (by omega) ha1_exp (by omega) ha2_exp (by omega) ha3_exp
    obtain ⟨hP₄_ge, hP₄_le⟩ := hf4 a₁ a₂ a₃ (by omega) ha1_exp (by omega) ha2_exp (by omega) ha3_exp
    have hP₁_sub : P₁ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁) := Finset.filter_subset _ _
    have hP₂_sub : P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂) := Finset.filter_subset _ _
    have hP₃_sub : P₃ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₃) := Finset.filter_subset _ _
    have hP₄_sub : P₄ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₄) := Finset.filter_subset _ _
    have hband_disj : ∀ {A B : Finset ℕ} {γa γb : ℝ},
        A ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ γa) →
        B ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ γb) →
        (n : ℝ) ^ γa < (1 / 2 : ℝ) * (n : ℝ) ^ γb → Disjoint A B := by
      intro A B γa γb hA hB hlt
      rw [Finset.disjoint_left]
      intro p hpA hpB
      have h1 := mem_scaledPrimeBand_le (by positivity) (hA hpA)
      have h2 := mem_scaledPrimeBand_gt (hB hpB)
      linarith
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hdisj41 : Disjoint P₄ P₁ := hband_disj hP₄_sub hP₁_sub hd41
    have hdisj13 : Disjoint P₁ P₃ := hband_disj hP₁_sub hP₃_sub hd13
    have hdisj32 : Disjoint P₃ P₂ := hband_disj hP₃_sub hP₂_sub hd32
    have hdisj12 : Disjoint P₁ P₂ := hband_disj hP₁_sub hP₂_sub
      (hd13.trans_le (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le h1n hθ₂.le) (by norm_num)))
    have hdisj42 : Disjoint P₄ P₂ := hband_disj hP₄_sub hP₂_sub
      (hd41.trans_le (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le h1n (by linarith)) (by norm_num)))
    set D₁ := ⌊(3 / θ₁) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊
    set D₂ := ⌊(3 / θ₂) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊
    set D₃ := ⌊(3 / θ₃) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊
    set D₄ := ⌊(3 / θ₄) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊
    set D₁k := ⌊(5 / θ₁) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊
    set D₂k := ⌊(5 / θ₂) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊
    set D₃k := ⌊(5 / θ₃) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊
    have hD_le : ∀ {C_d θ : ℝ}, 0 < C_d → 0 < θ →
        (⌊(C_d / θ) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ : ℝ) ≤ (C_d / θ) * (n : ℝ) ^ α :=
      fun hCd hθ ↦ (Nat.floor_le (by positivity)).trans (div_le_self (by positivity) hlog1)
    have hD₁_le := hD_le (by norm_num : (0 : ℝ) < 3) hθ₁_pos
    have hD₂_le := hD_le (by norm_num : (0 : ℝ) < 3) hθ₂_pos
    have hD₃_le := hD_le (by norm_num : (0 : ℝ) < 3) hθ₃_pos
    have hD₄_le := hD_le (by norm_num : (0 : ℝ) < 3) hθ₄_pos
    have hD₁k_le := hD_le (by norm_num : (0 : ℝ) < 5) hθ₁_pos
    have hD₂k_le := hD_le (by norm_num : (0 : ℝ) < 5) hθ₂_pos
    have hD₃k_le := hD_le (by norm_num : (0 : ℝ) < 5) hθ₃_pos
    have hcap_du : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ 8 * (n : ℝ) ^ (2 : ℕ) * Real.exp ((n : ℝ) ^ α) →
        (P₁.filter fun p ↦ p ∣ m).card ≤ D₁ ∧ (P₂.filter fun p ↦ p ∣ m).card ≤ D₂ ∧
        (P₃.filter fun p ↦ p ∣ m).card ≤ D₃ := fun m hm0 hmle ↦
      ⟨(Finset.card_le_card (Finset.filter_subset_filter _ hP₁_sub)).trans
          (hcap_du_raw m hm0 hmle).1,
       (Finset.card_le_card (Finset.filter_subset_filter _ hP₂_sub)).trans
          (hcap_du_raw m hm0 hmle).2.1,
       (Finset.card_le_card (Finset.filter_subset_filter _ hP₃_sub)).trans
          (hcap_du_raw m hm0 hmle).2.2⟩
    have hcap_ker : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ 16 * (n : ℝ) ^ (3 : ℕ) * Real.exp (2 * (n : ℝ) ^ α) →
        (P₁.filter fun p ↦ p ∣ m).card ≤ D₁k ∧ (P₂.filter fun p ↦ p ∣ m).card ≤ D₂k ∧
        (P₃.filter fun p ↦ p ∣ m).card ≤ D₃k := fun m hm0 hmle ↦
      ⟨(Finset.card_le_card (Finset.filter_subset_filter _ hP₁_sub)).trans
          (hcap_ker_raw m hm0 hmle).1,
       (Finset.card_le_card (Finset.filter_subset_filter _ hP₂_sub)).trans
          (hcap_ker_raw m hm0 hmle).2.1,
       (Finset.card_le_card (Finset.filter_subset_filter _ hP₃_sub)).trans
          (hcap_ker_raw m hm0 hmle).2.2⟩
    have hcap₄_B : ∀ u ∈ box3 L₁ L₂ L₃, (P₄.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card ≤ D₄ := by
      intro u hu
      have hv : 0 < f u ∧ f u ≤ H := hB_val u hu
      have heq : (P₄.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u) = P₄.filter fun p ↦ p ∣ (f u).natAbs := by
        ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
      rw [heq]
      refine (Finset.card_le_card (Finset.filter_subset_filter _ hP₄_sub)).trans
        (hcap4_raw _ (by omega) ?_)
      rw [one_mul]; exact (Nat.cast_le.mpr (by omega : (f u).natAbs ≤ H)).trans hH_exp
    have hquad_B : ∀ u₀ ∈ box3 L₁ L₂ L₃, ∀ u₁ ∈ box3 L₁ L₂ L₃,
        ∀ u₂ ∈ box3 L₁ L₂ L₃, ∀ u₃ ∈ box3 L₁ L₂ L₃, det3 u₀ u₁ u₂ u₃ ≠ 0 →
        (P₄.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u₀ ∧ (p : ℤ) ∣ f u₁ ∧
          (p : ℤ) ∣ f u₂ ∧ (p : ℤ) ∣ f u₃).card ≤ s₄ := fun u₀ h0 u₁ h1 u₂ h2 u₃ h3 hdet ↦
      noncoplanar_det3_divisors_le
        (fun p hp ↦ mem_scaledPrimeBand_prime (hP₄_sub hp))
        (fun p hp ↦ (Finset.mem_filter.mp hp).2.1)
        (fun m hm0 hmle ↦ (Finset.card_le_card (Finset.filter_subset_filter _ hP₄_sub)).trans
          (hs4_n m hm0 ((Nat.cast_le.mpr hmle).trans (by
            rw [Nat.cast_mul, Nat.cast_ofNat]
            exact mul_le_mul_of_nonneg_left hL123_le (by norm_num)))))
        h0 h1 h2 h3 hdet
    have hcov₀ : ∀ q ∈ (P₁ ×ˢ (P₂ ×ˢ P₃)) ×ˢ P₄,
        ∃ u ∈ box3 L₁ L₂ L₃, (q.1.1 : ℤ) ∣ f u ∧ (q.1.2.1 : ℤ) ∣ f u ∧
          (q.1.2.2 : ℤ) ∣ f u ∧ (q.2 : ℤ) ∣ f u := by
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
            show θ₁ + θ₂ + θ₃ + θ₄ = 1 by exact hsum, Real.rpow_one]
        exact_mod_cast hle_r
      obtain ⟨u, hu, hd⟩ := hcov_i (q.1.1 * q.1.2.1 * q.1.2.2 * q.2)
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hpr1.pos hpr2.pos) hpr3.pos) hpr4.pos) hprod_le
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at hd
      exact ⟨u, hu,
        dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) hd,
        dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) hd,
        dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hd,
        dvd_trans (dvd_mul_left _ _) hd⟩
    have hhalt_3d : (((box3 L₁ L₂ L₃).card * D₄ : ℕ) : ℝ) * ((n : ℝ) ^ (-η₀)) ^ T_max₄ < 1 := by
      have hBcard : (box3 L₁ L₂ L₃).card = L₁ * L₂ * L₃ := by
        simp only [box3, Finset.card_product, Finset.card_range]; ring
      rw [hBcard, Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul hL123_le hD₄_le (Nat.cast_nonneg _) (by positivity)) (by positivity)).trans_lt
        hhalt_n
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hP₁_pos : 0 < P₁.card := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hP₁_ge)
    have hP₂_pos : 0 < P₂.card := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hP₂_ge)
    have hP₃_pos : 0 < P₃.card := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hP₃_ge)
    have hP₄_pos : 0 < P₄.card := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hP₄_ge)
    rcases potential_drop_iteration_3d (by positivity : 0 < (n : ℝ) ^ (-η₀)) hT4_ge1
        hP₁_pos hP₂_pos hP₃_pos hP₄_pos hcap₄_B hquad_B hcov₀ hhalt_3d with
      ⟨p₄, hp₄, nv, dv, T₄, hprim, hT4_sub, hT4_cov, hT4_lb⟩ |
      ⟨U', G', T', Δ, hU_sub, _, hT_sub, _, hdeg, hwit, hΔ_pow, hT'_lb⟩
    · have hcap2H : ∀ m : ℕ, 0 < m → m ≤ 2 * H →
          (P₁.filter fun p ↦ p ∣ m).card ≤ D₁ ∧ (P₂.filter fun p ↦ p ∣ m).card ≤ D₂ ∧
          (P₃.filter fun p ↦ p ∣ m).card ≤ D₃ := fun m hm0 hm2 ↦ by
        refine hcap_du m hm0 ?_
        have h1 : (m : ℝ) ≤ 2 * (H : ℝ) := by exact_mod_cast hm2
        have h2 : (2 : ℝ) ≤ 8 * (n : ℝ) ^ (2 : ℕ) := by
          have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) :=
            one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n))
          linarith
        exact h1.trans (mul_le_mul h2 hH_exp (Nat.cast_nonneg _) (by positivity))
      exact hB_n L₁ L₂ L₃ H D₁ D₂ D₃ D₄ c a₁ a₂ a₃ P₁ P₂ P₃ P₄ p₄ nv dv T₄
        hL₁ hL₂ hL₃ hL₁_le hL₂_le hL₃_le hL123_le hIm_ge
        hP₁_sub hP₂_sub hP₃_sub hP₄_sub hdisj12 hp₄
        (Finset.disjoint_left.mp hdisj41 hp₄) (Finset.disjoint_left.mp hdisj42 hp₄)
        (fun p hp ↦ (Finset.mem_filter.mp hp).2.1) (fun p hp ↦ (Finset.mem_filter.mp hp).2.1)
        (fun p hp ↦ (Finset.mem_filter.mp hp).2.1) (fun p hp ↦ (Finset.mem_filter.mp hp).2.1)
        hP₁_ge hP₁_le hP₂_ge hP₂_le hP₃_ge hP₃_le hB_val
        (fun m hm0 hm2 ↦ (hcap2H m hm0 hm2).1)
        (fun m hm0 hm2 ↦ (hcap2H m hm0 hm2).2.1)
        (fun m hm0 hm2 ↦ (hcap2H m hm0 hm2).2.2)
        hD₁_le hD₂_le hD₃_le hl1 hl2 hl3 hl4 hprim hT4_sub hT4_cov hT4_lb
    · exact rank3_fourBand_branch_A_contradiction hθ₄_pos hηV hClog hsum hn hL₁ hL₂ hL₃
        ha₁_pos ha₁_H ha₂_neg ha₂_H ha₃_ne ha₃_H hH_exp hL₁_le hL₂_le hL₃_le hL123_le hIm_ge
        hP₁_sub hP₂_sub hP₃_sub hdisj12 hdisj13 hdisj32.symm
        (fun p hp ↦ (Finset.mem_filter.mp hp).2.1)
        (fun p hp ↦ (Finset.mem_filter.mp hp).2.1) (fun p hp ↦ (Finset.mem_filter.mp hp).2.2.1)
        (fun p hp ↦ (Finset.mem_filter.mp hp).2.1)
        hP₁_ge hP₁_le hP₂_ge hP₂_le hP₃_ge hP₃_le hP₄_ge hP₄_le hB_val
        hcap_du hcap_ker hD₁_le hD₂_le hD₃_le hD₁k_le hD₂k_le hD₃k_le
        hl1 hl2 hl3 hl1k hl2k hl3k hl4
        hU_sub hT_sub hdeg hwit hΔ_pow hT'_lb hV_n hPack_n hM1_n hM2_n
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev_final
  obtain ⟨n, hnN, S, T, hrank, hfib, hpair⟩ := hconj N
  exact hN n hnN S T hrank hfib _ hpair

/-! ### 4. Flagship Master 4-Band Theorem, General Parametric Refutation, and Corollaries -/

/-- **Flagship Master 4-Band Nested Rank-3 Super-Chebyshev Refutation:**
For any parameters `(α, β, τ, t, k)` satisfying the 18 linear band-balance inequalities below,
there is no asymptotic family of thin-box rank-3 strong divisor pairs `(S, T)` with
`S.dim + T.dim ≤ 3` and `gapRank2FiberCount S T ≤ n ^ τ`. -/
theorem rank3_fourBand_superChebyshev_master
    (α β τ t : ℝ) (k : ℕ)
    (hα : 0 < α) (hτ : 0 ≤ τ) (hβ : 0 < β) (hk : 2 ≤ k)
    (ht_lo : α ≤ t) (ht_hi : 3 * t + α < 1) (h2t3a : 2 * t + 3 * α < 1)
    (hβ_th2 : β < 1 - 2 * t - α) (hτ_half : τ < α / 2)
    (hB1 : β + τ + 4 * α < 1)
    (hQ2 : β + τ + 2 * t + (3 / 4) * α < 1)
    (hLine1 : β + τ + t + 3 * α < 1)
    (hPack : 2 * β < 1 - (5 / 6) * t)
    (hB4_pack : 2 * β < 1 - (2 / 3) * t - (1 / 4) * α)
    (hGmax : 2 * β + τ + (3 / 4) * α < 1 + t)
    (hDu1 : 2 * β + τ - α / 2 < (k : ℝ) * t)
    (hDu2 : ((k - 2 : ℕ) : ℝ) * (2 * β + τ - α / 2) + 2 * α < (k : ℝ) * (1 - 2 * t - α))
    (hKer1 : 4 * β - 1 + α / 2 < (k : ℝ) * t)
    (hKer2 : ((k - 2 : ℕ) : ℝ) * (4 * β - 1 + α / 2) + 2 * α < (k : ℝ) * (1 - 2 * t - α))
    (hM1_1 : 2 * β + τ - α - (2 / 3) * t < 1 - t - α)
    (hM1_k : 2 * β + τ - α - (2 / 3) * t < (k : ℝ) * t)
    (hM1_2 : ((k - 1 : ℕ) : ℝ) * (2 * β + τ - α - (2 / 3) * t) + α < (k : ℝ) * (1 - 2 * t - α)) :
    ¬ ThinBoxRank3StrongDivisorConjecture τ α β := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  obtain ⟨M_gap, hM_pos, hM1, hM2, hM3, hM4, hM5, hM6, hM7, hM8, hM9, hM10, hM11, hM12⟩ :
      ∃ M_gap : ℝ, 0 < M_gap ∧
        M_gap ≤ 1 - 3 * t - α ∧
        M_gap ≤ 1 - 2 * t - 3 * α ∧
        M_gap ≤ 1 - 2 * t - α - β ∧
        M_gap ≤ 1 - β - τ - 4 * α ∧
        M_gap ≤ 1 - β - τ - 2 * t - (3 / 4) * α ∧
        M_gap ≤ 1 - β - τ - t - 3 * α ∧
        M_gap ≤ 1 - (5 / 6) * t - 2 * β ∧
        M_gap ≤ 1 - (2 / 3) * t - (1 / 4) * α - 2 * β ∧
        M_gap ≤ 1 - t - (2 * β + τ - (2 / 3) * t) ∧
        M_gap ≤ (k : ℝ) * (1 - 2 * t - α) -
          (((k - 2 : ℕ) : ℝ) * (2 * β + τ - α / 2) + 2 * α) ∧
        M_gap ≤ (k : ℝ) * (1 - 2 * t - α) -
          (((k - 2 : ℕ) : ℝ) * (4 * β - 1 + α / 2) + 2 * α) ∧
        M_gap ≤ (k : ℝ) * (1 - 2 * t - α) -
          (((k - 1 : ℕ) : ℝ) * (2 * β + τ - α - (2 / 3) * t) + α) := by
    refine ⟨min (min (min (min (1 - 3 * t - α) (1 - 2 * t - 3 * α))
          (min (1 - 2 * t - α - β) (1 - β - τ - 4 * α)))
        (min (min (1 - β - τ - 2 * t - (3 / 4) * α) (1 - β - τ - t - 3 * α))
          (min (1 - (5 / 6) * t - 2 * β) (1 - (2 / 3) * t - (1 / 4) * α - 2 * β))))
      (min (min (1 - t - (2 * β + τ - (2 / 3) * t))
          ((k : ℝ) * (1 - 2 * t - α) - (((k - 2 : ℕ) : ℝ) * (2 * β + τ - α / 2) + 2 * α)))
        (min ((k : ℝ) * (1 - 2 * t - α) - (((k - 2 : ℕ) : ℝ) * (4 * β - 1 + α / 2) + 2 * α))
          ((k : ℝ) * (1 - 2 * t - α) -
            (((k - 1 : ℕ) : ℝ) * (2 * β + τ - α - (2 / 3) * t) + α)))), ?_,
      le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _)
        (min_le_left _ _))),
      le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _)
        (min_le_right _ _))),
      le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _)
        (min_le_left _ _))),
      le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _)
        (min_le_right _ _))),
      le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_left _ _)
        (min_le_left _ _))),
      le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_left _ _)
        (min_le_right _ _))),
      le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (min_le_left _ _))),
      le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (min_le_right _ _))),
      le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)),
      le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)),
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)),
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))⟩
    simp only [lt_min_iff]
    exact ⟨⟨⟨⟨by linarith only [ht_hi], by linarith only [h2t3a]⟩,
      ⟨by linarith only [hβ_th2], by linarith only [hB1]⟩⟩,
      ⟨⟨by linarith only [hQ2], by linarith only [hLine1]⟩,
      ⟨by linarith only [hPack], by linarith only [hB4_pack]⟩⟩⟩,
      ⟨⟨by linarith only [hM1_1], by linarith only [hDu2]⟩,
      ⟨by linarith only [hKer2], by linarith only [hM1_2]⟩⟩⟩
  obtain ⟨ε, hε_pos, hε_k⟩ : ∃ ε : ℝ, 0 < ε ∧ 6 * (k : ℝ) * ε < M_gap := by
    refine ⟨M_gap / (7 * (k : ℝ)), by positivity, ?_⟩
    rw [show 6 * (k : ℝ) * (M_gap / (7 * (k : ℝ))) = (6 / 7) * M_gap by
      field_simp [hk_pos.ne']]
    linarith only [hM_pos]
  have hε9 : 9 * ε < M_gap := by
    have : 9 * ε ≤ 6 * (k : ℝ) * ε := by
      have hm := mul_le_mul_of_nonneg_right hk_ge2 hε_pos.le
      linarith only [hm, hε_pos]
    exact this.trans_lt hε_k
  set η_V := ε / 10
  set θ₄ := α + ε
  set θ₁ := t + 2 * ε
  set θ₃ := t + 3 * ε
  set θ₂ := 1 - 2 * t - α - 6 * ε
  have hkm2_nn : (0 : ℝ) ≤ ((k - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hkm1_nn : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hkε_pos : 0 < (k : ℝ) * ε := mul_pos hk_pos hε_pos
  have hkm2_ε : 0 ≤ ((k - 2 : ℕ) : ℝ) * ε := mul_nonneg hkm2_nn hε_pos.le
  have hkm2_τ : 0 ≤ ((k - 2 : ℕ) : ℝ) * τ := mul_nonneg hkm2_nn hτ
  have hkm1_ε : 0 ≤ ((k - 1 : ℕ) : ℝ) * ε := mul_nonneg hkm1_nn hε_pos.le
  have hk_th2 : (k : ℝ) * θ₂ = (k : ℝ) * (1 - 2 * t - α) - 6 * ((k : ℝ) * ε) := by
    dsimp only [θ₂]; ring
  have hk_th1 : (k : ℝ) * θ₁ = (k : ℝ) * t + 2 * ((k : ℝ) * ε) := by
    dsimp only [θ₁]; ring
  exact rank3_fourBand_superChebyshev_bands (θ₁ := θ₁) (θ₂ := θ₂) (θ₃ := θ₃) (θ₄ := θ₄)
    (η_V := η_V) (k := k) hk hα hτ hβ (by dsimp only [η_V]; linarith only [hε_pos])
    (by dsimp only [θ₄]; linarith only [hε_pos])
    (by dsimp only [θ₄, θ₁]; linarith only [ht_lo, hε_pos])
    (by dsimp only [θ₁, θ₃]; linarith only [hε_pos])
    (by dsimp only [θ₃, θ₂]; linarith only [hM1, hε9, hε_pos])
    (by dsimp only [θ₁, θ₂, θ₃, θ₄]; ring)
    (by dsimp only [η_V, θ₄]; linarith only [hα, hε_pos])
    (by dsimp only [θ₄, η_V]; linarith only [hM7, hε9, ht_lo, hα, hε_pos])
    (by dsimp only [θ₁, θ₂, θ₃]; linarith only [hM4, hε9, hε_pos])
    (by dsimp only [θ₁, θ₂]; linarith only [hM6, hε9, hτ, hε_pos])
    (by dsimp only [θ₁, θ₂]; linarith only [hM3, hε9, ht_lo, hα, hε_pos])
    (by dsimp only [θ₁, θ₂, θ₃]; linarith only [hM3, hε9, ht_lo, hα, hε_pos])
    (by dsimp only [θ₃]; linarith only [hM7, hε9, ht_lo, hα, hε_pos])
    (by dsimp only [θ₁, θ₃]; linarith only [hM7, hε9, hε_pos])
    (by dsimp only [θ₁, θ₂, θ₃]; linarith only [hM7, hM2, hε9, ht_lo, hα, hε_pos])
    (by dsimp only [θ₄, η_V]; linarith only [hPack, ht_lo, hα, hε_pos])
    (by dsimp only [θ₄, η_V, θ₂]; linarith only [hM5, hε9, hτ, hε_pos])
    (by dsimp only [θ₄, η_V, θ₁]; linarith only [ht_lo, hτ_half, hα, hε_pos])
    (by dsimp only [θ₄, η_V, θ₃]; linarith only [ht_lo, hτ_half, hα, hε_pos])
    (by rw [hk_th1]; dsimp only [θ₄, η_V]; linarith only [hDu1, hτ, hkε_pos, hε_pos])
    (by
      rw [hk_th2]; dsimp only [θ₄, η_V]
      have hid : ((k - 2 : ℕ) : ℝ) * (2 * β - (α + ε) / 2 + 2 * (ε / 10)) =
          ((k - 2 : ℕ) : ℝ) * (2 * β + τ - α / 2) - ((k - 2 : ℕ) : ℝ) * τ -
          (3 / 10) * (((k - 2 : ℕ) : ℝ) * ε) := by ring
      linarith only [hid, hM10, hε_k, hkm2_τ, hkm2_ε])
    (by dsimp only [θ₁, θ₂, θ₄, η_V]; linarith only [hM6, hε9, hα, hε_pos])
    (by dsimp only [θ₁, θ₂, θ₄, η_V]; linarith only [hM6, hε9, hτ, hα, hε_pos])
    (by dsimp only [θ₂, θ₄, η_V]; linarith only [hM2, hε9, hτ_half, hα, hε_pos])
    (by dsimp only [θ₁, θ₄, η_V]; linarith only [ht_lo, hτ_half, hα, hε_pos])
    (by dsimp only [θ₁, θ₂, θ₄, η_V]; linarith only [hM5, hε9, ht_lo, hα, hε_pos])
    (by dsimp only [θ₄, θ₃, η_V]; linarith only [hM8, hε9, hε_pos])
    (by dsimp only [θ₁, θ₂, θ₃, θ₄, η_V]; linarith only [hM5, hε9, ht_lo, hα, hε_pos])
    (by dsimp only [θ₁, θ₂, θ₃, θ₄, η_V]; linarith only [hM9, hε9, hε_pos])
    (by
      rw [hk_th2]; dsimp only [θ₃, θ₄, η_V]
      have hid : ((k - 1 : ℕ) : ℝ) * (2 * β + τ - (α + ε) - 2 * (t + 3 * ε) / 3 + 4 * (ε / 10)) =
          ((k - 1 : ℕ) : ℝ) * (2 * β + τ - α - (2 / 3) * t) -
          (13 / 5) * (((k - 1 : ℕ) : ℝ) * ε) := by ring
      linarith only [hid, hM12, hε_k, hkm1_ε])
    (by rw [hk_th1]; dsimp only [θ₃, θ₄, η_V]; linarith only [hM1_k, hkε_pos, hε_pos])
    (by dsimp only [θ₄]; linarith only [hM2, hε9, ht_lo, hε_pos])
    (by dsimp only [θ₄, η_V, θ₂]; linarith only [hM5, hε9, hε_pos])
    (by dsimp only [θ₁, θ₄, η_V]; linarith only [hGmax, hε_pos])
    (by rw [hk_th1]; dsimp only [θ₄, η_V]; linarith only [hDu1, hkε_pos, hε_pos])
    (by
      rw [hk_th2]; dsimp only [θ₄, η_V]
      have hid : ((k - 2 : ℕ) : ℝ) * (2 * β + τ - (α + ε) / 2 + 3 * (ε / 10)) =
          ((k - 2 : ℕ) : ℝ) * (2 * β + τ - α / 2) - (1 / 5) * (((k - 2 : ℕ) : ℝ) * ε) := by ring
      linarith only [hid, hM10, hε_k, hkm2_ε])
    (by rw [hk_th1]; dsimp only [θ₄, η_V]; linarith only [hKer1, hkε_pos, hε_pos])
    (by
      rw [hk_th2]; dsimp only [θ₄, η_V]
      have hid : ((k - 2 : ℕ) : ℝ) * (4 * β - 1 + α - (α + ε) / 2 + 3 * (ε / 10)) =
          ((k - 2 : ℕ) : ℝ) * (4 * β - 1 + α / 2) - (1 / 5) * (((k - 2 : ℕ) : ℝ) * ε) := by ring
      linarith only [hid, hM11, hε_k, hkm2_ε])

/-- **Flagship General Parametric 4-Band Nested Rank-3 Super-Chebyshev Refutation:**
For EVERY `0 < α < 1 / 15`, EVERY `0 ≤ τ < α / 2 - (5 / 2) * α ^ 2`, and EVERY `β` satisfying
`2 * β < 1 - (97 / 100) * α` and `2 * β + τ < 1 - α / 2 - (5 / 2) * α ^ 2`, there is NO
asymptotic family of thin-box rank-3 strong divisor pairs `(S, T)` with `S.dim + T.dim ≤ 3` and
`gapRank2FiberCount S T ≤ n ^ τ`.

In particular, for every `α / 3 < τ < α / 2 - (5 / 2) * α ^ 2`, this unconditionally refutes
thin-box rank-3 Umans-Wang STRICTLY past BOTH Chebyshev (`2 * β > 1 - α`) AND Track 2's
`τ = α / 3` ceiling! -/
theorem rank3_fourBand_superChebyshev_refutation
    (α β τ : ℝ) (hα₀ : 0 < α) (hα : α < 1 / 15)
    (hτ₀ : 0 ≤ τ) (hτ : τ < α / 2 - (5 / 2) * α ^ 2)
    (hβ₁ : 2 * β < 1 - (97 / 100) * α)
    (hβ₂ : 2 * β + τ < 1 - α / 2 - (5 / 2) * α ^ 2) :
    ¬ ThinBoxRank3StrongDivisorConjecture τ α β := by
  intro hconj0
  set β' := max β ((1 - α) / 2)
  have hconj : ThinBoxRank3StrongDivisorConjecture τ α β' :=
    thinBoxRank3StrongDivisorConjecture_mono_beta (le_max_left β _) hconj0
  have h2β'_lo : 1 - α ≤ 2 * β' := by
    have : (1 - α) / 2 ≤ β' := le_max_right _ _
    linarith
  have h2β'_hi : 2 * β' < 1 - (97 / 100) * α := by
    dsimp only [β']; simp only [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), max_lt_iff]
    exact ⟨hβ₁, by linarith⟩
  have h2β'τ : 2 * β' + τ < 1 - α / 2 - (5 / 2) * α ^ 2 := by
    dsimp only [β']
    rcases max_cases β ((1 - α) / 2) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  have hτ_half : τ < α / 2 := by nlinarith
  have h2β'τ_lin : 2 * β' + τ < 1 - α / 2 := by nlinarith
  have hβ'_pos : 0 < β' := by linarith
  set X_eff := max (2 * β' + τ - α / 2) (4 * β' - 1 + α / 2)
  have hX_lo : 1 - (3 / 2) * α ≤ X_eff :=
    le_trans (by linarith) (le_max_left _ _)
  have hX_hi : X_eff < 1 - α - (5 / 2) * α ^ 2 := by
    dsimp only [X_eff]; simp only [max_lt_iff]
    refine ⟨by linarith, ?_⟩
    have hq : (5 / 2) * α ^ 2 < (44 / 100) * α := by nlinarith
    linarith
  set k : ℕ := ⌊X_eff / α⌋₊
  have hk_ge13 : 13 ≤ k := by
    refine Nat.le_floor ?_
    rw [Nat.cast_ofNat, le_div_iff₀ hα₀]
    linarith
  have hk_ge2 : 2 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_real13 : (13 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge13
  have hk_mul_le : (k : ℝ) * α ≤ X_eff := by
    have h := Nat.floor_le (show 0 ≤ X_eff / α by
      have : 0 < X_eff := by linarith
      positivity)
    exact (le_div_iff₀ hα₀).mp h
  have hk_lt_succ : X_eff < ((k : ℝ) + 1) * α := by
    have h := Nat.lt_floor_add_one (X_eff / α)
    exact (div_lt_iff₀ hα₀).mp h
  have hk_lower : 1 - (5 / 2) * α < (k : ℝ) * α := by linarith
  have h2a_div_k : 2 * α / (k : ℝ) < (5 / 2) * α ^ 2 := by
    rw [div_lt_iff₀ hk_pos]
    have h1 : (5 / 2) * α * ((k : ℝ) * α) > (5 / 2) * α * (1 - (5 / 2) * α) :=
      mul_lt_mul_of_pos_left hk_lower (by positivity)
    have h2 : (5 / 2) * α * (1 - (5 / 2) * α) > 2 * α := by nlinarith
    nlinarith
  set gap := 1 - α - X_eff - 2 * α / (k : ℝ)
  have hgap_pos : 0 < gap := by dsimp only [gap]; linarith
  set δ_t := min (gap / 4) (α / 1000)
  have hδt_pos : 0 < δ_t := by positivity
  have hδt1 : δ_t ≤ gap / 4 := min_le_left _ _
  have hδt2 : δ_t ≤ α / 1000 := min_le_right _ _
  set t := X_eff / (k : ℝ) + δ_t
  have ht_lo : α ≤ t := by
    have : α ≤ X_eff / (k : ℝ) := (le_div_iff₀ hk_pos).mpr (by linarith)
    linarith
  have ht_hi_a : t < (14013 / 13000) * α := by
    have h1 : X_eff / (k : ℝ) < (14 / 13) * α := by
      rw [div_lt_iff₀ hk_pos]
      have : ((k : ℝ) + 1) * α ≤ (14 / 13) * α * (k : ℝ) := by nlinarith
      exact hk_lt_succ.trans_le this
    dsimp only [t]; linarith
  have hkt_eq : (k : ℝ) * t = X_eff + (k : ℝ) * δ_t := by
    dsimp only [t]; field_simp [hk_pos.ne']
  have hkm2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
    have : ((k - 2 : ℕ) : ℝ) + 2 = (k : ℝ) := by exact_mod_cast (by omega : k - 2 + 2 = k)
    linarith
  have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    have : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (by omega : k - 1 + 1 = k)
    linarith
  have hXeff_bound : ((k - 2 : ℕ) : ℝ) * X_eff + 2 * α < (k : ℝ) * (1 - 2 * t - α) := by
    have hdiff : (k : ℝ) * (1 - 2 * t - α) - (((k - 2 : ℕ) : ℝ) * X_eff + 2 * α) =
        (k : ℝ) * (gap - 2 * δ_t) := by
      rw [hkm2]
      have hkt2 : 2 * ((k : ℝ) * t) = 2 * X_eff + 2 * (k : ℝ) * δ_t := by linarith
      have hk_gap : (k : ℝ) * gap = (k : ℝ) * (1 - α - X_eff) - 2 * α := by
        dsimp only [gap]; field_simp [hk_pos.ne']
      linarith
    have hpos : 0 < (k : ℝ) * (gap - 2 * δ_t) := mul_pos hk_pos (by linarith)
    linarith
  have hDu_le_X : 2 * β' + τ - α / 2 ≤ X_eff := le_max_left _ _
  have hKer_le_X : 4 * β' - 1 + α / 2 ≤ X_eff := le_max_right _ _
  have hkm2_nn : (0 : ℝ) ≤ ((k - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hX_lt_kt : X_eff < (k : ℝ) * t := by linarith [mul_pos hk_pos hδt_pos]
  refine rank3_fourBand_superChebyshev_master α β' τ t k hα₀ hτ₀ hβ'_pos hk_ge2 ht_lo
    (by linarith) (by linarith) (by linarith) hτ_half
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
    (lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left hDu_le_X hkm2_nn) le_rfl) hXeff_bound)
    (by linarith)
    (lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left hKer_le_X hkm2_nn) le_rfl) hXeff_bound)
    (by linarith) (by linarith) ?_ hconj
  -- Close hM1_2 using X_M1 ≤ X_eff - (7/6)*α and k*α > 1 - (5/2)*α.
  have hXM1_le : 2 * β' + τ - α - (2 / 3) * t ≤ X_eff - (7 / 6) * α := by linarith
  have hstep : ((k - 1 : ℕ) : ℝ) * (2 * β' + τ - α - (2 / 3) * t) + α ≤
      ((k - 2 : ℕ) : ℝ) * X_eff + 2 * α := by
    have h1 : ((k - 1 : ℕ) : ℝ) * (2 * β' + τ - α - (2 / 3) * t) ≤
        ((k - 1 : ℕ) : ℝ) * (X_eff - (7 / 6) * α) :=
      mul_le_mul_of_nonneg_left hXM1_le (Nat.cast_nonneg _)
    have h2 : X_eff ≤ ((k - 1 : ℕ) : ℝ) * ((7 / 6) * α) + α := by
      rw [hkm1]
      have hX1 : X_eff < 1 - α := by linarith [sq_nonneg α]
      have heq : ((k : ℝ) - 1) * ((7 / 6) * α) = (7 / 6) * ((k : ℝ) * α) - (7 / 6) * α := by ring
      linarith
    rw [hkm1] at h1 ⊢; rw [hkm2]
    have hexp1 : ((k : ℝ) - 1) * (X_eff - (7 / 6) * α) =
        ((k : ℝ) - 2) * X_eff + X_eff - ((k : ℝ) - 1) * ((7 / 6) * α) := by ring
    linarith
  exact hstep.trans_lt hXeff_bound

/-- **Explicit Ceiling-Breaking Super-Chebyshev Corollary:**
For EVERY `0 < α < 1 / 15` and EVERY `τ` strictly above Track 2's `α / 3` ceiling with
`α / 3 < τ < α / 2 - (5 / 2) * α ^ 2`, there exists an explicit super-Chebyshev exponent `β`
with `1 - α < 2 * β` refuting `ThinBoxRank3StrongDivisorConjecture τ α β`. -/
theorem rank3_fourBand_breaks_track2_ceiling
    (α τ : ℝ) (hα₀ : 0 < α) (hα : α < 1 / 15)
    (_hτ_gt : α / 3 < τ) (hτ_lt : τ < α / 2 - (5 / 2) * α ^ 2) :
    ∃ β : ℝ, 1 - α < 2 * β ∧ ¬ ThinBoxRank3StrongDivisorConjecture τ α β := by
  set δ := min ((α / 2 - (5 / 2) * α ^ 2 - τ) / 2) ((3 / 200) * α)
  have hδ_pos : 0 < δ := by
    have : 0 < α / 2 - (5 / 2) * α ^ 2 - τ := by linarith
    positivity
  have hδ1 : δ ≤ (α / 2 - (5 / 2) * α ^ 2 - τ) / 2 := min_le_left _ _
  have hδ2 : δ ≤ (3 / 200) * α := min_le_right _ _
  refine ⟨(1 - α + δ) / 2, by linarith, ?_⟩
  exact rank3_fourBand_superChebyshev_refutation α ((1 - α + δ) / 2) τ hα₀ hα
    (by linarith) hτ_lt (by linarith) (by linarith)

/-! ### 5. Crisp Concrete Super-Chebyshev Corollaries Breaking `τ = α / 3` -/

/-- Concrete super-Chebyshev refutation at `α = 1 / 100`, `τ = 9 / 2000 = 0.45 * α > α / 3`,
`2 * β = 1 - 1 / 100 + 33 / 125000 > 1 - α`. -/
theorem rank3_fourBand_concrete_one_hundredth :
    ¬ ThinBoxRank3StrongDivisorConjecture (9 / 2000) (1 / 100) (123783 / 250000) :=
  rank3_fourBand_superChebyshev_master (1 / 100) (123783 / 250000) (9 / 2000)
    (330241 / 33000000) 99
    (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Concrete super-Chebyshev refutation at `α = 1 / 50`, `τ = 1 / 125 = 0.40 * α > α / 3`,
`2 * β = 1 - 1 / 50 + 517 / 500000 > 1 - α`. -/
theorem rank3_fourBand_concrete_one_fiftieth :
    ¬ ThinBoxRank3StrongDivisorConjecture (1 / 125) (1 / 50) (490517 / 1000000) :=
  rank3_fourBand_superChebyshev_master (1 / 50) (490517 / 1000000) (1 / 125)
    (1962701 / 98000000) 49
    (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Concrete super-Chebyshev refutation at `α = 1 / 25`, `τ = 3 / 200 = 0.375 * α > α / 3`,
`2 * β = 1 - 1 / 25 + 1227 / 1000000 > 1 - α`. -/
theorem rank3_fourBand_concrete_one_twentyfifth :
    ¬ ThinBoxRank3StrongDivisorConjecture (3 / 200) (1 / 25) (961227 / 2000000) :=
  rank3_fourBand_superChebyshev_master (1 / 25) (961227 / 2000000) (3 / 200)
    (640501 / 16000000) 24
    (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Concrete super-Chebyshev refutation at `α = 1 / 20`, `τ = 3 / 160 = 0.375 * α > α / 3`,
`2 * β = 1 - 1 / 20 + 33 / 100000 > 1 - α`. -/
theorem rank3_fourBand_concrete_one_twentieth :
    ¬ ThinBoxRank3StrongDivisorConjecture (3 / 160) (1 / 20) (95033 / 200000) :=
  rank3_fourBand_superChebyshev_master (1 / 20) (95033 / 200000) (3 / 160)
    (11877 / 237500) 19
    (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end Papers.rank2_umans_wang_refutation

end
