module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.rank2_umans_wang_refutation.SupercriticalNonHeavyRefutation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.rank2_umans_wang_refutation.CriticalAdditiveEnergyBSG
import Papers.rank2_umans_wang_refutation.CriticalLatticeSuccessiveMinima
import Papers.rank2_umans_wang_refutation.QuasiPolyGAPExtraction

/-!
# Unconditional Refutation of Non-Heavy Rank-2 Strong Divisor Pairs at `(1 / 3, 1 / 3)`

This module combines the three components of the critical-point heavy-line rigidity theorem
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and
zero megatheorems:

1. `Papers.rank2_umans_wang_refutation.heavy_points_incidence_energy_lower_bound` and
   `Papers.rank2_umans_wang_refutation.exists_small_doubling_heavy_subset`
   (`CriticalAdditiveEnergyBSG`): heavy-point additive energy lower bound and Schoen BSG
   extraction yielding a polylogarithmic-doubling subset `U' ⊆ U_Z`.
2. `Papers.rank2_umans_wang_refutation.exists_kProper_centeredProgression_covering_torsionFree`
   (`QuasiPolyGAPExtraction`): quasi-polynomial `2`-proper centered GAP covering of a dense
   subset `U₁ ⊆ U'` with dimension `O((log log n)^4)` and translate count
   `exp(O((log log n)^8))`.
3. `Papers.rank2_umans_wang_refutation.noncollinear_gap_primes_upper_bound`
   (`CriticalLatticeSuccessiveMinima`) and
   `Papers.rank2_umans_wang_refutation.card_primes_with_collinear_subset_le_szemerediTrotter`
   (`CriticalAdditiveEnergyBSG`): collinear-slice pruning and the successive-minima two-branch
   dichotomy giving `|P_nc_star| ≤ n ^ (11 / 24 + o(1))` against `|P_nc_star| ≥ n ^ (1 / 2 - o(1))`.

## Main theorem

* `Papers.rank2_umans_wang_refutation.not_nonHeavy_rank2_one_third_one_third`: for every `η > 0`,
  `¬ NonHeavyRank2StrongDivisorConjecture η (1 / 3) (1 / 3)`.
-/

public section

namespace Papers.rank2_umans_wang_refutation

open PaperLib.Nat
open scoped BigOperators Pointwise Combinatorics.Additive

/-! ### 1. Asymptotic Dominance Helpers -/

private theorem eventually_log_pow_lt_const_mul_rpow_real {k : ℕ} {γ c : ℝ}
    (hc : 0 < c) (hγ : 0 < γ) :
    ∀ᶠ x : ℝ in Filter.atTop, (Real.log x) ^ k < c * x ^ γ := by
  by_cases hk : k = 0
  · subst hk
    filter_upwards [(tendsto_rpow_atTop hγ).eventually_gt_atTop (1 / c)] with x hx
    rw [pow_zero]
    have hmul := mul_lt_mul_of_pos_left hx hc
    rwa [mul_div_cancel₀ _ hc.ne'] at hmul
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hr_pos : 0 < γ / (2 * (k : ℝ)) := by positivity
    have hlog := (isLittleO_log_rpow_atTop hr_pos).bound zero_lt_one
    have hpow := (tendsto_rpow_atTop (by linarith : 0 < γ / 2)).eventually_gt_atTop (1 / c)
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ), hlog, hpow] with x hx hln hlt
    have hx_pos : (0 : ℝ) < x := by linarith
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    rw [one_mul, Real.norm_of_nonneg hlog_nn,
      Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)] at hln
    have hpowk : (Real.log x) ^ k ≤ x ^ (γ / 2) := by
      calc (Real.log x) ^ k
          ≤ (x ^ (γ / (2 * (k : ℝ)))) ^ k := pow_le_pow_left₀ hlog_nn hln k
        _ = x ^ (γ / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
            congr 1; field_simp
    have hstep : x ^ (γ / 2) < c * x ^ γ := by
      have h1 : 1 < c * x ^ (γ / 2) := by
        have := mul_lt_mul_of_pos_left hlt hc
        rwa [mul_div_cancel₀ _ hc.ne'] at this
      have h2 := mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hx_pos (γ / 2))
      rw [one_mul, mul_assoc, ← Real.rpow_add hx_pos, add_halves] at h2
      exact h2
    exact hpowk.trans_lt hstep

private theorem eventually_log_pow_lt_const_mul_rpow_nat {k : ℕ} {γ c : ℝ}
    (hc : 0 < c) (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in Filter.atTop, (Real.log (n : ℝ)) ^ k < c * (n : ℝ) ^ γ :=
  tendsto_natCast_atTop_atTop.eventually (eventually_log_pow_lt_const_mul_rpow_real hc hγ)

private theorem eventually_exp_const_mul_log_log_pow_lt_rpow {k : ℕ} {C γ : ℝ}
    (hC : 0 < C) (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.exp (C * (Real.log (Real.log (n : ℝ))) ^ k) < (n : ℝ) ^ γ := by
  have htend : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog := htend.eventually
    (eventually_log_pow_lt_const_mul_rpow_real (k := k) (γ := 1) (c := γ / C)
      (by positivity) zero_lt_one)
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hlog] with n hn hlt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [Real.rpow_one] at hlt
  have hmul : C * (Real.log (Real.log (n : ℝ))) ^ k < Real.log (n : ℝ) * γ := by
    have h1 := mul_lt_mul_of_pos_left hlt hC
    rw [show C * (γ / C * Real.log (n : ℝ)) = Real.log (n : ℝ) * γ by field_simp [hC.ne']] at h1
    exact h1
  rw [Real.rpow_def_of_pos hn_pos]
  exact Real.exp_lt_exp.mpr hmul

private theorem eventually_const_mul_rpow_lt_const_mul_rpow {c₁ c₂ γ₁ γ₂ : ℝ}
    (hc₂ : 0 < c₂) (hγ : γ₁ < γ₂) :
    ∀ᶠ n : ℕ in Filter.atTop, c₁ * (n : ℝ) ^ γ₁ < c₂ * (n : ℝ) ^ γ₂ := by
  have hpow := tendsto_natCast_atTop_atTop.eventually
    ((tendsto_rpow_atTop (sub_pos.mpr hγ)).eventually_gt_atTop (max 0 c₁ / c₂))
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), hpow] with n hn hlt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1 : c₁ < c₂ * (n : ℝ) ^ (γ₂ - γ₁) := by
    have h2 := mul_lt_mul_of_pos_left hlt hc₂
    rw [mul_div_cancel₀ _ hc₂.ne'] at h2
    exact (le_max_right 0 c₁).trans_lt h2
  have h3 := mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hn_pos γ₁)
  rwa [mul_assoc, ← Real.rpow_add hn_pos, sub_add_cancel] at h3

/-! ### 2. Modular Numerical Reductions -/

private theorem dim_factors_le_exp_log_log {d : ℕ} {L : ℝ} (hL : 1 ≤ L)
    (hd : (d : ℝ) ≤ 2 * 10 ^ 12 * (200 * L) ^ 4 + 1) :
    (18 * (1 + (d : ℝ) ^ 2)) ^ d ≤ Real.exp (10 ^ 48 * L ^ 8) ∧
    (8 * (d : ℝ) * (1 + (d : ℝ) ^ 2)) ^ d ≤ Real.exp (10 ^ 48 * L ^ 8) ∧
    Real.exp (10 ^ 24 * (200 * L) ^ 8) ≤ Real.exp (10 ^ 48 * L ^ 8) := by
  have hL4 : (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ hL
  have hL8 : (0 : ℝ) ≤ L ^ 8 := by positivity
  have hd1 : (d : ℝ) + 1 ≤ 4 * 10 ^ 21 * L ^ 4 := by
    have h200 : (200 * L) ^ 4 = 16 * 10 ^ 8 * L ^ 4 := by ring
    rw [h200] at hd
    nlinarith
  have hd_sq : ((d : ℝ) + 1) ^ 2 ≤ 16 * 10 ^ 42 * L ^ 8 := by
    calc ((d : ℝ) + 1) ^ 2
        ≤ (4 * 10 ^ 21 * L ^ 4) ^ 2 := pow_le_pow_left₀ (by positivity) hd1 2
      _ = 16 * 10 ^ 42 * L ^ 8 := by ring
  have h18 : (18 * (1 + (d : ℝ) ^ 2)) ^ d ≤ Real.exp (10 ^ 48 * L ^ 8) := by
    have hbase : 18 * (1 + (d : ℝ) ^ 2) ≤ (Real.exp (18 * ((d : ℝ) + 1))) ^ 2 := by
      have hexp : 18 * ((d : ℝ) + 1) ≤ Real.exp (18 * ((d : ℝ) + 1)) := by
        linarith [Real.add_one_le_exp (18 * ((d : ℝ) + 1))]
      have hsq : 18 * (1 + (d : ℝ) ^ 2) ≤ (18 * ((d : ℝ) + 1)) ^ 2 := by nlinarith
      exact hsq.trans (pow_le_pow_left₀ (by positivity) hexp 2)
    calc (18 * (1 + (d : ℝ) ^ 2)) ^ d
        ≤ ((Real.exp (18 * ((d : ℝ) + 1))) ^ 2) ^ d := pow_le_pow_left₀ (by positivity) hbase d
      _ = Real.exp (2 * (d : ℝ) * (18 * ((d : ℝ) + 1))) := by
          rw [← pow_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ Real.exp (10 ^ 48 * L ^ 8) := by
          apply Real.exp_le_exp.mpr
          nlinarith [show (d : ℝ) * ((d : ℝ) + 1) ≤ ((d : ℝ) + 1) ^ 2 by nlinarith]
  have h8 : (8 * (d : ℝ) * (1 + (d : ℝ) ^ 2)) ^ d ≤ Real.exp (10 ^ 48 * L ^ 8) := by
    have hbase : 8 * (d : ℝ) * (1 + (d : ℝ) ^ 2) ≤ (Real.exp (8 * ((d : ℝ) + 1))) ^ 3 := by
      have hexp : 8 * ((d : ℝ) + 1) ≤ Real.exp (8 * ((d : ℝ) + 1)) := by
        linarith [Real.add_one_le_exp (8 * ((d : ℝ) + 1))]
      have hcube : 8 * (d : ℝ) * (1 + (d : ℝ) ^ 2) ≤ (8 * ((d : ℝ) + 1)) ^ 3 := by nlinarith
      exact hcube.trans (pow_le_pow_left₀ (by positivity) hexp 3)
    calc (8 * (d : ℝ) * (1 + (d : ℝ) ^ 2)) ^ d
        ≤ ((Real.exp (8 * ((d : ℝ) + 1))) ^ 3) ^ d := pow_le_pow_left₀ (by positivity) hbase d
      _ = Real.exp (3 * (d : ℝ) * (8 * ((d : ℝ) + 1))) := by
          rw [← pow_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ Real.exp (10 ^ 48 * L ^ 8) := by
          apply Real.exp_le_exp.mpr
          nlinarith [show (d : ℝ) * ((d : ℝ) + 1) ≤ ((d : ℝ) + 1) ^ 2 by nlinarith]
  have hX : Real.exp (10 ^ 24 * (200 * L) ^ 8) ≤ Real.exp (10 ^ 48 * L ^ 8) := by
    apply Real.exp_le_exp.mpr
    have h200 : 10 ^ 24 * (200 * L) ^ 8 = 256 * 10 ^ 40 * L ^ 8 := by ring
    rw [h200]; nlinarith
  exact ⟨h18, h8, hX⟩

private theorem critical_energy_bounds {n : ℕ} {η C₀ V' R K U_c E_val : ℝ}
    (hη : 0 < η) (hn_pos : (0 : ℝ) < (n : ℝ)) (hlog_ge1 : 1 ≤ Real.log (n : ℝ))
    (hC₀_ge1 : 1 ≤ C₀) (hC₀_ge : 2 * 10 ^ 20 / η ^ 5 ≤ C₀)
    (hR_ge1 : 1 ≤ R) (hK_pos : 0 < K)
    (hV_lo : (η / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) / Real.log (n : ℝ) ≤ V')
    (hV_hi : V' ≤ (n : ℝ) ^ ((1 : ℝ) / 2))
    (hR_hi : R ≤ 50 * (n : ℝ) ^ ((1 : ℝ) / 6)) (hR_le_n : R ≤ (n : ℝ))
    (hK_le : K ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ))
    (hU_lo_raw : V' ^ 2 / (2 * K ^ 2) ≤ U_c) (hU_hi_raw : U_c ≤ 4 * R ^ 2)
    (hE_raw : V' ^ 5 / (128 * R * K ^ 4) ≤ E_val + 3 * R ^ 2 * V' +
      65536 * R * (U_c ^ 2 * (1 + Real.log R) + U_c * R ^ 2))
    (hE_err : (Real.log (n : ℝ)) ^ 2 < (η ^ 5 / (4 * 10 ^ 23)) * (n : ℝ) ^ ((1 : ℝ) / 6)) :
    (η ^ 2 / 128) * (n : ℝ) ^ ((1 : ℝ) / 3) ≤ U_c ∧
    U_c ≤ 10000 * (n : ℝ) ^ ((1 : ℝ) / 3) ∧
    U_c ^ 3 / (C₀ * Real.log (n : ℝ)) ≤ E_val := by
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hR_pos : 0 < R := by linarith
  have hC₀_pos : 0 < C₀ := by linarith
  have hU_lo : (η ^ 2 / 128) * (n : ℝ) ^ ((1 : ℝ) / 3) ≤ U_c := by
    have hnum : (η / 2) ^ 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ V' ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hV_lo 2
      have hn1 : ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      rw [div_pow, mul_pow, hn1] at hsq
      exact hsq
    have hden : 2 * K ^ 2 ≤ 32 * (n : ℝ) ^ ((2 : ℝ) / 3) / (Real.log (n : ℝ)) ^ 2 := by
      have hsq := pow_le_pow_left₀ hK_pos.le hK_le 2
      have hn2 : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) = (n : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num
      rw [div_pow, mul_pow, hn2] at hsq
      norm_num at hsq
      linarith [show 2 * (16 * (n : ℝ) ^ ((2 : ℝ) / 3) / (Real.log (n : ℝ)) ^ 2) =
        32 * (n : ℝ) ^ ((2 : ℝ) / 3) / (Real.log (n : ℝ)) ^ 2 by ring]
    have hfrac : ((η / 2) ^ 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) /
        (32 * (n : ℝ) ^ ((2 : ℝ) / 3) / (Real.log (n : ℝ)) ^ 2) ≤ V' ^ 2 / (2 * K ^ 2) :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    have heq : ((η / 2) ^ 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) /
        (32 * (n : ℝ) ^ ((2 : ℝ) / 3) / (Real.log (n : ℝ)) ^ 2) =
        (η ^ 2 / 128) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
      have hsub : (n : ℝ) / (n : ℝ) ^ ((2 : ℝ) / 3) = (n : ℝ) ^ ((1 : ℝ) / 3) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_sub hn_pos]; congr 1; norm_num
      have hne : (n : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      rw [← hsub]
      field_simp [hlog_pos.ne', hne]; ring
    rw [heq] at hfrac
    exact hfrac.trans hU_lo_raw
  have hU_hi : U_c ≤ 10000 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have hsq := pow_le_pow_left₀ hR_pos.le hR_hi 2
    have hn3 : ((n : ℝ) ^ ((1 : ℝ) / 6)) ^ (2 : ℕ) = (n : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num
    rw [mul_pow, hn3] at hsq
    norm_num at hsq
    linarith
  have hU_nn : 0 ≤ U_c := le_trans (by positivity) hU_lo
  have hE_lhs_lo : (η ^ 5 / 10 ^ 8) * (n : ℝ) / Real.log (n : ℝ) ≤ V' ^ 5 / (128 * R * K ^ 4) := by
    have hV5 : (η / 2) ^ 5 * (n : ℝ) ^ ((5 : ℝ) / 2) / (Real.log (n : ℝ)) ^ 5 ≤ V' ^ 5 := by
      have hp5 := pow_le_pow_left₀ (by positivity) hV_lo 5
      have hn5 : ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ (5 : ℕ) = (n : ℝ) ^ ((5 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num
      rw [div_pow, mul_pow, hn5] at hp5; exact hp5
    have hK4 : K ^ 4 ≤ 256 * (n : ℝ) ^ ((4 : ℝ) / 3) / (Real.log (n : ℝ)) ^ 4 := by
      have hp4 := pow_le_pow_left₀ hK_pos.le hK_le 4
      have hn4 : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ (4 : ℕ) = (n : ℝ) ^ ((4 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num
      rw [div_pow, mul_pow, hn4] at hp4
      norm_num at hp4
      exact hp4
    have hden : 128 * R * K ^ 4 ≤ 1638400 * (n : ℝ) ^ ((3 : ℝ) / 2) / (Real.log (n : ℝ)) ^ 4 := by
      have hmul := mul_le_mul hR_hi hK4 (by positivity) (by positivity)
      have hadd : (n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ) ^ ((4 : ℝ) / 3) =
          (n : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [← Real.rpow_add hn_pos]; congr 1; norm_num
      rw [show (50 * (n : ℝ) ^ ((1 : ℝ) / 6)) *
          (256 * (n : ℝ) ^ ((4 : ℝ) / 3) / (Real.log (n : ℝ)) ^ 4) =
          12800 * ((n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ) ^ ((4 : ℝ) / 3)) /
            (Real.log (n : ℝ)) ^ 4 by ring, hadd] at hmul
      linarith [show 128 * (12800 * (n : ℝ) ^ ((3 : ℝ) / 2) / (Real.log (n : ℝ)) ^ 4) =
        1638400 * (n : ℝ) ^ ((3 : ℝ) / 2) / (Real.log (n : ℝ)) ^ 4 by ring]
    have hV5_nn : 0 ≤ V' ^ 5 := le_trans (by positivity) hV5
    have hdiv := div_le_div₀ hV5_nn hV5 (by positivity) hden
    have heq : ((η / 2) ^ 5 * (n : ℝ) ^ ((5 : ℝ) / 2) / (Real.log (n : ℝ)) ^ 5) /
        (1638400 * (n : ℝ) ^ ((3 : ℝ) / 2) / (Real.log (n : ℝ)) ^ 4) =
        (η ^ 5 / 52428800) * (n : ℝ) / Real.log (n : ℝ) := by
      have hsub : (n : ℝ) ^ ((5 : ℝ) / 2) / (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) := by
        rw [← Real.rpow_sub hn_pos]; norm_num
      have hne : (n : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      rw [show ((η / 2) ^ 5 * (n : ℝ) ^ ((5 : ℝ) / 2) / (Real.log (n : ℝ)) ^ 5) /
          (1638400 * (n : ℝ) ^ ((3 : ℝ) / 2) / (Real.log (n : ℝ)) ^ 4) =
          (η ^ 5 / 52428800) * ((n : ℝ) ^ ((5 : ℝ) / 2) / (n : ℝ) ^ ((3 : ℝ) / 2)) /
            Real.log (n : ℝ) by field_simp [hlog_pos.ne', hne]; ring, hsub]
    rw [heq] at hdiv
    have hcoef : (η ^ 5 / 10 ^ 8) * (n : ℝ) / Real.log (n : ℝ) ≤
        (η ^ 5 / 52428800) * (n : ℝ) / Real.log (n : ℝ) := by
      gcongr; norm_num
    exact hcoef.trans hdiv
  have hE_err_ub : 3 * R ^ 2 * V' +
      65536 * R * (U_c ^ 2 * (1 + Real.log R) + U_c * R ^ 2) ≤
      (η ^ 5 / (2 * 10 ^ 8)) * (n : ℝ) / Real.log (n : ℝ) := by
    have hR2 : R ^ 2 ≤ 2500 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
      have h := pow_le_pow_left₀ hR_pos.le hR_hi 2
      have hn3 : ((n : ℝ) ^ ((1 : ℝ) / 6)) ^ (2 : ℕ) = (n : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num
      rw [mul_pow, hn3] at h; norm_num at h; exact h
    have hU2 : U_c ^ 2 ≤ 10 ^ 8 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
      have h := pow_le_pow_left₀ hU_nn hU_hi 2
      have hn2 : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) = (n : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num
      rw [mul_pow, hn2] at h; norm_num at h; linarith
    have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg hR_ge1
    have hlogR : 1 + Real.log R ≤ 2 * Real.log (n : ℝ) := by
      have := Real.log_le_log hR_pos hR_le_n; linarith
    have hUR2 : U_c * R ^ 2 ≤ 25 * 10 ^ 6 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
      have hm := mul_le_mul hU_hi hR2 (by positivity) (by positivity)
      have hadd : (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_add hn_pos]; congr 1; norm_num
      rw [show (10000 * (n : ℝ) ^ ((1 : ℝ) / 3)) * (2500 * (n : ℝ) ^ ((1 : ℝ) / 3)) =
          25 * 10 ^ 6 * ((n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)) by ring, hadd] at hm
      exact hm
    have h1 : 3 * R ^ 2 * V' ≤ 7500 * (n : ℝ) ^ ((5 : ℝ) / 6) := by
      have hV_nn : 0 ≤ V' := le_trans (by positivity) hV_lo
      have hm := mul_le_mul hR2 hV_hi hV_nn (by positivity)
      have hadd : (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) ^ ((5 : ℝ) / 6) := by
        rw [← Real.rpow_add hn_pos]; congr 1; norm_num
      rw [show (2500 * (n : ℝ) ^ ((1 : ℝ) / 3)) * (n : ℝ) ^ ((1 : ℝ) / 2) =
          2500 * ((n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 2)) by ring, hadd] at hm
      linarith
    have h2 : 65536 * R * (U_c ^ 2 * (1 + Real.log R) + U_c * R ^ 2) ≤
        10 ^ 15 * (n : ℝ) ^ ((5 : ℝ) / 6) * Real.log (n : ℝ) := by
      have hA : U_c ^ 2 * (1 + Real.log R) ≤
          2 * 10 ^ 8 * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ) := by
        have hm := mul_le_mul hU2 hlogR (by linarith) (by positivity)
        linarith
      have hB : U_c * R ^ 2 ≤ 25 * 10 ^ 6 * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hlog_ge1
          (show (0 : ℝ) ≤ 25 * 10 ^ 6 * (n : ℝ) ^ ((2 : ℝ) / 3) by positivity)
        linarith
      have hsum : U_c ^ 2 * (1 + Real.log R) + U_c * R ^ 2 ≤
          225 * 10 ^ 6 * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ) := by linarith
      have hm := mul_le_mul hR_hi hsum
        (add_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity)) (by positivity)
      have hadd : (n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ) ^ ((2 : ℝ) / 3) = (n : ℝ) ^ ((5 : ℝ) / 6) := by
        rw [← Real.rpow_add hn_pos]; congr 1; norm_num
      rw [show (50 * (n : ℝ) ^ ((1 : ℝ) / 6)) *
          (225 * 10 ^ 6 * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ)) =
          11250 * 10 ^ 6 * ((n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ) ^ ((2 : ℝ) / 3)) *
            Real.log (n : ℝ) by ring, hadd] at hm
      have hnn : 0 ≤ (n : ℝ) ^ ((5 : ℝ) / 6) * Real.log (n : ℝ) := by positivity
      nlinarith
    have htot : 3 * R ^ 2 * V' + 65536 * R * (U_c ^ 2 * (1 + Real.log R) + U_c * R ^ 2) ≤
        2 * 10 ^ 15 * (n : ℝ) ^ ((5 : ℝ) / 6) * Real.log (n : ℝ) := by
      have h1' : 7500 * (n : ℝ) ^ ((5 : ℝ) / 6) ≤
          7500 * (n : ℝ) ^ ((5 : ℝ) / 6) * Real.log (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hlog_ge1
          (by positivity : (0 : ℝ) ≤ 7500 * (n : ℝ) ^ ((5 : ℝ) / 6))
        linarith
      have hnn : 0 ≤ (n : ℝ) ^ ((5 : ℝ) / 6) * Real.log (n : ℝ) := by positivity
      linarith
    have hdom : 2 * 10 ^ 15 * (n : ℝ) ^ ((5 : ℝ) / 6) * Real.log (n : ℝ) ≤
        (η ^ 5 / (2 * 10 ^ 8)) * (n : ℝ) / Real.log (n : ℝ) := by
      rw [le_div_iff₀ hlog_pos]
      have hm := mul_lt_mul_of_pos_left hE_err
        (show (0 : ℝ) < 2 * 10 ^ 15 * (n : ℝ) ^ ((5 : ℝ) / 6) by positivity)
      have hadd : (n : ℝ) ^ ((5 : ℝ) / 6) * (n : ℝ) ^ ((1 : ℝ) / 6) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      rw [show 2 * 10 ^ 15 * (n : ℝ) ^ ((5 : ℝ) / 6) *
          (η ^ 5 / (4 * 10 ^ 23) * (n : ℝ) ^ ((1 : ℝ) / 6)) =
          (η ^ 5 / (2 * 10 ^ 8)) * ((n : ℝ) ^ ((5 : ℝ) / 6) * (n : ℝ) ^ ((1 : ℝ) / 6)) by ring,
        hadd] at hm
      linarith [show 2 * 10 ^ 15 * (n : ℝ) ^ ((5 : ℝ) / 6) * Real.log (n : ℝ) * Real.log (n : ℝ) =
        2 * 10 ^ 15 * (n : ℝ) ^ ((5 : ℝ) / 6) * (Real.log (n : ℝ)) ^ 2 by ring]
    exact htot.trans hdom
  have hE_UZ : U_c ^ 3 / (C₀ * Real.log (n : ℝ)) ≤ E_val := by
    have hE_ge : (η ^ 5 / (2 * 10 ^ 8)) * (n : ℝ) / Real.log (n : ℝ) ≤ E_val := by
      linarith [show (η ^ 5 / 10 ^ 8) * (n : ℝ) / Real.log (n : ℝ) =
        2 * ((η ^ 5 / (2 * 10 ^ 8)) * (n : ℝ) / Real.log (n : ℝ)) by ring]
    have hU3 : U_c ^ 3 ≤ 10 ^ 12 * (n : ℝ) := by
      have h := pow_le_pow_left₀ hU_nn hU_hi 3
      have hn1 : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      rw [mul_pow, hn1] at h; norm_num at h; linarith
    have h1 : U_c ^ 3 / (C₀ * Real.log (n : ℝ)) ≤
        (10 ^ 12 * (n : ℝ)) / ((2 * 10 ^ 20 / η ^ 5) * Real.log (n : ℝ)) :=
      div_le_div₀ (by positivity) hU3 (by positivity)
        (mul_le_mul_of_nonneg_right hC₀_ge hlog_pos.le)
    have h2 : (10 ^ 12 * (n : ℝ)) / ((2 * 10 ^ 20 / η ^ 5) * Real.log (n : ℝ)) =
        (η ^ 5 / (2 * 10 ^ 8)) * (n : ℝ) / Real.log (n : ℝ) := by
      field_simp [hη.ne', hlog_pos.ne']
    rw [h2] at h1
    exact h1.trans hE_ge
  exact ⟨hU_lo, hU_hi, hE_UZ⟩

/-! ### 3. Modular Pigeonhole, Collinear Pruning, and Two-Branch Contradiction -/

private theorem critical_pigeonhole_pruned_primes
    {n L₁ L₂ R : ℕ} {c a₁ a₂ : ℤ} {η C₀ δ : ℝ}
    {P_nc U_P : Finset ℕ} {U : Finset (ℕ × ℕ)} {U₁ X_U : Finset (ℤ × ℤ)}
    {Q : AddCommGroup.CenteredProgression (ℤ × ℤ)}
    (hη : 0 < η) (hn_pos : (0 : ℝ) < (n : ℝ)) (hlog_pos : 0 < Real.log (n : ℝ))
    (hC₀_pos : 0 < C₀)
    (hU_sub : U ⊆ Finset.range L₁ ×ˢ Finset.range L₂)
    (hUP_eq : U_P = nonHeavyFreePrimes (Finset.range L₁ ×ˢ Finset.range L₂)
      (fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)) P_nc R)
    (hdeg_nc : ∀ p ∈ P_nc, ((Finset.range L₁ ×ˢ Finset.range L₂).filter
      fun u ↦ (p : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).card ≤ R)
    (hV_lo : (η / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) / Real.log (n : ℝ) ≤ (U_P.card : ℝ))
    (hV_hi : (U_P.card : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2))
    (hR_hi : (R : ℝ) ≤ 50 * (n : ℝ) ^ ((1 : ℝ) / 6))
    (hU_deg_lo : ∀ u ∈ U, (U_P.card : ℝ) ≤
      4 * (R : ℝ) * ((U_P.filter fun (p : ℕ) ↦
        (p : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).card : ℝ))
    (hU₁_sub_UZ : U₁ ⊆ U.image intPt)
    (hU₁_lo : (η ^ 2 / (3072 * C₀)) * (n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ) ≤ (U₁.card : ℝ))
    (hU₁_ne : U₁.Nonempty) (hU₁_cov : U₁ ⊆ X_U + Q.toFinset)
    (hXU_le_nd : (X_U.card : ℝ) ≤ (n : ℝ) ^ δ)
    (hIstar_bd : (Real.log (n : ℝ)) ^ 2 < (η ^ 3 / (1228800 * C₀)) * (n : ℝ) ^ δ)
    (hr0_bd : 4 * (n : ℝ) ^ ((1 : ℝ) / 6 - 3 * δ) < (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 6 - 2 * δ))
    (hr0_2bd : 2 * (n : ℝ) ^ (0 : ℝ) < 1 * (n : ℝ) ^ ((1 : ℝ) / 6 - 3 * δ))
    (hPstar_bd : 100 * (n : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ) < 1 * (n : ℝ) ^ ((1 : ℝ) / 2 - 2 * δ)) :
    ∃ (x₀ : ℤ × ℤ) (U_star : Finset (ℕ × ℕ)) (r₀ : ℕ) (P_star : Finset ℕ),
      U_star ⊆ U ∧
      (∀ u ∈ U_star, ∃ z ∈ Q.box, intPt u = x₀ + Q.eval z) ∧
      2 ≤ r₀ ∧
      (n : ℝ) ^ ((1 : ℝ) / 6 - 3 * δ) ≤ (r₀ : ℝ) ∧
      P_star ⊆ U_P ∧
      (∀ p ∈ P_star, r₀ ≤ (U_star.filter fun u ↦
        (p : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).card) ∧
      (n : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ) ≤ (P_star.card : ℝ) := by
  classical
  have hV_pos : (0 : ℝ) < (U_P.card : ℝ) := lt_of_lt_of_le (by positivity) hV_lo
  let f : ℕ × ℕ → ℤ := fun u ↦ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)
  set U₁_nat : Finset (ℕ × ℕ) := U.filter fun u ↦ intPt u ∈ U₁
  have hU₁_nat_card : U₁_nat.card = U₁.card := by
    have himg : U₁_nat.image intPt = U₁ := by
      ext z
      simp only [U₁_nat, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨u, ⟨_, hz⟩, rfl⟩; exact hz
      · intro hz
        rcases Finset.mem_image.mp (hU₁_sub_UZ hz) with ⟨u, huU, rfl⟩
        exact ⟨u, ⟨huU, hz⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injective U₁_nat intPt_injective]
  have hXU_ne : X_U.Nonempty := by
    obtain ⟨z, hz⟩ := hU₁_ne
    rcases Finset.mem_add.mp (hU₁_cov hz) with ⟨x, hx, _, _, _⟩
    exact ⟨x, hx⟩
  let degP : ℕ × ℕ → ℕ := fun u ↦ (U_P.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card
  let Uof : ℤ × ℤ → Finset (ℕ × ℕ) :=
    fun x ↦ U₁_nat.filter fun u ↦ ∃ z ∈ Q.box, intPt u = x + Q.eval z
  have hU₁_biUnion : ∀ u ∈ U₁_nat, ∃ x ∈ X_U, u ∈ Uof x := by
    intro u hu
    have hu1 : intPt u ∈ U₁ := (Finset.mem_filter.mp hu).2
    rcases Finset.mem_add.mp (hU₁_cov hu1) with ⟨x, hx, q, hq, heq⟩
    rcases AddCommGroup.CenteredProgression.mem_toFinset.mp hq with ⟨z, hz, rfl⟩
    exact ⟨x, hx, Finset.mem_filter.mpr
      ⟨hu, z, AddCommGroup.CenteredProgression.mem_box.mpr hz, heq.symm⟩⟩
  obtain ⟨x₀, _, hmax_x₀⟩ :=
    Finset.exists_max_image X_U (fun x ↦ ∑ u ∈ Uof x, degP u) hXU_ne
  set U_star : Finset (ℕ × ℕ) := Uof x₀
  set I_star : ℕ := ∑ p ∈ U_P, (U_star.filter fun u ↦ (p : ℤ) ∣ f u).card
  have hI_star_eq : I_star = ∑ u ∈ U_star, degP u := by
    dsimp only [I_star, degP]; simp only [Finset.card_filter]; exact Finset.sum_comm
  have hbi : ∑ u ∈ U₁_nat, degP u ≤ ∑ x ∈ X_U, ∑ u ∈ Uof x, degP u := by
    have hrhs : ∑ x ∈ X_U, ∑ u ∈ Uof x, degP u =
        ∑ u ∈ U₁_nat, (X_U.filter fun x ↦ u ∈ Uof x).card * degP u := by
      have h1 : ∀ x ∈ X_U, ∑ u ∈ Uof x, degP u =
          ∑ u ∈ U₁_nat, if u ∈ Uof x then degP u else 0 := fun x _ ↦ by
        have hflt : Uof x = U₁_nat.filter (fun u ↦ u ∈ Uof x) := by
          ext u; constructor <;> intro hu
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, hu⟩
          · exact (Finset.mem_filter.mp hu).2
        conv_lhs => rw [hflt]
        exact Finset.sum_filter _ _
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    rw [hrhs]
    refine Finset.sum_le_sum fun u hu ↦ ?_
    obtain ⟨x, hx, hux⟩ := hU₁_biUnion u hu
    exact Nat.le_mul_of_pos_left _ (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hux⟩⟩)
  have hI₁_le : ∑ u ∈ U₁_nat, degP u ≤ X_U.card * I_star := by
    calc ∑ u ∈ U₁_nat, degP u
        ≤ ∑ x ∈ X_U, ∑ u ∈ Uof x, degP u := hbi
      _ ≤ ∑ _x ∈ X_U, ∑ u ∈ U_star, degP u := Finset.sum_le_sum hmax_x₀
      _ = X_U.card * I_star := by rw [Finset.sum_const, smul_eq_mul, hI_star_eq]
  have hI₁_lo : (U₁.card : ℝ) * (U_P.card : ℝ) ≤
      4 * (R : ℝ) * ((∑ u ∈ U₁_nat, degP u : ℕ) : ℝ) := by
    rw [← hU₁_nat_card, Nat.cast_sum, Finset.mul_sum]
    calc (U₁_nat.card : ℝ) * (U_P.card : ℝ)
        = ∑ _u ∈ U₁_nat, (U_P.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ U₁_nat, 4 * (R : ℝ) * (degP u : ℝ) :=
          Finset.sum_le_sum fun u hu ↦ hU_deg_lo u (Finset.mem_filter.mp hu).1
  have hI_star_lo : (n : ℝ) ^ ((2 : ℝ) / 3 - 2 * δ) ≤ (I_star : ℝ) := by
    have hsc1 : (η ^ 2 / (3072 * C₀)) * (η / 2) = η ^ 3 / (6144 * C₀) := by ring
    have hnum : (η ^ 3 / (6144 * C₀)) * (n : ℝ) ^ ((5 : ℝ) / 6) / (Real.log (n : ℝ)) ^ 2 ≤
        (U₁.card : ℝ) * (U_P.card : ℝ) := by
      have hm := mul_le_mul hU₁_lo hV_lo (by positivity) (by positivity)
      have hadd : (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) ^ ((5 : ℝ) / 6) := by
        rw [← Real.rpow_add hn_pos]; congr 1; norm_num
      have heq : ((η ^ 2 / (3072 * C₀)) * (n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ)) *
          ((η / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) / Real.log (n : ℝ)) =
          (η ^ 3 / (6144 * C₀)) * (n : ℝ) ^ ((5 : ℝ) / 6) / (Real.log (n : ℝ)) ^ 2 := by
        rw [← hadd, ← hsc1]; ring
      rwa [heq] at hm
    have hI_mul : (U₁.card : ℝ) * (U_P.card : ℝ) ≤
        4 * (R : ℝ) * (X_U.card : ℝ) * (I_star : ℝ) := by
      have hcast : ((∑ u ∈ U₁_nat, degP u : ℕ) : ℝ) ≤ (X_U.card : ℝ) * (I_star : ℝ) := by
        exact_mod_cast hI₁_le
      have h4R := mul_le_mul_of_nonneg_left hcast
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Nat.cast_nonneg R))
      linarith
    have hden : 4 * (R : ℝ) * (X_U.card : ℝ) ≤ 200 * (n : ℝ) ^ ((1 : ℝ) / 6 + δ) := by
      have hm := mul_le_mul hR_hi hXU_le_nd (Nat.cast_nonneg _)
        (mul_nonneg (by norm_num) (Real.rpow_nonneg hn_pos.le _))
      rw [mul_assoc, ← Real.rpow_add hn_pos] at hm
      linarith
    have hstep1 : (η ^ 3 / (6144 * C₀)) * (n : ℝ) ^ ((5 : ℝ) / 6) / (Real.log (n : ℝ)) ^ 2 ≤
        200 * (n : ℝ) ^ ((1 : ℝ) / 6 + δ) * (I_star : ℝ) :=
      hnum.trans (hI_mul.trans (mul_le_mul_of_nonneg_right hden (Nat.cast_nonneg _)))
    have hstep2 : (n : ℝ) ^ ((2 : ℝ) / 3 - 2 * δ) * (200 * (n : ℝ) ^ ((1 : ℝ) / 6 + δ)) ≤
        (η ^ 3 / (6144 * C₀)) * (n : ℝ) ^ ((5 : ℝ) / 6) / (Real.log (n : ℝ)) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hlog_pos)]
      have hm := mul_lt_mul_of_pos_left hIstar_bd
        (mul_pos (by norm_num : (0 : ℝ) < 200) (Real.rpow_pos_of_pos hn_pos ((5 : ℝ) / 6 - δ)))
      have hadd1 : (n : ℝ) ^ ((2 : ℝ) / 3 - 2 * δ) * (n : ℝ) ^ ((1 : ℝ) / 6 + δ) =
          (n : ℝ) ^ ((5 : ℝ) / 6 - δ) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      have hadd2 : (n : ℝ) ^ ((5 : ℝ) / 6 - δ) * (n : ℝ) ^ δ = (n : ℝ) ^ ((5 : ℝ) / 6) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      have hsc : 200 * (η ^ 3 / (1228800 * C₀)) = η ^ 3 / (6144 * C₀) := by
        field_simp [hC₀_pos.ne']; ring
      calc (n : ℝ) ^ ((2 : ℝ) / 3 - 2 * δ) * (200 * (n : ℝ) ^ ((1 : ℝ) / 6 + δ)) *
            (Real.log (n : ℝ)) ^ 2
          = 200 * (n : ℝ) ^ ((5 : ℝ) / 6 - δ) * (Real.log (n : ℝ)) ^ 2 := by
            rw [← hadd1]; ring
        _ ≤ 200 * (n : ℝ) ^ ((5 : ℝ) / 6 - δ) * (η ^ 3 / (1228800 * C₀) * (n : ℝ) ^ δ) := hm.le
        _ = (η ^ 3 / (6144 * C₀)) * ((n : ℝ) ^ ((5 : ℝ) / 6 - δ) * (n : ℝ) ^ δ) := by
            rw [← hsc]; ring
        _ = (η ^ 3 / (6144 * C₀)) * (n : ℝ) ^ ((5 : ℝ) / 6) := by rw [hadd2]
    exact le_of_mul_le_mul_left (by linarith :
      200 * (n : ℝ) ^ ((1 : ℝ) / 6 + δ) * (n : ℝ) ^ ((2 : ℝ) / 3 - 2 * δ) ≤
        200 * (n : ℝ) ^ ((1 : ℝ) / 6 + δ) * (I_star : ℝ))
      (mul_pos (by norm_num) (Real.rpow_pos_of_pos hn_pos _))
  set r₀ : ℕ := ⌊(I_star : ℝ) / (2 * (U_P.card : ℝ))⌋₊
  set P_star : Finset ℕ := U_P.filter fun (p : ℕ) ↦ r₀ ≤ (U_star.filter fun u ↦ (p : ℤ) ∣ f u).card
  have hr₀_lo : (n : ℝ) ^ ((1 : ℝ) / 6 - 3 * δ) ≤ (r₀ : ℝ) := by
    have hdiv : (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 6 - 2 * δ) ≤
        (I_star : ℝ) / (2 * (U_P.card : ℝ)) := by
      have h1 := div_le_div₀ (Nat.cast_nonneg I_star) hI_star_lo (mul_pos zero_lt_two hV_pos)
        (mul_le_mul_of_nonneg_left hV_hi (by norm_num : (0 : ℝ) ≤ 2))
      have hsub : (n : ℝ) ^ ((2 : ℝ) / 3 - 2 * δ) / (n : ℝ) ^ ((1 : ℝ) / 2) =
          (n : ℝ) ^ ((1 : ℝ) / 6 - 2 * δ) := by
        rw [← Real.rpow_sub hn_pos]; congr 1; ring
      rw [show (n : ℝ) ^ ((2 : ℝ) / 3 - 2 * δ) / (2 * (n : ℝ) ^ ((1 : ℝ) / 2)) =
          (1 / 2 : ℝ) * ((n : ℝ) ^ ((2 : ℝ) / 3 - 2 * δ) / (n : ℝ) ^ ((1 : ℝ) / 2)) by ring,
        hsub] at h1
      exact h1
    have hfl := Nat.lt_floor_add_one ((I_star : ℝ) / (2 * (U_P.card : ℝ)))
    rw [Real.rpow_zero, mul_one, one_mul] at hr0_2bd
    linarith
  have hr₀_ge2 : 2 ≤ r₀ := by
    rw [Real.rpow_zero, mul_one, one_mul] at hr0_2bd
    have : (2 : ℝ) < (r₀ : ℝ) := hr0_2bd.trans_le hr₀_lo
    have hlt : 2 < r₀ := by exact_mod_cast this
    omega
  have hUstar_U : U_star ⊆ U := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hP_star_lo : (n : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ) ≤ (P_star.card : ℝ) := by
    let P_lo : Finset ℕ :=
      U_P.filter fun (p : ℕ) ↦ ¬ r₀ ≤ (U_star.filter fun u ↦ (p : ℤ) ∣ f u).card
    have hsplit : I_star =
        ∑ p ∈ P_star, (U_star.filter fun u ↦ (p : ℤ) ∣ f u).card +
        ∑ p ∈ P_lo, (U_star.filter fun u ↦ (p : ℤ) ∣ f u).card :=
      (Finset.sum_filter_add_sum_filter_not U_P _ _).symm
    have hhi_part : ∑ p ∈ P_star, (U_star.filter fun u ↦ (p : ℤ) ∣ f u).card ≤ P_star.card * R := by
      calc ∑ p ∈ P_star, (U_star.filter fun u ↦ (p : ℤ) ∣ f u).card
          ≤ ∑ _p ∈ P_star, R := Finset.sum_le_sum fun p hp ↦ by
            have hp_nc : p ∈ P_nc := nonHeavyFreePrimes_subset _ _ _ _
              (hUP_eq ▸ (Finset.mem_filter.mp hp).1)
            have hsub_f := Finset.filter_subset_filter
              (fun u ↦ (p : ℤ) ∣ f u) (hUstar_U.trans hU_sub)
            exact (Finset.card_le_card hsub_f).trans (hdeg_nc p hp_nc)
        _ = P_star.card * R := by rw [Finset.sum_const, smul_eq_mul]
    have hlo_part : ((∑ p ∈ P_lo, (U_star.filter fun u ↦ (p : ℤ) ∣ f u).card : ℕ) : ℝ) ≤
        (I_star : ℝ) / 2 := by
      rw [Nat.cast_sum]
      calc ∑ p ∈ P_lo, ((U_star.filter fun u ↦ (p : ℤ) ∣ f u).card : ℝ)
          ≤ ∑ _p ∈ P_lo, ((I_star : ℝ) / (2 * (U_P.card : ℝ))) := Finset.sum_le_sum fun p hp ↦ by
            have hlt : (U_star.filter fun u ↦ (p : ℤ) ∣ f u).card < r₀ :=
              not_le.mp (Finset.mem_filter.mp hp).2
            have h1 : ((U_star.filter fun u ↦ (p : ℤ) ∣ f u).card : ℝ) ≤ (r₀ : ℝ) := by
              exact_mod_cast hlt.le
            exact h1.trans (Nat.floor_le
              (div_nonneg (Nat.cast_nonneg _) (mul_pos zero_lt_two hV_pos).le))
        _ = (P_lo.card : ℝ) * ((I_star : ℝ) / (2 * (U_P.card : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (U_P.card : ℝ) * ((I_star : ℝ) / (2 * (U_P.card : ℝ))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le U_P _)
              (div_nonneg (Nat.cast_nonneg _) (mul_pos zero_lt_two hV_pos).le)
        _ = (I_star : ℝ) / 2 := by
            rw [← mul_div_assoc, mul_comm (U_P.card : ℝ) (I_star : ℝ),
              mul_div_mul_right _ _ hV_pos.ne']
    have hI2 : (I_star : ℝ) / 2 ≤ (P_star.card : ℝ) * (R : ℝ) := by
      have hcast : (I_star : ℝ) =
          ((∑ p ∈ P_star, (U_star.filter fun u ↦ (p : ℤ) ∣ f u).card : ℕ) : ℝ) +
          ((∑ p ∈ P_lo, (U_star.filter fun u ↦ (p : ℤ) ∣ f u).card : ℕ) : ℝ) := by
        exact_mod_cast hsplit
      have hhiR : ((∑ p ∈ P_star, (U_star.filter fun u ↦ (p : ℤ) ∣ f u).card : ℕ) : ℝ) ≤
          (P_star.card : ℝ) * (R : ℝ) := by exact_mod_cast hhi_part
      linarith
    have hmul : (n : ℝ) ^ ((2 : ℝ) / 3 - 2 * δ) / 2 ≤
        (P_star.card : ℝ) * (50 * (n : ℝ) ^ ((1 : ℝ) / 6)) :=
      (div_le_div_of_nonneg_right hI_star_lo (by norm_num)).trans
        (hI2.trans (mul_le_mul_of_nonneg_left hR_hi (Nat.cast_nonneg _)))
    have hstep : (n : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ) * (50 * (n : ℝ) ^ ((1 : ℝ) / 6)) ≤
        (n : ℝ) ^ ((2 : ℝ) / 3 - 2 * δ) / 2 := by
      rw [one_mul] at hPstar_bd
      have hadd : (n : ℝ) ^ ((1 : ℝ) / 2 - 2 * δ) * (n : ℝ) ^ ((1 : ℝ) / 6) =
          (n : ℝ) ^ ((2 : ℝ) / 3 - 2 * δ) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      have hm := mul_lt_mul_of_pos_right hPstar_bd
        (mul_pos (by norm_num : (0 : ℝ) < 1 / 2)
          (Real.rpow_pos_of_pos hn_pos ((1 : ℝ) / 6)))
      linarith [show 100 * (n : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ) *
          ((1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 6)) =
          (n : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ) * (50 * (n : ℝ) ^ ((1 : ℝ) / 6)) by ring,
        show (n : ℝ) ^ ((1 : ℝ) / 2 - 2 * δ) * ((1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 6)) =
          (n : ℝ) ^ ((2 : ℝ) / 3 - 2 * δ) / 2 by rw [← hadd]; ring]
    exact le_of_mul_le_mul_right (hstep.trans hmul)
      (mul_pos (by norm_num) (Real.rpow_pos_of_pos hn_pos _))
  exact ⟨x₀, U_star, r₀, P_star, hUstar_U, fun u hu ↦ (Finset.mem_filter.mp hu).2, hr₀_ge2, hr₀_lo,
    Finset.filter_subset _ U_P, fun p hp ↦ (Finset.mem_filter.mp hp).2, hP_star_lo⟩

private theorem critical_collinear_prune_and_contradiction
    {n L₁ L₂ p_min R r₀ : ℕ} {c a₁ a₂ : ℤ} {x₀ : ℤ × ℤ} {δ : ℝ}
    {P_nc P_star : Finset ℕ} {U U_star : Finset (ℕ × ℕ)}
    {Q : AddCommGroup.CenteredProgression (ℤ × ℤ)}
    (hδ : 0 < δ) (hn_ge1 : (1 : ℝ) ≤ (n : ℝ))
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hr₀_ge2 : 2 ≤ r₀)
    (hP_prime : ∀ p ∈ P_nc, Nat.Prime p) (hP_ge : ∀ p ∈ P_nc, p_min ≤ p)
    (hP_not : ∀ p ∈ P_nc, ¬ ((p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂))
    (hmaxL : max L₁ L₂ ≤ p_min) (hpmin_sq8 : 8 * (L₁ * L₂) < p_min ^ 2)
    (hU_sub : U ⊆ Finset.range L₁ ×ˢ Finset.range L₂)
    (hUstar_U : U_star ⊆ U)
    (hUstar_gap : ∀ u ∈ U_star, ∃ z ∈ Q.box, intPt u = x₀ + Q.eval z)
    (hPstar_sub : P_star ⊆ nonHeavyFreePrimes (Finset.range L₁ ×ˢ Finset.range L₂)
      (fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)) P_nc R)
    (hPstar_deg : ∀ p ∈ P_star, r₀ ≤ (U_star.filter fun u ↦
      (p : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).card)
    (hR_hi : (R : ℝ) ≤ 50 * (n : ℝ) ^ ((1 : ℝ) / 6))
    (hU_hi : (U.card : ℝ) ≤ 10000 * (n : ℝ) ^ ((1 : ℝ) / 3))
    (hr₀_lo : (n : ℝ) ^ ((1 : ℝ) / 6 - 3 * δ) ≤ (r₀ : ℝ))
    (hPstar_lo : (n : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ) ≤ (P_star.card : ℝ))
    (hQ_pos : ∀ i, 1 ≤ Q.length i) (hQ_prop : Q.IsKProper 2)
    (hQ_box : ∀ g ∈ (Q.dilate 2).toFinset, |g.1| ≤ 2 * (L₁ : ℤ) ∧ |g.2| ≤ 2 * (L₂ : ℤ))
    (hQ_vol_le : (Q.volume : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3 + δ))
    (h18_le_nd : (18 * (1 + (Q.dim : ℝ) ^ 2)) ^ Q.dim ≤ (n : ℝ) ^ δ)
    (h8_le_nd : (8 * (Q.dim : ℝ) * (1 + (Q.dim : ℝ) ^ 2)) ^ Q.dim ≤ (n : ℝ) ^ δ)
    (hPcol_bd : 2 * 10 ^ 14 * (n : ℝ) ^ ((1 : ℝ) / 3 + 9 * δ) <
      (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ))
    (hTline_bd : 2 * (n : ℝ) ^ ((1 : ℝ) / 8 - 5 * δ) < 1 * (n : ℝ) ^ ((1 : ℝ) / 8 - 4 * δ))
    (hTline_2bd : 2 * (n : ℝ) ^ (0 : ℝ) < 1 * (n : ℝ) ^ ((1 : ℝ) / 8 - 5 * δ))
    (hfinal_bd : 2 * 10 ^ 14 * (n : ℝ) ^ ((11 : ℝ) / 24 + 15 * δ) <
      (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ)) :
    False := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  let f : ℕ × ℕ → ℤ := fun u ↦ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)
  have h3R : 3 * (R : ℝ) + 1 ≤ 200 * (n : ℝ) ^ ((1 : ℝ) / 6) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 6) := Real.one_le_rpow hn_ge1 (by norm_num)
    linarith
  have hU2 : (U.card : ℝ) ^ 2 ≤ 10 ^ 8 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hU_hi 2
    have hn2 : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) = (n : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num
    rw [mul_pow, hn2] at h; norm_num at h; linarith
  -- Remove collinear-slice primes via Szemeredi-Trotter.
  set P_nc_star : Finset ℕ :=
    P_star.filter fun (p : ℕ) ↦ IsNonCollinear (U_star.filter fun u ↦ (p : ℤ) ∣ f u)
  set P_col : Finset ℕ :=
    P_star.filter fun (p : ℕ) ↦ ¬ IsNonCollinear (U_star.filter fun u ↦ (p : ℤ) ∣ f u)
  have hPcol_sub : P_col ⊆ nonHeavyFreePrimes (Finset.range L₁ ×ˢ Finset.range L₂)
      (fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)) P_nc R :=
    (Finset.filter_subset _ P_star).trans hPstar_sub
  have hPnc_sub : P_nc_star ⊆ nonHeavyFreePrimes (Finset.range L₁ ×ˢ Finset.range L₂)
      (fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)) P_nc R :=
    (Finset.filter_subset _ P_star).trans hPstar_sub
  have hPcol_ub : (P_col.card : ℝ) < (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ) := by
    have hst := card_primes_with_collinear_subset_le_szemerediTrotter
      hL₁ hL₂ hr₀_ge2 hP_prime hP_ge hmaxL hU_sub hPcol_sub fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hpS, hnot_nc⟩
        exact ⟨U_star.filter fun u ↦ (p : ℤ) ∣ f u,
          (Finset.filter_subset _ U_star).trans hUstar_U,
          hPstar_deg p hpS, hnot_nc, fun u hu ↦ (Finset.mem_filter.mp hu).2⟩
    have hU2_r3 : (U.card : ℝ) ^ 2 * ((r₀ : ℝ) ^ 3)⁻¹ ≤
        10 ^ 8 * (n : ℝ) ^ ((1 : ℝ) / 6 + 9 * δ) := by
      have hr3 : (n : ℝ) ^ ((1 : ℝ) / 2 - 9 * δ) ≤ (r₀ : ℝ) ^ 3 := by
        have h := pow_le_pow_left₀ (Real.rpow_nonneg hn_pos.le _) hr₀_lo 3
        have hn3 : ((n : ℝ) ^ ((1 : ℝ) / 6 - 3 * δ)) ^ (3 : ℕ) =
            (n : ℝ) ^ ((1 : ℝ) / 2 - 9 * δ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; ring
        rwa [hn3] at h
      rw [← div_eq_mul_inv]
      have hd := div_le_div₀ (mul_nonneg (by norm_num) (Real.rpow_nonneg hn_pos.le _)) hU2
        (Real.rpow_pos_of_pos hn_pos _) hr3
      have hsub : (n : ℝ) ^ ((2 : ℝ) / 3) / (n : ℝ) ^ ((1 : ℝ) / 2 - 9 * δ) =
          (n : ℝ) ^ ((1 : ℝ) / 6 + 9 * δ) := by
        rw [← Real.rpow_sub hn_pos]; congr 1; ring
      rw [mul_div_assoc, hsub] at hd; exact hd
    have hU_r1 : (U.card : ℝ) * (r₀ : ℝ)⁻¹ ≤ 10 ^ 8 * (n : ℝ) ^ ((1 : ℝ) / 6 + 9 * δ) := by
      rw [← div_eq_mul_inv]
      have hd := div_le_div₀ (mul_nonneg (by norm_num) (Real.rpow_nonneg hn_pos.le _)) hU_hi
        (Real.rpow_pos_of_pos hn_pos _) hr₀_lo
      have hsub : (n : ℝ) ^ ((1 : ℝ) / 3) / (n : ℝ) ^ ((1 : ℝ) / 6 - 3 * δ) =
          (n : ℝ) ^ ((1 : ℝ) / 6 + 3 * δ) := by
        rw [← Real.rpow_sub hn_pos]; congr 1; ring
      rw [mul_div_assoc, hsub] at hd
      have hpow := Real.rpow_le_rpow_of_exponent_le hn_ge1
        (show (1 : ℝ) / 6 + 3 * δ ≤ (1 : ℝ) / 6 + 9 * δ by linarith)
      exact hd.trans (mul_le_mul (by norm_num : (10000 : ℝ) ≤ 10 ^ 8) hpow
        (Real.rpow_nonneg hn_pos.le _) (by norm_num))
    have hsum : (U.card : ℝ) ^ 2 * ((r₀ : ℝ) ^ 3)⁻¹ + (U.card : ℝ) * (r₀ : ℝ)⁻¹ ≤
        2 * 10 ^ 8 * (n : ℝ) ^ ((1 : ℝ) / 6 + 9 * δ) := by linarith
    have hsum_nn : 0 ≤ (U.card : ℝ) ^ 2 * ((r₀ : ℝ) ^ 3)⁻¹ + (U.card : ℝ) * (r₀ : ℝ)⁻¹ :=
      add_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) 3)))
        (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _)))
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_right h3R (by norm_num : (0 : ℝ) ≤ 4096)) hsum
      hsum_nn (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hn_pos.le _)) (by norm_num))
    have hadd : (n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ) ^ ((1 : ℝ) / 6 + 9 * δ) =
        (n : ℝ) ^ ((1 : ℝ) / 3 + 9 * δ) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hle_big : (P_col.card : ℝ) ≤ 2 * 10 ^ 14 * (n : ℝ) ^ ((1 : ℝ) / 3 + 9 * δ) := by
      have h1 := hst.trans hmul
      rw [show 200 * (n : ℝ) ^ ((1 : ℝ) / 6) * 4096 *
          (2 * 10 ^ 8 * (n : ℝ) ^ ((1 : ℝ) / 6 + 9 * δ)) =
          16384 * 10 ^ 10 * ((n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ) ^ ((1 : ℝ) / 6 + 9 * δ)) by ring,
        hadd] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (by norm_num : (16384 * 10 ^ 10 : ℝ) ≤ 2 * 10 ^ 14)
        (Real.rpow_nonneg hn_pos.le _))
    exact hle_big.trans_lt hPcol_bd
  have hPnc_star_lo : (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ) < (P_nc_star.card : ℝ) := by
    have hsplit : (P_star.card : ℝ) = (P_nc_star.card : ℝ) + (P_col.card : ℝ) := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := P_star)
        (p := fun (p : ℕ) ↦ IsNonCollinear (U_star.filter fun u ↦ (p : ℤ) ∣ f u))).symm
    linarith
  -- Apply two-branch successive-minima upper bound at `R₀ = n ^ (1 / 24)`.
  set R₀ : ℝ := (n : ℝ) ^ ((1 : ℝ) / 24)
  have hR₀_ge1 : 1 ≤ R₀ := Real.one_le_rpow hn_ge1 (by norm_num)
  set C_d : ℝ := (8 * (Q.dim : ℝ) * (1 + (Q.dim : ℝ) ^ 2)) ^ Q.dim
  set T_line : ℕ := ⌊(r₀ : ℝ) / (C_d * R₀)⌋₊
  have hCd_pos : 0 < C_d := by
    by_cases hd0 : Q.dim = 0
    · simp [C_d, hd0]
    · have : (0 : ℝ) < (Q.dim : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
      positivity
  have hTline_lo : (n : ℝ) ^ ((1 : ℝ) / 8 - 5 * δ) ≤ (T_line : ℝ) := by
    have hdiv : (n : ℝ) ^ ((1 : ℝ) / 8 - 4 * δ) ≤ (r₀ : ℝ) / (C_d * R₀) := by
      have hden : C_d * R₀ ≤ (n : ℝ) ^ ((1 : ℝ) / 24 + δ) := by
        have hm := mul_le_mul_of_nonneg_right h8_le_nd
          (Real.rpow_nonneg hn_pos.le ((1 : ℝ) / 24))
        rwa [← Real.rpow_add hn_pos, add_comm] at hm
      have hd := div_le_div₀ (Nat.cast_nonneg r₀) hr₀_lo
        (mul_pos hCd_pos (Real.rpow_pos_of_pos hn_pos _)) hden
      have hsub : (n : ℝ) ^ ((1 : ℝ) / 6 - 3 * δ) / (n : ℝ) ^ ((1 : ℝ) / 24 + δ) =
          (n : ℝ) ^ ((1 : ℝ) / 8 - 4 * δ) := by
        rw [← Real.rpow_sub hn_pos]; congr 1; ring
      rwa [hsub] at hd
    have hfl := Nat.lt_floor_add_one ((r₀ : ℝ) / (C_d * R₀))
    rw [one_mul] at hTline_bd
    rw [Real.rpow_zero, mul_one, one_mul] at hTline_2bd
    linarith
  have hTline_ge2 : 2 ≤ T_line := by
    rw [Real.rpow_zero, mul_one, one_mul] at hTline_2bd
    have : (2 : ℝ) < (T_line : ℝ) := hTline_2bd.trans_le hTline_lo
    have hlt : 2 < T_line := by exact_mod_cast this
    omega
  have hub := noncollinear_gap_primes_upper_bound
    hL₁ hL₂ (by omega : 1 ≤ r₀) hR₀_ge1 hQ_pos hQ_prop hQ_box
    hP_prime hP_ge hP_not hmaxL hpmin_sq8 hU_sub hPnc_sub
    (fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpS, hnc_p⟩
      exact ⟨U_star.filter fun u ↦ (p : ℤ) ∣ f u,
        (Finset.filter_subset _ U_star).trans hUstar_U, hnc_p,
        hPstar_deg p hpS, fun u hu ↦ (Finset.mem_filter.mp hu).2,
        fun u hu ↦ hUstar_gap u (Finset.mem_filter.mp hu).1⟩)
    hTline_ge2
  dsimp only at hub
  have hbr1 : (18 * (1 + (Q.dim : ℝ) ^ 2)) ^ Q.dim * (Q.volume : ℝ) ^ 2 / ((r₀ : ℝ) * R₀) ≤
      (n : ℝ) ^ ((11 : ℝ) / 24 + 15 * δ) := by
    have hnum : (18 * (1 + (Q.dim : ℝ) ^ 2)) ^ Q.dim * (Q.volume : ℝ) ^ 2 ≤
        (n : ℝ) ^ ((2 : ℝ) / 3 + 3 * δ) := by
      have hvol2 : (Q.volume : ℝ) ^ 2 ≤ (n : ℝ) ^ ((2 : ℝ) / 3 + 2 * δ) := by
        have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_vol_le 2
        have hn2 : ((n : ℝ) ^ ((1 : ℝ) / 3 + δ)) ^ (2 : ℕ) = (n : ℝ) ^ ((2 : ℝ) / 3 + 2 * δ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; ring
        rwa [hn2] at h
      have hm := mul_le_mul h18_le_nd hvol2 (sq_nonneg _) (Real.rpow_nonneg hn_pos.le _)
      rw [← Real.rpow_add hn_pos] at hm
      exact hm.trans_eq (by congr 1; ring)
    have hden : (n : ℝ) ^ ((5 : ℝ) / 24 - 3 * δ) ≤ (r₀ : ℝ) * R₀ := by
      have hm := mul_le_mul_of_nonneg_right hr₀_lo
        (Real.rpow_nonneg hn_pos.le ((1 : ℝ) / 24))
      rw [← Real.rpow_add hn_pos] at hm
      exact (by congr 1; ring : (n : ℝ) ^ ((5 : ℝ) / 24 - 3 * δ) = _).trans_le hm
    have hd := div_le_div₀ (Real.rpow_nonneg hn_pos.le _) hnum
      (Real.rpow_pos_of_pos hn_pos _) hden
    have hsub : (n : ℝ) ^ ((2 : ℝ) / 3 + 3 * δ) / (n : ℝ) ^ ((5 : ℝ) / 24 - 3 * δ) =
        (n : ℝ) ^ ((11 : ℝ) / 24 + 6 * δ) := by
      rw [← Real.rpow_sub hn_pos]; congr 1; ring
    rw [hsub] at hd
    exact hd.trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
  have hbr2 : (3 * (R : ℝ) + 1) * 4096 *
      ((U.card : ℝ) ^ 2 * ((T_line : ℝ) ^ 3)⁻¹ + (U.card : ℝ) * (T_line : ℝ)⁻¹) ≤
      17 * 10 ^ 13 * (n : ℝ) ^ ((11 : ℝ) / 24 + 15 * δ) := by
    have hU2_T3 : (U.card : ℝ) ^ 2 * ((T_line : ℝ) ^ 3)⁻¹ ≤
        10 ^ 8 * (n : ℝ) ^ ((7 : ℝ) / 24 + 15 * δ) := by
      have hT3 : (n : ℝ) ^ ((3 : ℝ) / 8 - 15 * δ) ≤ (T_line : ℝ) ^ 3 := by
        have h := pow_le_pow_left₀ (Real.rpow_nonneg hn_pos.le _) hTline_lo 3
        have hn3 : ((n : ℝ) ^ ((1 : ℝ) / 8 - 5 * δ)) ^ (3 : ℕ) =
            (n : ℝ) ^ ((3 : ℝ) / 8 - 15 * δ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; ring
        rwa [hn3] at h
      rw [← div_eq_mul_inv]
      have hd := div_le_div₀ (mul_nonneg (by norm_num) (Real.rpow_nonneg hn_pos.le _)) hU2
        (Real.rpow_pos_of_pos hn_pos _) hT3
      have hsub : (n : ℝ) ^ ((2 : ℝ) / 3) / (n : ℝ) ^ ((3 : ℝ) / 8 - 15 * δ) =
          (n : ℝ) ^ ((7 : ℝ) / 24 + 15 * δ) := by
        rw [← Real.rpow_sub hn_pos]; congr 1; ring
      rw [mul_div_assoc, hsub] at hd; exact hd
    have hU_T1 : (U.card : ℝ) * (T_line : ℝ)⁻¹ ≤
        10 ^ 8 * (n : ℝ) ^ ((7 : ℝ) / 24 + 15 * δ) := by
      rw [← div_eq_mul_inv]
      have hd := div_le_div₀ (mul_nonneg (by norm_num) (Real.rpow_nonneg hn_pos.le _)) hU_hi
        (Real.rpow_pos_of_pos hn_pos _) hTline_lo
      have hsub : (n : ℝ) ^ ((1 : ℝ) / 3) / (n : ℝ) ^ ((1 : ℝ) / 8 - 5 * δ) =
          (n : ℝ) ^ ((5 : ℝ) / 24 + 5 * δ) := by
        rw [← Real.rpow_sub hn_pos]; congr 1; ring
      rw [mul_div_assoc, hsub] at hd
      have hpow := Real.rpow_le_rpow_of_exponent_le hn_ge1
        (show (5 : ℝ) / 24 + 5 * δ ≤ (7 : ℝ) / 24 + 15 * δ by linarith)
      exact hd.trans (mul_le_mul (by norm_num : (10000 : ℝ) ≤ 10 ^ 8) hpow
        (Real.rpow_nonneg hn_pos.le _) (by norm_num))
    have hsum : (U.card : ℝ) ^ 2 * ((T_line : ℝ) ^ 3)⁻¹ + (U.card : ℝ) * (T_line : ℝ)⁻¹ ≤
        2 * 10 ^ 8 * (n : ℝ) ^ ((7 : ℝ) / 24 + 15 * δ) := by linarith
    have hsum_nn : 0 ≤ (U.card : ℝ) ^ 2 * ((T_line : ℝ) ^ 3)⁻¹ + (U.card : ℝ) * (T_line : ℝ)⁻¹ :=
      add_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) 3)))
        (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _)))
    have hm := mul_le_mul (mul_le_mul_of_nonneg_right h3R (by norm_num : (0 : ℝ) ≤ 4096)) hsum
      hsum_nn (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hn_pos.le _)) (by norm_num))
    have hadd : (n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ) ^ ((7 : ℝ) / 24 + 15 * δ) =
        (n : ℝ) ^ ((11 : ℝ) / 24 + 15 * δ) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    rw [show 200 * (n : ℝ) ^ ((1 : ℝ) / 6) * 4096 *
        (2 * 10 ^ 8 * (n : ℝ) ^ ((7 : ℝ) / 24 + 15 * δ)) =
        16384 * 10 ^ 10 * ((n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ) ^ ((7 : ℝ) / 24 + 15 * δ)) by ring,
      hadd] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right
      (by norm_num : (16384 * 10 ^ 10 : ℝ) ≤ 17 * 10 ^ 13)
      (Real.rpow_nonneg hn_pos.le _))
  have hPnc_ub : (P_nc_star.card : ℝ) ≤ 2 * 10 ^ 14 * (n : ℝ) ^ ((11 : ℝ) / 24 + 15 * δ) := by
    have hnn := Real.rpow_nonneg hn_pos.le ((11 : ℝ) / 24 + 15 * δ)
    linarith
  linarith

private theorem critical_bsg_gap_and_contradiction
    {n L₁ L₂ p_min R K : ℕ} {c a₁ a₂ : ℤ} {η C₀ δ : ℝ} {P_nc : Finset ℕ}
    (hη : 0 < η) (hδ : 0 < δ) (hn_ge1 : (1 : ℝ) ≤ (n : ℝ))
    (hlog_ge1 : 1 ≤ Real.log (n : ℝ)) (hloglog_ge1 : 1 ≤ Real.log (Real.log (n : ℝ)))
    (hC₀_ge1 : 1 ≤ C₀) (hC₀_ge : 2 * 10 ^ 20 / η ^ 5 ≤ C₀)
    (hlogC1 : 72 * (4096 ^ 2 * C₀ ^ 8) ^ 12 ≤ Real.log (n : ℝ))
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hR_pos_nat : 1 ≤ R) (hK_pos_nat : 1 ≤ K)
    (hP_prime : ∀ p ∈ P_nc, Nat.Prime p) (hP_ge : ∀ p ∈ P_nc, p_min ≤ p)
    (hP_not : ∀ p ∈ P_nc, ¬ ((p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂))
    (hP_nc_prop : ∀ p ∈ P_nc, IsNonCollinear ((Finset.range L₁ ×ˢ Finset.range L₂).filter
      fun u ↦ (p : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)))
    (hmaxL : max L₁ L₂ ≤ p_min) (hpmin_sq8 : 8 * (L₁ * L₂) < p_min ^ 2)
    (hR_diff : 25 * (L₁ * L₂) < (R + 1) * p_min)
    (hdeg_nc : ∀ p ∈ P_nc, ((Finset.range L₁ ×ˢ Finset.range L₂).filter
      fun u ↦ (p : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).card ≤ R)
    (hV4 : 4 ≤ (nonHeavyFreePrimes (Finset.range L₁ ×ˢ Finset.range L₂)
      (fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)) P_nc R).card)
    (hcov : ∀ p ∈ nonHeavyFreePrimes (Finset.range L₁ ×ˢ Finset.range L₂)
      (fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)) P_nc R,
      ∀ q ∈ nonHeavyFreePrimes (Finset.range L₁ ×ˢ Finset.range L₂)
        (fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)) P_nc R,
      p ≠ q → ∃ u ∈ Finset.range L₁ ×ˢ Finset.range L₂,
        (p : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ∧
        (q : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ))
    (hcap : ∀ u ∈ Finset.range L₁ ×ˢ Finset.range L₂,
      ((nonHeavyFreePrimes (Finset.range L₁ ×ˢ Finset.range L₂)
        (fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)) P_nc R).filter
        fun (p : ℕ) ↦ (p : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).card ≤ K)
    (hV_lo : (η / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) / Real.log (n : ℝ) ≤
      ((nonHeavyFreePrimes (Finset.range L₁ ×ˢ Finset.range L₂)
        (fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)) P_nc R).card : ℝ))
    (hV_hi : ((nonHeavyFreePrimes (Finset.range L₁ ×ˢ Finset.range L₂)
        (fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)) P_nc R).card : ℝ) ≤
      (n : ℝ) ^ ((1 : ℝ) / 2))
    (hR_hi : (R : ℝ) ≤ 50 * (n : ℝ) ^ ((1 : ℝ) / 6)) (hR_le_n : (R : ℝ) ≤ (n : ℝ))
    (hK_le : (K : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ))
    (hE_err : (Real.log (n : ℝ)) ^ 2 < (η ^ 5 / (4 * 10 ^ 23)) * (n : ℝ) ^ ((1 : ℝ) / 6))
    (hqpoly : Real.exp (10 ^ 48 * (Real.log (Real.log (n : ℝ))) ^ 8) < (n : ℝ) ^ δ)
    (hK1_bd : (Real.log (n : ℝ)) ^ 32 <
      1 / (10000 * (4096 ^ 2 * C₀ ^ 8) ^ 4) * (n : ℝ) ^ δ)
    (hIstar_bd : (Real.log (n : ℝ)) ^ 2 < (η ^ 3 / (1228800 * C₀)) * (n : ℝ) ^ δ)
    (hr0_bd : 4 * (n : ℝ) ^ ((1 : ℝ) / 6 - 3 * δ) < (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 6 - 2 * δ))
    (hr0_2bd : 2 * (n : ℝ) ^ (0 : ℝ) < 1 * (n : ℝ) ^ ((1 : ℝ) / 6 - 3 * δ))
    (hPstar_bd : 100 * (n : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ) < 1 * (n : ℝ) ^ ((1 : ℝ) / 2 - 2 * δ))
    (hPcol_bd : 2 * 10 ^ 14 * (n : ℝ) ^ ((1 : ℝ) / 3 + 9 * δ) <
      (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ))
    (hTline_bd : 2 * (n : ℝ) ^ ((1 : ℝ) / 8 - 5 * δ) < 1 * (n : ℝ) ^ ((1 : ℝ) / 8 - 4 * δ))
    (hTline_2bd : 2 * (n : ℝ) ^ (0 : ℝ) < 1 * (n : ℝ) ^ ((1 : ℝ) / 8 - 5 * δ))
    (hfinal_bd : 2 * 10 ^ 14 * (n : ℝ) ^ ((11 : ℝ) / 24 + 15 * δ) <
      (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ)) :
    False := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hC₀_pos : 0 < C₀ := by linarith
  set B := Finset.range L₁ ×ˢ Finset.range L₂
  let f : ℕ × ℕ → ℤ := fun u ↦ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)
  set P_free := nonHeavyFreePrimes B f P_nc R
  set U := B.filter fun u ↦
    P_free.card ≤ 4 * R * (P_free.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card
  set U_Z := U.image intPt
  have hstep1 := heavy_points_incidence_energy_lower_bound hL₁ hL₂ hR_pos_nat hK_pos_nat
    hP_prime hP_ge hP_not hP_nc_prop hmaxL (by omega : 2 * (L₁ * L₂) < p_min ^ 2)
    hR_diff hdeg_nc hV4 hcov hcap
  dsimp only at hstep1
  obtain ⟨hU_sub, hUZ_card, hU_lo_raw, hU_hi_raw, hU_deg_lo, hE_raw⟩ := hstep1
  obtain ⟨hU_lo, hU_hi, hE_UZ_raw⟩ := critical_energy_bounds hη hn_pos hlog_ge1 hC₀_ge1 hC₀_ge
    (by exact_mod_cast hR_pos_nat) (by exact_mod_cast hK_pos_nat)
    hV_lo hV_hi hR_hi hR_le_n hK_le hU_lo_raw hU_hi_raw hE_raw hE_err
  have hU_pos : (0 : ℝ) < (U.card : ℝ) :=
    lt_of_lt_of_le (mul_pos (by positivity) (Real.rpow_pos_of_pos hn_pos _)) hU_lo
  have hUZ_ne : U_Z.Nonempty := Finset.card_pos.mp (by rw [hUZ_card]; exact_mod_cast hU_pos)
  set K₀ : ℝ := C₀ * Real.log (n : ℝ)
  have hK₀_ge1 : 1 ≤ K₀ := one_le_mul_of_one_le_of_one_le hC₀_ge1 hlog_ge1
  have hE_UZ : (U_Z.card : ℝ) ^ 3 / K₀ ≤ (E[U_Z] : ℝ) := by rw [hUZ_card]; exact hE_UZ_raw
  obtain ⟨U', hU'_sub, hU'_lo, hU'_dbl⟩ :=
    exists_small_doubling_heavy_subset hK₀_ge1 hUZ_ne hE_UZ
  set K₁ : ℝ := (4096 * K₀ ^ 4) ^ 2
  have hK₁_ge1 : 1 ≤ K₁ := one_le_pow₀ (by have := one_le_pow₀ hK₀_ge1 (n := 4); linarith)
  have hU'_ne : U'.Nonempty := Finset.card_pos.mp (by
    have hpos : (0 : ℝ) < (U'.card : ℝ) :=
      lt_of_lt_of_le (div_pos (by rw [hUZ_card]; exact hU_pos) (by linarith)) hU'_lo
    exact_mod_cast hpos)
  obtain ⟨U₁, Q, X_U, hU₁_sub, hU₁_card, hQ_prop, hQ_pos, hQ_sub, hQ_card_ub, hQ_dim_ub,
    _, hU₁_cov, hXU_card_ub⟩ :=
    exists_kProper_centeredProgression_covering_torsionFree hU'_ne hK₁_ge1 hU'_dbl
  have hlogK1_ub : Real.log (72 * K₁ ^ 12) ≤ 200 * Real.log (Real.log (n : ℝ)) := by
    have hK1_eq : 72 * K₁ ^ 12 = 72 * (4096 ^ 2 * C₀ ^ 8) ^ 12 * (Real.log (n : ℝ)) ^ 96 := by
      dsimp only [K₁, K₀]; ring
    have hle_pow : 72 * K₁ ^ 12 ≤ (Real.log (n : ℝ)) ^ 200 := by
      rw [hK1_eq]
      calc 72 * (4096 ^ 2 * C₀ ^ 8) ^ 12 * (Real.log (n : ℝ)) ^ 96
          ≤ Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ 96 :=
            mul_le_mul_of_nonneg_right hlogC1 (pow_nonneg hlog_pos.le _)
        _ = (Real.log (n : ℝ)) ^ 97 := by ring
        _ ≤ (Real.log (n : ℝ)) ^ 200 := pow_le_pow_right₀ hlog_ge1 (by decide)
    have hlog := Real.log_le_log (mul_pos (by norm_num) (pow_pos (by linarith) 12)) hle_pow
    rwa [Real.log_pow, Nat.cast_ofNat] at hlog
  have hQ_dim_200 : (Q.dim : ℝ) ≤ 2 * 10 ^ 12 * (200 * Real.log (Real.log (n : ℝ))) ^ 4 + 1 := by
    have hnn : 0 ≤ Real.log (72 * K₁ ^ 12) := Real.log_nonneg (by
      have := one_le_pow₀ hK₁_ge1 (n := 12); linarith)
    have h4 := pow_le_pow_left₀ hnn hlogK1_ub 4
    linarith
  obtain ⟨h18_exp, h8_exp, hX_exp⟩ := dim_factors_le_exp_log_log hloglog_ge1 hQ_dim_200
  have hXU_le_nd : (X_U.card : ℝ) ≤ (n : ℝ) ^ δ := by
    have hnn : 0 ≤ Real.log (72 * K₁ ^ 12) := Real.log_nonneg (by
      have := one_le_pow₀ hK₁_ge1 (n := 12); linarith)
    have h8 := pow_le_pow_left₀ hnn hlogK1_ub 8
    have h1 : Real.exp (10 ^ 24 * (Real.log (72 * K₁ ^ 12)) ^ 8) ≤
        Real.exp (10 ^ 24 * (200 * Real.log (Real.log (n : ℝ))) ^ 8) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h8 (by norm_num))
    exact hXU_card_ub.trans (h1.trans (hX_exp.trans hqpoly.le))
  have hQ_vol_le : (Q.volume : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3 + δ) := by
    have hvol_eq : Q.toFinset.card = Q.volume :=
      (hQ_prop.isProper (by decide)).card_toFinset_eq_volume
    have hU'_le_U : (U'.card : ℝ) ≤ (U.card : ℝ) := by
      rw [← hUZ_card]; exact_mod_cast Finset.card_le_card hU'_sub
    have hK1_4 : 10000 * K₁ ^ 4 ≤ (n : ℝ) ^ δ := by
      have hK1_eq : 10000 * K₁ ^ 4 =
          10000 * (4096 ^ 2 * C₀ ^ 8) ^ 4 * (Real.log (n : ℝ)) ^ 32 := by
        dsimp only [K₁, K₀]; ring
      rw [hK1_eq]
      have hpos : (0 : ℝ) < 10000 * (4096 ^ 2 * C₀ ^ 8) ^ 4 := by positivity
      have hm := mul_lt_mul_of_pos_left hK1_bd hpos
      have hsc : (10000 * (4096 ^ 2 * C₀ ^ 8) ^ 4) * (1 / (10000 * (4096 ^ 2 * C₀ ^ 8) ^ 4)) = 1 :=
        mul_one_div_cancel hpos.ne'
      rw [← mul_assoc, hsc, one_mul] at hm
      exact hm.le
    rw [← hvol_eq]
    calc (Q.toFinset.card : ℝ) ≤ K₁ ^ 4 * (U'.card : ℝ) := hQ_card_ub
      _ ≤ K₁ ^ 4 * (10000 * (n : ℝ) ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left (hU'_le_U.trans hU_hi) (pow_nonneg (by linarith) 4)
      _ = (10000 * K₁ ^ 4) * (n : ℝ) ^ ((1 : ℝ) / 3) := by ring
      _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ ((1 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right hK1_4 (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ ((1 : ℝ) / 3 + δ) := by rw [← Real.rpow_add hn_pos, add_comm]
  have hQ_box : ∀ g ∈ (Q.dilate 2).toFinset, |g.1| ≤ 2 * (L₁ : ℤ) ∧ |g.2| ≤ 2 * (L₂ : ℤ) := by
    intro g hg
    rcases Finset.mem_sub.mp (hQ_sub hg) with ⟨s₁, hs₁, s₂, hs₂, rfl⟩
    rcases Finset.mem_add.mp hs₁ with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    rcases Finset.mem_add.mp hs₂ with ⟨v₃, hv₃, v₄, hv₄, rfl⟩
    have hbd : ∀ v ∈ U₁, (0 : ℤ) ≤ v.1 ∧ v.1 < (L₁ : ℤ) ∧ (0 : ℤ) ≤ v.2 ∧ v.2 < (L₂ : ℤ) := by
      intro v hv
      rcases Finset.mem_image.mp (hU'_sub (hU₁_sub hv)) with ⟨u, huU, rfl⟩
      have huB := Finset.mem_product.mp (hU_sub huU)
      exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (Finset.mem_range.mp huB.1),
        Int.natCast_nonneg _, Int.ofNat_lt.mpr (Finset.mem_range.mp huB.2)⟩
    obtain ⟨h1a, h1b, h1c, h1d⟩ := hbd v₁ hv₁
    obtain ⟨h2a, h2b, h2c, h2d⟩ := hbd v₂ hv₂
    obtain ⟨h3a, h3b, h3c, h3d⟩ := hbd v₃ hv₃
    obtain ⟨h4a, h4b, h4c, h4d⟩ := hbd v₄ hv₄
    exact ⟨abs_le.mpr (by simp only [Prod.fst_sub, Prod.fst_add]; omega),
      abs_le.mpr (by simp only [Prod.snd_sub, Prod.snd_add]; omega)⟩
  have hU₁_lo : (η ^ 2 / (3072 * C₀)) * (n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ) ≤
      (U₁.card : ℝ) := by
    have h6 : (U'.card : ℝ) ≤ 6 * (U₁.card : ℝ) := by exact_mod_cast hU₁_card
    have h1 : (U.card : ℝ) / (24 * K₀) ≤ (U₁.card : ℝ) := by
      rw [← hUZ_card]
      have h24 : (U_Z.card : ℝ) / (4 * K₀) / 6 = (U_Z.card : ℝ) / (24 * K₀) := by ring
      linarith
    have h2 : (η ^ 2 / 128) * (n : ℝ) ^ ((1 : ℝ) / 3) / (24 * (C₀ * Real.log (n : ℝ))) ≤
        (U.card : ℝ) / (24 * K₀) :=
      div_le_div_of_nonneg_right hU_lo
        (mul_nonneg (by norm_num) (mul_nonneg hC₀_pos.le hlog_pos.le))
    have hsc : (η ^ 2 / 128) / (24 * C₀) = η ^ 2 / (3072 * C₀) := by
      field_simp [hC₀_pos.ne']; ring
    have h3 : (η ^ 2 / 128) * (n : ℝ) ^ ((1 : ℝ) / 3) / (24 * (C₀ * Real.log (n : ℝ))) =
        (η ^ 2 / (3072 * C₀)) * (n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ) := by
      rw [← hsc]; ring
    linarith
  have hU₁_ne : U₁.Nonempty := Finset.card_pos.mp (by have := hU'_ne.card_pos; omega)
  obtain ⟨x₀, U_star, r₀, P_star, hUstar_U, hUstar_gap, hr₀_ge2, hr₀_lo,
    hPstar_sub, hPstar_deg, hPstar_lo⟩ :=
    critical_pigeonhole_pruned_primes hη hn_pos hlog_pos hC₀_pos hU_sub rfl hdeg_nc
      hV_lo hV_hi hR_hi hU_deg_lo (hU₁_sub.trans hU'_sub) hU₁_lo hU₁_ne hU₁_cov
      hXU_le_nd hIstar_bd hr0_bd hr0_2bd hPstar_bd
  exact critical_collinear_prune_and_contradiction hδ hn_ge1 hL₁ hL₂ hr₀_ge2
    hP_prime hP_ge hP_not hmaxL hpmin_sq8 hU_sub hUstar_U hUstar_gap hPstar_sub hPstar_deg
    hR_hi hU_hi hr₀_lo hPstar_lo hQ_pos hQ_prop hQ_box hQ_vol_le
    (h18_exp.trans hqpoly.le) (h8_exp.trans hqpoly.le) hPcol_bd hTline_bd hTline_2bd hfinal_bd

/-! ### 4. Main Critical-Point Refutation at `(1 / 3, 1 / 3)` -/

/-- **Unconditional critical-point refutation of `NonHeavyRank2StrongDivisorConjecture` at
`(1 / 3, 1 / 3)`**: for every `η > 0`, no rank-2 `(n, 1 / 3, 1 / 3, o(1))`-strong divisor family
can keep an `η`-fraction of `scaledPrimeBand (1 / 2) √n` inside `nonHeavyFreePrimes B f P_nc R`. -/
theorem not_nonHeavy_rank2_one_third_one_third
    (η : ℝ) (hη : 0 < η) :
    ¬ NonHeavyRank2StrongDivisorConjecture η (1 / 3) (1 / 3) := by
  classical
  set δ : ℝ := 1 / 1000
  have hδ : 0 < δ := by norm_num [δ]
  set C₀ : ℝ := max 1 (2 * 10 ^ 20 / η ^ 5)
  have hC₀_ge1 : 1 ≤ C₀ := le_max_left _ _
  have hC₀_pos : 0 < C₀ := by linarith
  have hC₀_ge : 2 * 10 ^ 20 / η ^ 5 ≤ C₀ := le_max_right _ _
  set C₁ : ℝ := 72 * (4096 ^ 2 * C₀ ^ 8) ^ 12
  have hP_band := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_card_scaledPrimeBand_ge (lam := 1 / 2) (c := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num))
  have hP_cap := eventually_card_scaledPrimeBand_divisors_le
    (lam := 1 / 2) (θ := 1 / 2) (α := 1 / 3) (C := 4) (by norm_num) (by norm_num) (by norm_num)
  have hlog_ge_e : ∀ᶠ n : ℕ in Filter.atTop, Real.exp 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop (Real.exp 1))
  have hlog_ge_C1 : ∀ᶠ n : ℕ in Filter.atTop, C₁ ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop C₁)
  have hV_ge4 := eventually_log_pow_lt_const_mul_rpow_nat (k := 1) (γ := 1 / 2) (c := η / 8)
    (by positivity) (by norm_num)
  have hK_ge1 := eventually_log_pow_lt_const_mul_rpow_nat (k := 1) (γ := 1 / 3) (c := 2)
    (by norm_num) (by norm_num)
  have hmaxL_ev := eventually_const_mul_rpow_lt_const_mul_rpow
    (c₁ := 1) (c₂ := 1 / 2) (γ₁ := 1 / 3) (γ₂ := 1 / 2) (by norm_num) (by norm_num)
  have hbox8_ev := eventually_const_mul_rpow_lt_const_mul_rpow
    (c₁ := 8) (c₂ := 1 / 4) (γ₁ := 2 / 3) (γ₂ := 1) (by norm_num) (by norm_num)
  have hR_le_n_ev := eventually_const_mul_rpow_lt_const_mul_rpow
    (c₁ := 50) (c₂ := 1) (γ₁ := 1 / 6) (γ₂ := 1) (by norm_num) (by norm_num)
  have hE_err_ev := eventually_log_pow_lt_const_mul_rpow_nat (k := 2) (γ := 1 / 6)
    (c := η ^ 5 / (4 * 10 ^ 23)) (by positivity) (by norm_num)
  have hqpoly_ev := eventually_exp_const_mul_log_log_pow_lt_rpow (k := 8)
    (C := 10 ^ 48) (γ := δ) (by norm_num) hδ
  have hK1_ev := eventually_log_pow_lt_const_mul_rpow_nat (k := 32) (γ := δ)
    (c := 1 / (10000 * (4096 ^ 2 * C₀ ^ 8) ^ 4)) (by positivity) hδ
  have hIstar_ev := eventually_log_pow_lt_const_mul_rpow_nat (k := 2) (γ := δ)
    (c := η ^ 3 / (1228800 * C₀)) (by positivity) hδ
  have hr0_ev := eventually_const_mul_rpow_lt_const_mul_rpow
    (c₁ := 4) (c₂ := 1 / 2) (γ₁ := 1 / 6 - 3 * δ) (γ₂ := 1 / 6 - 2 * δ)
    (by norm_num) (by norm_num [δ])
  have hr0_ge2_ev := eventually_const_mul_rpow_lt_const_mul_rpow
    (c₁ := 2) (c₂ := 1) (γ₁ := 0) (γ₂ := 1 / 6 - 3 * δ) (by norm_num) (by norm_num [δ])
  have hPstar_ev := eventually_const_mul_rpow_lt_const_mul_rpow
    (c₁ := 100) (c₂ := 1) (γ₁ := 1 / 2 - 3 * δ) (γ₂ := 1 / 2 - 2 * δ)
    (by norm_num) (by norm_num [δ])
  have hPcol_ev := eventually_const_mul_rpow_lt_const_mul_rpow
    (c₁ := 2 * 10 ^ 14) (c₂ := 1 / 2) (γ₁ := 1 / 3 + 9 * δ) (γ₂ := 1 / 2 - 3 * δ)
    (by norm_num) (by norm_num [δ])
  have hTline_ev := eventually_const_mul_rpow_lt_const_mul_rpow
    (c₁ := 2) (c₂ := 1) (γ₁ := 1 / 8 - 5 * δ) (γ₂ := 1 / 8 - 4 * δ)
    (by norm_num) (by norm_num [δ])
  have hTline_ge2_ev := eventually_const_mul_rpow_lt_const_mul_rpow
    (c₁ := 2) (c₂ := 1) (γ₁ := 0) (γ₂ := 1 / 8 - 5 * δ) (by norm_num) (by norm_num [δ])
  have hfinal_ev := eventually_const_mul_rpow_lt_const_mul_rpow
    (c₁ := 2 * 10 ^ 14) (c₂ := 1 / 2) (γ₁ := 11 / 24 + 15 * δ) (γ₂ := 1 / 2 - 3 * δ)
    (by norm_num) (by norm_num [δ])
  have hev1 := ((((Filter.eventually_ge_atTop (16 : ℕ)).and hP_band).and hP_cap).and
    (hlog_ge_e.and hlog_ge_C1)).and ((hV_ge4.and hK_ge1).and (hmaxL_ev.and hbox8_ev))
  have hev2 := (((hR_le_n_ev.and hE_err_ev).and (hqpoly_ev.and hK1_ev)).and
    ((hIstar_ev.and hr0_ev).and (hr0_ge2_ev.and hPstar_ev))).and
    ((hPcol_ev.and hTline_ev).and (hTline_ge2_ev.and hfinal_ev))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
  rintro ⟨_, _, _, hconj⟩
  obtain ⟨n, hn, p₁, p₂, hpair, hdens⟩ := hconj N₀
  obtain ⟨⟨⟨⟨⟨hn16, hPb⟩, hPc⟩, ⟨hloge, hlogC1⟩⟩, ⟨⟨hV4ev, hK1ev⟩, ⟨hmaxL_bd, hbox8_bd⟩⟩⟩,
    ⟨⟨⟨⟨hRn, hE_err⟩, ⟨hqpoly, hK1_bd⟩⟩, ⟨⟨hIstar_bd, hr0_bd⟩, ⟨hr0_2bd, hPstar_bd⟩⟩⟩,
     ⟨⟨hPcol_bd, hTline_bd⟩, ⟨hTline_2bd, hfinal_bd⟩⟩⟩⟩ := hN₀ n hn
  rcases hpair with ⟨_, _, _, _, _, _, hvS, _, hpS, hpT, hdiv⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hloglog_ge1 : 1 ≤ Real.log (Real.log (n : ℝ)) := by
    have := Real.log_le_log (Real.exp_pos 1) hloge
    rwa [Real.log_exp] at this
  set L₁ := p₁.bound + 1
  set L₂ := p₂.bound + 1
  set B := Finset.range L₁ ×ˢ Finset.range L₂
  set c : ℤ := (p₁.start : ℤ) - (p₂.start : ℤ)
  set a₁ : ℤ := (p₁.step : ℤ)
  set a₂ : ℤ := -(p₂.step : ℤ)
  let f : ℕ × ℕ → ℤ := fun u ↦ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)
  set P := scaledPrimeBand (1 / 2) (Real.sqrt (n : ℝ))
  set P_nc := (P.filter fun (p : ℕ) ↦ ¬ ((p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂)).filter
    fun (p : ℕ) ↦ IsNonCollinear (B.filter fun u ↦ (p : ℤ) ∣ f u)
  set p_min : ℕ := ⌊Real.sqrt (n : ℝ) / 2⌋₊ + 1
  set R : ℕ := 25 * (L₁ * L₂) / p_min
  set P_free := nonHeavyFreePrimes B f P_nc R
  have hPfree_sub_nc : P_free ⊆ P_nc := nonHeavyFreePrimes_subset B f P_nc R
  have hPnc_sub_P : P_nc ⊆ P := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hPfree_sub_P : P_free ⊆ P := hPfree_sub_nc.trans hPnc_sub_P
  have hL₁_le : (L₁ : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
    simpa only [GeneralizedAP.prodSize_cons, GeneralizedAP.prodSize_nil, mul_one] using hpS
  have hL₂_le : (L₂ : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
    simpa only [GeneralizedAP.prodSize_cons, GeneralizedAP.prodSize_nil, mul_one] using hpT
  have hL_le : ((L₁ * L₂ : ℕ) : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [Nat.cast_mul, show (2 : ℝ) / 3 = (1 : ℝ) / 3 + (1 : ℝ) / 3 by norm_num,
      Real.rpow_add hn_pos]
    exact mul_le_mul hL₁_le hL₂_le (Nat.cast_nonneg _) (by positivity)
  have hpmin_gt : (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) < (p_min : ℝ) := by
    have h1 := Nat.lt_floor_add_one (Real.sqrt (n : ℝ) / 2)
    have h2 : (p_min : ℝ) = (⌊Real.sqrt (n : ℝ) / 2⌋₊ : ℝ) + 1 := by
      dsimp only [p_min]; rw [Nat.cast_add, Nat.cast_one]
    rw [h2, Real.sqrt_eq_rpow]; rw [Real.sqrt_eq_rpow] at h1; linarith
  have hP_ge : ∀ p ∈ P, p_min ≤ p := fun p hp ↦ by
    have h := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have hhalf : (1 / 2 : ℝ) * Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) / 2 := by ring
    dsimp only [p_min]; rw [← hhalf]; omega
  have hP_prime : ∀ p ∈ P, Nat.Prime p := fun _ hp ↦ mem_scaledPrimeBand_prime hp
  have hP_not : ∀ p ∈ P_nc, ¬ ((p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂) := fun _ hp ↦
    (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hP_nc_prop : ∀ p ∈ P_nc, IsNonCollinear (B.filter fun u ↦ (p : ℤ) ∣ f u) := fun _ hp ↦
    (Finset.mem_filter.mp hp).2
  have hP_card_lo : (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) / Real.log (n : ℝ) ≤ (P.card : ℝ) := by
    dsimp only [Function.comp_apply] at hPb
    have hP_eq : scaledPrimeBand (1 / 2) (Real.sqrt (n : ℝ)) = P := rfl
    rw [hP_eq, Real.log_sqrt hn_pos.le, Real.sqrt_eq_rpow] at hPb
    have heq : 1 / 4 * (n : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (n : ℝ) / 2) =
        1 / 2 * (n : ℝ) ^ ((1 : ℝ) / 2) / Real.log (n : ℝ) := by field_simp; ring
    linarith
  have hV_lo : (η / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) / Real.log (n : ℝ) ≤ (P_free.card : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hP_card_lo hη.le
    have h2 : η * (1 / 2 * (n : ℝ) ^ ((1 : ℝ) / 2) / Real.log (n : ℝ)) =
        (η / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) / Real.log (n : ℝ) := by ring
    have hdens' : η * (P.card : ℝ) ≤ (P_free.card : ℝ) := hdens
    linarith
  have hV_hi : (P_free.card : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : P_free.card ≤ ⌊Real.sqrt (n : ℝ)⌋₊ :=
      (Finset.card_le_card hPfree_sub_P).trans
        ((Finset.card_filter_le _ _).trans (by rw [Nat.card_Ioc]; exact Nat.sub_le _ _))
    exact (Nat.cast_le.mpr h1).trans
      ((Nat.floor_le (Real.sqrt_nonneg _)).trans_eq (Real.sqrt_eq_rpow _))
  have hV4 : 4 ≤ P_free.card := by
    rw [pow_one] at hV4ev
    have hgt : (4 : ℝ) < (η / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) / Real.log (n : ℝ) := by
      rw [lt_div_iff₀ hlog_pos]; linarith
    have : (4 : ℝ) < (P_free.card : ℝ) := hgt.trans_le hV_lo
    have hlt : 4 < P_free.card := by exact_mod_cast this
    omega
  have hf_mem : ∀ u ∈ B, f u ∈ { a : ℤ | ∃ s ∈ (GeneralizedAP.mk [p₁]).toFinset,
      ∃ t ∈ (GeneralizedAP.mk [p₂]).toFinset, a = (s : ℤ) - (t : ℤ) } := fun u hu ↦ by
    have hu1 := Finset.mem_range.mp (Finset.mem_product.mp hu).1
    have hu2 := Finset.mem_range.mp (Finset.mem_product.mp hu).2
    refine ⟨p₁.start + u.1 * p₁.step,
      GeneralizedAP.toFinset_singleton p₁ ▸ ArithProg.mem_toFinset.mpr ⟨u.1, by omega, rfl⟩,
      p₂.start + u.2 * p₂.step,
      GeneralizedAP.toFinset_singleton p₂ ▸ ArithProg.mem_toFinset.mpr ⟨u.2, by omega, rfl⟩, ?_⟩
    dsimp only [f, c, a₁, a₂]; push_cast; ring
  have hcov : ∀ p ∈ P_free, ∀ q ∈ P_free, p ≠ q →
      ∃ u ∈ B, (p : ℤ) ∣ f u ∧ (q : ℤ) ∣ f u := fun p hp q hq hne ↦ by
    have hpP := hPfree_sub_P hp; have hqP := hPfree_sub_P hq
    have hmul_le : p * q ≤ n := by
      have h1 : ((p * q : ℕ) : ℝ) ≤ (n : ℝ) := by
        rw [Nat.cast_mul]
        exact (mul_le_mul (mem_scaledPrimeBand_le (Real.sqrt_nonneg _) hpP)
          (mem_scaledPrimeBand_le (Real.sqrt_nonneg _) hqP)
          (Nat.cast_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hn_pos.le)
      exact_mod_cast h1
    have hmul_pos : 1 ≤ p * q := Nat.mul_pos (hP_prime p hpP).pos (hP_prime q hqP).pos
    obtain ⟨a, ⟨s, hs, t, ht, rfl⟩, hdvd⟩ := hdiv.2 (p * q) hmul_pos hmul_le
    rw [GeneralizedAP.toFinset_singleton] at hs ht
    obtain ⟨x, hx, rfl⟩ := ArithProg.mem_toFinset.mp hs
    obtain ⟨y, hy, rfl⟩ := ArithProg.mem_toFinset.mp ht
    have hfeq : f (x, y) = ((p₁.start + x * p₁.step : ℕ) : ℤ) - (p₂.start + y * p₂.step : ℕ) := by
      dsimp only [f, c, a₁, a₂]; push_cast; ring
    have huB : (x, y) ∈ B :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    rw [← hfeq, Nat.cast_mul] at hdvd
    exact ⟨(x, y), huB, dvd_trans (dvd_mul_right _ _) hdvd, dvd_trans (dvd_mul_left _ _) hdvd⟩
  set K : ℕ := ⌊4 * (n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ)⌋₊
  have hK_pos_nat : 1 ≤ K := by
    rw [pow_one] at hK1ev
    have h1 : ((1 : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ) := by
      rw [Nat.cast_one, le_div_iff₀ hlog_pos]; linarith
    exact Nat.le_floor h1
  have hK_le : (K : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ) :=
    Nat.floor_le (by positivity)
  have hcap : ∀ u ∈ B, (P_free.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card ≤ K := fun u hu ↦ by
    have hpos : (0 : ℤ) < f u := hdiv.1 (f u) (hf_mem u hu)
    rcases hf_mem u hu with ⟨s, hs, t, _, hst⟩
    have hle_exp : ((f u).natAbs : ℝ) ≤ Real.exp ((n : ℝ) ^ ((1 : ℝ) / 3)) := by
      have hs_le := (hvS s hs).2
      have hnat : (f u).natAbs ≤ s := by omega
      exact (Nat.cast_le.mpr hnat).trans hs_le
    have hP_eq : P = scaledPrimeBand (1 / 2) ((n : ℝ) ^ ((1 : ℝ) / 2)) := by
      dsimp only [P]; rw [Real.sqrt_eq_rpow]
    have hsub : (P_free.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u) ⊆
        (scaledPrimeBand (1 / 2) ((n : ℝ) ^ ((1 : ℝ) / 2))).filter fun (p : ℕ) ↦
          p ∣ (f u).natAbs :=
      fun p hp ↦ Finset.mem_filter.mpr
        ⟨hP_eq ▸ hPfree_sub_P (Finset.mem_filter.mp hp).1,
          Int.ofNat_dvd_left.mp (Finset.mem_filter.mp hp).2⟩
    exact (Finset.card_le_card hsub).trans
      (hPc (f u).natAbs (Int.natAbs_pos.mpr (by omega)) hle_exp)
  have hdeg_nc : ∀ p ∈ P_nc, (B.filter fun u ↦ (p : ℤ) ∣ f u).card ≤ R := fun p hp ↦ by
    have hpP := hPnc_sub_P hp
    exact ((Nat.le_div_iff_mul_le (hP_prime p hpP).pos).mpr
      (noncollinear_card_mul_prime_le (by omega : 1 ≤ L₁) (by omega : 1 ≤ L₂)
        (hP_prime p hpP) (hP_not p hp) (Finset.mem_filter.mp hp).2)).trans
      (Nat.div_le_div_left (hP_ge p hpP) (by omega : 0 < p_min))
  have hR_pos_nat : 1 ≤ R := by
    obtain ⟨p, hp, q, hq, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < P_free.card)
    obtain ⟨u, huB, hpu, _⟩ := hcov p hp q hq hne
    exact (Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huB, hpu⟩⟩).trans_le
      (hdeg_nc p (hPfree_sub_nc hp))
  have hR_hi : (R : ℝ) ≤ 50 * (n : ℝ) ^ ((1 : ℝ) / 6) := by
    have h1 : (R : ℝ) * (p_min : ℝ) ≤ 25 * ((L₁ * L₂ : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_mul_le_self (25 * (L₁ * L₂)) p_min)
    have h2 : (R : ℝ) * ((1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2)) ≤
        25 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
      calc (R : ℝ) * ((1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2))
          ≤ (R : ℝ) * (p_min : ℝ) := mul_le_mul_of_nonneg_left hpmin_gt.le (Nat.cast_nonneg R)
        _ ≤ 25 * ((L₁ * L₂ : ℕ) : ℝ) := h1
        _ ≤ 25 * (n : ℝ) ^ ((2 : ℝ) / 3) := by linarith
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) := by positivity
    rw [← le_div_iff₀ hpos] at h2
    refine h2.trans (le_of_eq ?_)
    have hsub : (n : ℝ) ^ ((2 : ℝ) / 3) / (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) ^ ((1 : ℝ) / 6) := by
      rw [← Real.rpow_sub hn_pos]; congr 1; norm_num
    rw [← hsub]
    have hne : (n : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    field_simp [hne]; ring
  have hR_le_n : (R : ℝ) ≤ (n : ℝ) := by
    rw [Real.rpow_one, one_mul] at hRn; linarith
  have hmaxL : max L₁ L₂ ≤ p_min := by
    rw [one_mul] at hmaxL_bd
    have h1 : ((max L₁ L₂ : ℕ) : ℝ) < (p_min : ℝ) := by
      rw [Nat.cast_max]
      exact (max_le hL₁_le hL₂_le).trans_lt (hmaxL_bd.trans hpmin_gt)
    have h2 : max L₁ L₂ < p_min := by exact_mod_cast h1
    omega
  have hpmin_sq8 : 8 * (L₁ * L₂) < p_min ^ 2 := by
    rw [Real.rpow_one] at hbox8_bd
    have h1 : (1 / 4 : ℝ) * (n : ℝ) < (p_min : ℝ) ^ 2 := by
      have hsq := pow_lt_pow_left₀ hpmin_gt (by positivity) (by decide : 2 ≠ 0)
      have hsqn : ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      rw [mul_pow, hsqn] at hsq; norm_num at hsq; exact hsq
    have h2 : ((8 * (L₁ * L₂) : ℕ) : ℝ) < ((p_min ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]; linarith
    exact_mod_cast h2
  have hR_diff : 25 * (L₁ * L₂) < (R + 1) * p_min := by
    rw [mul_comm (R + 1) p_min]
    exact Nat.lt_mul_div_succ (25 * (L₁ * L₂)) (by omega : 0 < p_min)
  exact critical_bsg_gap_and_contradiction hη hδ hn_ge1 hlog_ge1 hloglog_ge1 hC₀_ge1 hC₀_ge
    hlogC1 (by omega : 1 ≤ L₁) (by omega : 1 ≤ L₂) hR_pos_nat hK_pos_nat
    (fun p hp ↦ hP_prime p (hPnc_sub_P hp)) (fun p hp ↦ hP_ge p (hPnc_sub_P hp))
    hP_not hP_nc_prop hmaxL hpmin_sq8 hR_diff hdeg_nc hV4 hcov hcap
    hV_lo hV_hi hR_hi hR_le_n hK_le hE_err hqpoly hK1_bd hIstar_bd hr0_bd hr0_2bd
    hPstar_bd hPcol_bd hTline_bd hTline_2bd hfinal_bd

end Papers.rank2_umans_wang_refutation

end
