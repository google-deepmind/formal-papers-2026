/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.RandomPavingTail
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Turn logarithmic-order matrix moments into arbitrary polynomial tails,
including the dimension prefactor from the trace. -/

namespace Papers.fourier_ten_percent

public section

namespace FourierLogarithmicTail

open Filter
open scoped Topology

/-- A dimension prefactor of order n is absorbed by choosing one more
power of decay before taking the logarithmic moment. -/
theorem dimension_power_tail (d q : ℕ → ℝ) {C A : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hd : ∀ᶠ n in atTop, d n ≤ C*n)
    (hq₀ : ∀ᶠ n in atTop, 0 ≤ q n)
    (hq : Tendsto q atTop (𝓝 0)) :
    ∀ᶠ n in atTop, d n*q n^(2*⌈Real.log n⌉₊) ≤ C*(n:ℝ)^(-A) := by
  have hs : ∀ᶠ n in atTop, q n ≤ Real.exp (-(A+1)/2) :=
    hq.eventually_le_const (Real.exp_pos _)
  filter_upwards [hd,hq₀,hs,eventually_ge_atTop (1:ℕ)] with n hdn hqn hsn hn
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm : 2*Real.log n ≤ ((2*⌈Real.log n⌉₊ : ℕ) : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)
  have hv : q n^(2*⌈Real.log n⌉₊) ≤ (n:ℝ)^(-(A+1)) := by
    simpa only [div_one] using RandomPavingTail.logarithmic_power (M := q n) (u := 1) hn0
      (by linarith : 0 ≤ A+1) hm (by simpa using hqn) (by simpa using hsn)
  calc
    _ ≤ (C*n)*q n^(2*⌈Real.log n⌉₊) :=
      mul_le_mul_of_nonneg_right hdn (pow_nonneg hqn _)
    _ ≤ (C*n)*(n:ℝ)^(-(A+1)) :=
      mul_le_mul_of_nonneg_left hv (mul_nonneg hC hn0.le)
    _ = C*((n:ℝ)^(1:ℝ)*(n:ℝ)^(-(A+1))) := by rw [Real.rpow_one,mul_assoc]
    _ = _ := by
      rw [← Real.rpow_add hn0,show (1:ℝ)+(-(A+1)) = -A by ring]

/-- The moment ratio tends to zero when the site variance scale is at least
two inverse logarithms smaller than the square of the threshold. -/
theorem variance_ratio_tendsto_zero (v t : ℕ → ℝ) (e : ℕ) {C : ℝ}
    (hC : 0 ≤ C) (hv₀ : ∀ᶠ n in atTop, 0 ≤ v n)
    (hv : ∀ᶠ n : ℕ in atTop, v n ≤ C/(Real.log n)^(2*e+2))
    (ht : ∀ᶠ n : ℕ in atTop, 1/(Real.log n)^e ≤ t n) :
    Tendsto (fun n : ℕ => (2*(2*⌈Real.log n⌉₊ : ℕ):ℝ)*v n/(t n)^2) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => (8*C)/(Real.log n)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hlog) :
        Tendsto (fun n : ℕ => (8*C)*(Real.log n)⁻¹) atTop (𝓝 ((8*C)*0)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [hv₀] with n hn
    positivity
  · filter_upwards [hv₀,hv,ht,hlog.eventually_ge_atTop 1] with n hn₀ hnᵥ hnₜ hL
    let L := Real.log n
    change 1 ≤ L at hL
    have hL0 : 0 < L := by linarith
    have ht0 : 0 < t n := (one_div_pos.mpr (pow_pos hL0 _)).trans_le hnₜ
    have hp : (2*(2*⌈Real.log n⌉₊ : ℕ):ℝ) ≤ 8*L := by
      have hc : (⌈L⌉₊ : ℝ) < L+1 := Nat.ceil_lt_add_one (by positivity)
      push_cast
      linarith
    have hts : (1/L^e)^2 ≤ (t n)^2 := pow_le_pow_left₀ (by positivity) hnₜ _
    calc
      _ ≤ ((8*L)*(C/L^(2*e+2)))/(t n)^2 :=
        div_le_div_of_nonneg_right (mul_le_mul hp hnᵥ hn₀ (by positivity)) (sq_nonneg _)
      _ ≤ ((8*L)*(C/L^(2*e+2)))/((1/L^e)^2) :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (by positivity)) hts
      _ = 8*C/L := by
        rw [pow_add,show 2*e=e*2 by omega,pow_mul]
        field_simp
        ring


open Asymptotics

/-- A polylogarithmic degree word bound absorbs any fixed square of
log log n in an arbitrarily small positive power of n. -/
theorem exp_loglog_sq_le_rpow (S : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Real.exp (S*(Real.log (Real.log n))^2) ≤ (n:ℝ)^ε := by
  have tlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have small := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (s := 1) zero_lt_one).comp_tendsto tlog
  have epos : 0 < ε / (1+|S|) := div_pos hε (by positivity)
  filter_upwards [small.bound epos, tlog.eventually_ge_atTop 1, eventually_ge_atTop (1:ℕ)]
    with n hn hL hN
  have npos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have H : (Real.log (Real.log n))^2 ≤ (ε/(1+|S|))* Real.log n := by
    simpa only [Function.comp_apply,Real.rpow_one,Real.rpow_two,
      Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (Real.log (Real.log n))),
          abs_of_nonneg (show 0 ≤ Real.log n by linarith)]
      using hn
  rw [Real.rpow_def_of_pos npos]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ (1+|S|)*(Real.log (Real.log n))^2 :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self S]) (sq_nonneg _)
    _ ≤ (1+|S|)*((ε/(1+|S|))*Real.log n) :=
      mul_le_mul_of_nonneg_left H (by positivity)
    _ = _ := by
      field_simp
      ring

/-- The combinatorial numerator appearing in the open-path estimate has
subpolynomial growth when the degree is logarithmic in log n and coherence
is polylogarithmic. This includes zero degrees and zero moment order. -/
theorem growing_degree_factor (k : ℕ → ℕ) (C : ℕ → ℝ) (r : ℕ) (D H : ℝ)
    (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hk : ∀ᶠ n : ℕ in atTop, (k n:ℝ) ≤ D*Real.log (Real.log n))
    (hC : ∀ᶠ n : ℕ in atTop, 0 < C n)
    (hlogC : ∀ᶠ n : ℕ in atTop, Real.log (C n) ≤ H*Real.log (Real.log n))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((r*k n:ℕ):ℝ)^(2*r*k n)*C n^(2*r*(k n+1)) ≤ (n:ℝ)^ε := by
  let S : ℝ := 2*(r:ℝ)^2*D^2 + 2*(r:ℝ)*(D+1)*H
  have hll : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [exp_loglog_sq_le_rpow S hε,hll.eventually_ge_atTop 1,hk,hC,hlogC]
    with n hpow hL hkn hCn hlogn
  let L := Real.log (Real.log n)
  have hL0 : 0 ≤ L := by linarith
  have hk1 : (k n:ℝ)+1 ≤ (D+1)*L := by linarith
  have hlog_second :
      ((2*r*(k n+1):ℕ):ℝ) * Real.log (C n) ≤ 2*(r:ℝ)*(D+1)*H*L^2 := by
    push_cast
    calc
      _ ≤ 2*(r:ℝ)*((k n:ℝ)+1)*(H*L) := by
        apply mul_le_mul_of_nonneg_left hlogn (by positivity)
      _ ≤ (2*(r:ℝ)*((D+1)*L))*(H*L) := by
        gcongr
      _ = _ := by ring
  by_cases hzero : r*k n=0
  · have hz : 2*r*k n=0 := by rw [Nat.mul_assoc,hzero,Nat.mul_zero]
    rw [hz,pow_zero,one_mul,← Real.exp_log hCn,← Real.exp_nat_mul]
    refine (Real.exp_le_exp.mpr ?_).trans hpow
    exact hlog_second.trans
        (by dsimp [S]; nlinarith [mul_nonneg (show 0 ≤ 2*(r:ℝ)^2*D^2 by positivity) (sq_nonneg L)])
  · have hpos : 0 < ((r*k n:ℕ):ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hzero
    have hlog_first :
        ((2*r*k n:ℕ):ℝ)*Real.log ((r*k n:ℕ):ℝ) ≤ 2*(r:ℝ)^2*D^2*L^2 := by
      have b : Real.log ((r*k n:ℕ):ℝ) ≤ ((r*k n:ℕ):ℝ) :=
        (Real.log_le_sub_one_of_pos hpos).trans (sub_le_self _ zero_le_one)
      push_cast at b ⊢
      calc
        _ ≤ 2*(r:ℝ)*(k n:ℝ)*((r:ℝ)*(k n:ℝ)) :=
          mul_le_mul_of_nonneg_left b (by positivity)
        _ ≤ 2*(r:ℝ)*(D*L)*((r:ℝ)*(D*L)) := by
          gcongr
        _ = _ := by ring
    rw [← Real.exp_log hpos,← Real.exp_log hCn,← Real.exp_nat_mul,← Real.exp_nat_mul,
      ← Real.exp_add]
    refine (Real.exp_le_exp.mpr ?_).trans hpow
    dsimp [S]
    nlinarith

end FourierLogarithmicTail

end

end Papers.fourier_ten_percent
