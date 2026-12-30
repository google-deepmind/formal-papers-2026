/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.ExponentialScale

/-! # Measurement precision below the exponential instance saturation threshold -/

@[expose] public section

open Filter Asymptotics
open scoped Topology NNReal

namespace Papers.arxiv_2612_42617

/-- The logarithmic denominator at any fixed multiple of the critical measurement variance. -/
private theorem rough_precision_denominator_limit {ν K : ℝ} (hK : 0 < K) :
    Tendsto (fun n : ℕ => (1+Real.log (1/(K*((Real.log n)^2/n)^ν⁻¹)))/Real.log n)
      atTop (𝓝 ν⁻¹) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hconst : Tendsto (fun n : ℕ => (1-Real.log K)/Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hloglog : Tendsto (fun n : ℕ => Real.log (Real.log n)/Real.log n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop
      1 0 1 one_ne_zero).comp hlog
  have h := hconst.add (((tendsto_const_nhds (x:=(1:ℝ))).sub (hloglog.const_mul 2)).const_mul ν⁻¹)
  apply Tendsto.congr' _ (by simpa using h)
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have hn' : (1:ℝ)<n := by exact_mod_cast hn
  have hln := Real.log_pos hn'
  have hn₀ := zero_lt_one.trans hn'
  have ht := Real.rpow_pos_of_pos (div_pos (sq_pos_of_pos hln) hn₀) ν⁻¹
  change (1-Real.log K)/Real.log n+ν⁻¹*(1-2*(Real.log (Real.log n)/Real.log n)) = _
  rw [one_div (K*_), Real.log_inv, Real.log_mul hK.ne' ht.ne',
    Real.log_rpow (div_pos (sq_pos_of_pos hln) hn₀),
    Real.log_div (pow_ne_zero 2 hln.ne') hn₀.ne',Real.log_pow]
  field_simp
  ring

/-- An arbitrary measurement sequence may oscillate and may vanish. The second
factor of log(n) in the attainable precision comes from the reciprocal logarithm
in the subcritical instance noise contribution. -/
theorem exponential_instance_rough_precision {ν : ℝ} (hν : 1 < ν) (_h₂ : ν < 2) (c : ℕ → ℝ≥0)
    (hc : ∀ᶠ n in atTop, (c n : ℝ) ≤ 1) :
    ((fun n => (c n:ℝ)^ν/(1+Real.log (1/(c n:ℝ)))) =O[atTop] (fun n:ℕ => Real.log n/n)) ↔
      (fun n => (c n:ℝ)) =O[atTop] (fun n:ℕ => ((Real.log n)^2/n)^ν⁻¹) := by
  have hν₀ := zero_lt_one.trans hν
  let t (n : ℕ) := ((Real.log n)^2/n)^ν⁻¹
  let D (x : ℝ) := 1+Real.log (1/x)
  have hDpos {x : ℝ} (hx : 0<x) (h1 : x≤1) : 0<D x := by
    dsimp [D]
    linarith [Real.log_nonneg ((one_le_div hx).mpr h1)]
  have hDanti {x y : ℝ} (hx : 0<x) (hxy : x≤y) : D y ≤ D x := by
    dsimp [D]
    simp only [one_div,Real.log_inv,add_le_add_iff_left,neg_le_neg_iff]
    exact Real.log_le_log hx hxy
  have hnorm (x : ℝ) (hx : 0 ≤ x) (hDx : 0 ≤ D x) : ‖x^ν/D x‖ = x^ν/D x :=
    Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hx ν) hDx)
  constructor
  · intro h
    obtain ⟨K,hK,hb⟩ := h.exists_pos
    let M := max 1 ((K*(ν⁻¹+1))^ν⁻¹)
    refine isBigO_iff.mpr ⟨M,?_⟩
    have hd := (rough_precision_denominator_limit (ν:=ν) (K:=1) zero_lt_one).eventually_le_const
      (show ν⁻¹<ν⁻¹+1 by linarith)
    filter_upwards [hc, hb.bound,hd,eventually_gt_atTop (1:ℕ)] with n hc1 hnB hd' hn
    have hn' : (1:ℝ)<n := by exact_mod_cast hn
    have hln := Real.log_pos hn'
    have hn₀ := zero_lt_one.trans hn'
    have hbase := div_pos (sq_pos_of_pos hln) hn₀
    have ht : 0<t n := Real.rpow_pos_of_pos hbase _
    change ‖(c n:ℝ)‖ ≤ M*‖t n‖
    have hcnorm : ‖(c n:ℝ)‖ = (c n:ℝ) := Real.norm_of_nonneg (c n).val_nonneg
    rw [hcnorm,Real.norm_of_nonneg ht.le]
    by_cases hct : (c n:ℝ) ≤ t n
    · exact hct.trans (le_mul_of_one_le_left ht.le (le_max_left ..))
    have hcp := ht.trans (lt_of_not_ge hct)
    have hdpos := hDpos hcp hc1
    have hden : D (t n) ≤ (ν⁻¹+1)*Real.log n :=
      (div_le_iff₀ hln).mp (by simpa only [one_mul,t,D] using hd')
    change ‖(c n:ℝ)^ν/D (c n)‖ ≤ K*‖Real.log n/n‖ at hnB
    rw [hnorm (c n) (c n).val_nonneg hdpos.le,
      Real.norm_of_nonneg (div_pos hln hn₀).le] at hnB
    have hpow : (c n:ℝ)^ν ≤ (K*(ν⁻¹+1))*((Real.log n)^2/n) := calc
      _ ≤ (K*(Real.log n/n))*D (c n) := (div_le_iff₀ hdpos).mp hnB
      _ ≤ (K*(Real.log n/n))*((ν⁻¹+1)*Real.log n) :=
        mul_le_mul_of_nonneg_left ((hDanti ht (le_of_not_ge hct)).trans hden) (by positivity)
      _ = _ := by ring
    have hout := Real.rpow_le_rpow (Real.rpow_nonneg (c n).val_nonneg _) hpow (inv_pos.mpr hν₀).le
    rw [Real.rpow_rpow_inv (c n).val_nonneg hν₀.ne',
      Real.mul_rpow (mul_nonneg hK.le (by positivity)) hbase.le] at hout
    exact hout.trans (mul_le_mul_of_nonneg_right (le_max_right ..) ht.le)
  · intro h
    obtain ⟨K,hK,hb⟩ := h.exists_pos
    let a := ν⁻¹/2
    have ha : 0<a := half_pos (inv_pos.mpr hν₀)
    refine isBigO_iff.mpr ⟨K^ν/a,?_⟩
    have hd := (rough_precision_denominator_limit (ν:=ν) hK).eventually_const_le
      (show a<ν⁻¹ from half_lt_self (inv_pos.mpr hν₀))
    filter_upwards [hc,hb.bound,hd,eventually_gt_atTop (1:ℕ)] with n hc1 hnB hd' hn
    have hn' : (1:ℝ)<n := by exact_mod_cast hn
    have hln := Real.log_pos hn'
    have hn₀ := zero_lt_one.trans hn'
    have hbase := div_pos (sq_pos_of_pos hln) hn₀
    have ht : 0<t n := Real.rpow_pos_of_pos hbase _
    change ‖(c n:ℝ)‖ ≤ K*‖t n‖ at hnB
    have hcnorm : ‖(c n:ℝ)‖ = (c n:ℝ) := Real.norm_of_nonneg (c n).val_nonneg
    rw [hcnorm,Real.norm_of_nonneg ht.le] at hnB
    change ‖(c n:ℝ)^ν/D (c n)‖ ≤ (K^ν/a)*‖Real.log n/n‖
    rw [Real.norm_of_nonneg (div_pos hln hn₀).le]
    rcases (c n).val_nonneg.eq_or_lt with hz | hcp
    · have hzero : (c n:ℝ) = 0 := hz.symm
      rw [hzero,Real.zero_rpow hν₀.ne', zero_div,norm_zero]
      positivity
    have hdpos := hDpos hcp hc1
    have hden : a*Real.log n ≤ D (c n) :=
      ((le_div_iff₀ hln).mp hd').trans (hDanti hcp hnB)
    have hpow := Real.rpow_le_rpow (c n).val_nonneg hnB hν₀.le
    rw [Real.mul_rpow hK.le ht.le, show (t n)^ν =
      (Real.log n)^2/n from Real.rpow_inv_rpow hbase.le hν₀.ne'] at hpow
    rw [hnorm (c n) (c n).val_nonneg hdpos.le]
    calc _ ≤ (K^ν*((Real.log n)^2/n))/(a*Real.log n) :=
           div_le_div₀ (by positivity) hpow (mul_pos ha hln) hden
         _ = _ := by field_simp

end Papers.arxiv_2612_42617
