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

/-! # Measurement precision below the Gaussian-decay instance saturation threshold -/

@[expose] public section

open Filter Asymptotics
open scoped Topology NNReal

namespace Papers.arxiv_2612_42617

/-- At a fixed multiple of the critical variance, the square-root logarithmic
denominator is asymptotic to √(log n/ν). -/
private theorem rough_precision_denominator_limit {ν K : ℝ} (hK : 0 < K) :
    Tendsto (fun n : ℕ => Real.sqrt (1+Real.log (1/(K*(Real.log n/n)^ν⁻¹)))/Real.sqrt (Real.log n))
      atTop (𝓝 (Real.sqrt ν⁻¹)) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hconst : Tendsto (fun n:ℕ => 1/Real.log n) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop hlog
  have hr := exponential_rank_div_log_tendsto (ν:=ν) (η:=1) (C:=1) one_pos hK
  simpa only [div_one,zero_add,← add_div,Real.sqrt_div' _ (Real.log_natCast_nonneg _)] using
    (hconst.add hr).sqrt

/-- An arbitrary measurement sequence may oscillate and may vanish. The second
factor of √(log n) in the attainable precision comes from the reciprocal square-root logarithm
in the subcritical instance noise contribution. -/
theorem gaussianDecay_instance_rough_precision {ν : ℝ} (hν : 1 < ν) (_h₂ : ν < 2) (c : ℕ → ℝ≥0)
    (hc : ∀ᶠ n in atTop, (c n : ℝ) ≤ 1) :
    ((fun n => (c n:ℝ)^ν/Real.sqrt (1+Real.log (1/(c n:ℝ)))) =O[atTop] (fun n:ℕ =>
      Real.sqrt (Real.log n)/n)) ↔
      (fun n => (c n:ℝ)) =O[atTop] (fun n:ℕ => (Real.log n/n)^ν⁻¹) := by
  have hν₀ := zero_lt_one.trans hν
  let t (n : ℕ) := (Real.log n/n)^ν⁻¹
  let D (x : ℝ) := Real.sqrt (1+Real.log (1/x))
  have hDpos {x : ℝ} (hx : 0<x) (h1 : x≤1) : 0<D x := by
    dsimp [D]
    apply Real.sqrt_pos.mpr
    linarith [Real.log_nonneg ((one_le_div hx).mpr h1)]
  have hDanti {x y : ℝ} (hx : 0<x) (hxy : x≤y) : D y ≤ D x := by
    dsimp [D]
    apply Real.sqrt_le_sqrt
    simp only [one_div,Real.log_inv,add_le_add_iff_left,neg_le_neg_iff]
    exact Real.log_le_log hx hxy
  have hnorm (x : ℝ) (hx : 0 ≤ x) (hDx : 0 ≤ D x) : ‖x^ν/D x‖ = x^ν/D x :=
    Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hx ν) hDx)
  constructor
  · intro h
    obtain ⟨K,hK,hb⟩ := h.exists_pos
    let M := max 1 ((K*(Real.sqrt ν⁻¹+1))^ν⁻¹)
    refine isBigO_iff.mpr ⟨M,?_⟩
    have hd := (rough_precision_denominator_limit (ν:=ν) (K:=1) zero_lt_one).eventually_le_const
      (show Real.sqrt ν⁻¹<Real.sqrt ν⁻¹+1 by linarith)
    filter_upwards [hc, hb.bound,hd,eventually_gt_atTop (1:ℕ)] with n hc1 hnB hd' hn
    have hn' : (1:ℝ)<n := by exact_mod_cast hn
    have hln := Real.log_pos hn'
    have hn₀ := zero_lt_one.trans hn'
    have hbase := div_pos hln hn₀
    have ht : 0<t n := Real.rpow_pos_of_pos hbase _
    change ‖(c n:ℝ)‖ ≤ M*‖t n‖
    have hcnorm : ‖(c n:ℝ)‖ = (c n:ℝ) := Real.norm_of_nonneg (c n).val_nonneg
    rw [hcnorm,Real.norm_of_nonneg ht.le]
    by_cases hct : (c n:ℝ) ≤ t n
    · exact hct.trans (le_mul_of_one_le_left ht.le (le_max_left ..))
    have hcp := ht.trans (lt_of_not_ge hct)
    have hdpos := hDpos hcp hc1
    have hden : D (t n) ≤ (Real.sqrt ν⁻¹+1)*Real.sqrt (Real.log n) :=
      (div_le_iff₀ (Real.sqrt_pos.mpr hln)).mp (by simpa only [one_mul,t,D] using hd')
    change ‖(c n:ℝ)^ν/D (c n)‖ ≤ K*‖Real.sqrt (Real.log n)/n‖ at hnB
    rw [hnorm (c n) (c n).val_nonneg hdpos.le,
      Real.norm_of_nonneg (div_pos (Real.sqrt_pos.mpr hln) hn₀).le] at hnB
    have hpow : (c n:ℝ)^ν ≤ (K*(Real.sqrt ν⁻¹+1))*(Real.log n/n) := calc
      _ ≤ (K*(Real.sqrt (Real.log n)/n))*D (c n) := (div_le_iff₀ hdpos).mp hnB
      _ ≤ (K*(Real.sqrt (Real.log n)/n))*((Real.sqrt ν⁻¹+1)*Real.sqrt (Real.log n)) :=
        mul_le_mul_of_nonneg_left ((hDanti ht (le_of_not_ge hct)).trans hden) (by positivity)
      _ = _ := by field_simp; nlinarith only [Real.sq_sqrt hln.le, congrArg (fun x :
        ℝ => K*(Real.sqrt ν⁻¹+1)*x) (Real.sq_sqrt hln.le)]
    have hout := Real.rpow_le_rpow (Real.rpow_nonneg (c n).val_nonneg _) hpow (inv_pos.mpr hν₀).le
    rw [Real.rpow_rpow_inv (c n).val_nonneg hν₀.ne',
      Real.mul_rpow (mul_nonneg hK.le (by positivity)) hbase.le] at hout
    exact hout.trans (mul_le_mul_of_nonneg_right (le_max_right ..) ht.le)
  · intro h
    obtain ⟨K,hK,hb⟩ := h.exists_pos
    let a := Real.sqrt ν⁻¹/2
    have ha : 0<a := half_pos (Real.sqrt_pos.mpr (inv_pos.mpr hν₀))
    refine isBigO_iff.mpr ⟨K^ν/a,?_⟩
    have hd := (rough_precision_denominator_limit (ν:=ν) hK).eventually_const_le
      (show a<Real.sqrt ν⁻¹ from half_lt_self (Real.sqrt_pos.mpr (inv_pos.mpr hν₀)))
    filter_upwards [hc,hb.bound,hd,eventually_gt_atTop (1:ℕ)] with n hc1 hnB hd' hn
    have hn' : (1:ℝ)<n := by exact_mod_cast hn
    have hln := Real.log_pos hn'
    have hn₀ := zero_lt_one.trans hn'
    have hbase := div_pos hln hn₀
    have ht : 0<t n := Real.rpow_pos_of_pos hbase _
    change ‖(c n:ℝ)‖ ≤ K*‖t n‖ at hnB
    have hcnorm : ‖(c n:ℝ)‖ = (c n:ℝ) := Real.norm_of_nonneg (c n).val_nonneg
    rw [hcnorm,Real.norm_of_nonneg ht.le] at hnB
    change ‖(c n:ℝ)^ν/D (c n)‖ ≤ (K^ν/a)*‖Real.sqrt (Real.log n)/n‖
    rw [Real.norm_of_nonneg (div_pos (Real.sqrt_pos.mpr hln) hn₀).le]
    rcases (c n).val_nonneg.eq_or_lt with hz | hcp
    · have hzero : (c n:ℝ) = 0 := hz.symm
      rw [hzero,Real.zero_rpow hν₀.ne', zero_div,norm_zero]
      positivity
    have hdpos := hDpos hcp hc1
    have hden : a*Real.sqrt (Real.log n) ≤ D (c n) :=
      ((le_div_iff₀ (Real.sqrt_pos.mpr hln)).mp hd').trans (hDanti hcp hnB)
    have hpow := Real.rpow_le_rpow (c n).val_nonneg hnB hν₀.le
    rw [Real.mul_rpow hK.le ht.le, show (t n)^ν =
      Real.log n/n from Real.rpow_inv_rpow hbase.le hν₀.ne'] at hpow
    rw [hnorm (c n) (c n).val_nonneg hdpos.le]
    calc _ ≤ (K^ν*(Real.log n/n))/(a*Real.sqrt (Real.log n)) :=
           div_le_div₀ (by positivity) hpow (mul_pos ha (Real.sqrt_pos.mpr hln)) hden
         _ = _ := by field_simp; nlinarith only [Real.sq_sqrt hln.le]

end Papers.arxiv_2612_42617
