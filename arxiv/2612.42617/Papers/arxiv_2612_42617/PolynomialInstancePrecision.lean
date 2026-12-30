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

public import Papers.arxiv_2612_42617.PolynomialInstanceProfile
public import Papers.arxiv_2612_42617.PolynomialMinimaxPrecision

/-! # Measurement precision for the critical polynomial instance -/

@[expose] public section

open Filter Asymptotics
open scoped NNReal Topology

namespace Papers.arxiv_2612_42617

private theorem negative_half_sq {n α : ℝ} (hn : 0 ≤ n) :
    (n^(-(α/2)))^2 = n^(-α) := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn]
  congr 1
  norm_num

/-- At the critical fixed-instance smoothness, preserving the polynomial clean
rate requires a square root logarithm in the denominator of the measurement
variance. Zeros and arbitrary oscillations in the sequence are allowed. -/
theorem polynomial_instance_critical_precision {α : ℝ} (hα : 0 < α) (c : ℕ → ℝ≥0)
    (hc : ∀ᶠ n in atTop, (c n : ℝ) ≤ 1) :
    (fun n => polynomialInstanceNoiseProfile 2 (c n)) =O[atTop]
      (fun n : ℕ => (n:ℝ)^(-α)) ↔
    (fun n => (c n:ℝ)) =O[atTop]
      (fun n : ℕ => (n:ℝ)^(-(α/2))/Real.sqrt (Real.log n)) := by
  have hnPos : ∀ᶠ n : ℕ in atTop, (0:ℝ) < n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact_mod_cast hn
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  constructor
  · intro h
    obtain ⟨K,hK,hbound⟩ := h.exists_pos
    have hy := ((tendsto_rpow_neg_atTop (by positivity : 0 < α/2)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_le_const (one_div_pos.mpr hK)
    refine isBigO_iff.mpr ⟨Real.sqrt (4*K/α), ?_⟩
    filter_upwards [hc,hnPos,hlog,hbound.bound,hy] with n hcn hn hl hh hsmall
    let y := (n:ℝ)^(-(α/2))
    let w := (n:ℝ)^(-((α/2)/2))
    have hypos : 0 < y := Real.rpow_pos_of_pos hn _
    have hwpos : 0 < w := Real.rpow_pos_of_pos hn _
    have hY : y^2=(n:ℝ)^(-α) := negative_half_sq hn.le
    have hW : w^2=y := negative_half_sq hn.le
    have hsl := Real.sqrt_pos.mpr (zero_lt_one.trans_le hl)
    have hSQ := Real.sq_sqrt (zero_le_one.trans hl)
    have hz := polynomialInstanceNoiseProfile_bounds (ν:=2) (by norm_num) (c n).val_nonneg hcn
    rw [Real.rpow_two] at hz
    have hQ := (sq_nonneg _).trans hz.1
    have hN : ‖polynomialInstanceNoiseProfile 2 (c n)‖=polynomialInstanceNoiseProfile 2 (c n) :=
      Real.norm_of_nonneg hQ
    have hR : ‖(n:ℝ)^(-α)‖=(n:ℝ)^(-α) := Real.norm_of_nonneg (Real.rpow_nonneg hn.le _)
    have hcnorm : ‖(c n:ℝ)‖=(c n:ℝ) := Real.norm_of_nonneg (c n).val_nonneg
    change ‖polynomialInstanceNoiseProfile 2 (c n)‖ ≤ K*‖(n:ℝ)^(-α)‖ at hh
    rw [hN,hR,← hY] at hh
    change ‖(c n:ℝ)‖ ≤ Real.sqrt (4*K/α)*‖y/Real.sqrt (Real.log n)‖
    rw [hcnorm, Real.norm_of_nonneg (div_nonneg hypos.le hsl.le), ← mul_div_assoc, le_div_iff₀ hsl]
    rcases (c n).val_nonneg.eq_or_lt with hz0 | hcp
    · have hcz : (c n:ℝ) = 0 := hz0.symm
      rw [hcz,zero_mul]; positivity
    have hky := (le_div_iff₀ hK).mp (show y ≤ 1/K from hsmall)
    have hcw : (c n:ℝ) ≤ w := by
      apply (sq_le_sq₀ (c n).val_nonneg hwpos.le).mp
      calc (c n:ℝ)^2 ≤ K*y^2 := hz.1.trans hh
           _ ≤ y := by nlinarith only [mul_le_mul_of_nonneg_right hky hypos.le]
           _ = w^2 := hW.symm
    have hlow := Real.log_le_log hcp hcw
    change Real.log (c n) ≤ Real.log ((n:ℝ)^(-((α/2)/2))) at hlow
    rw [Real.log_rpow hn] at hlow
    have hlg : (α/4)*Real.log n ≤ Real.log (1/(c n:ℝ)) := by
      rw [one_div,Real.log_inv]
      linarith
    have hprod := mul_le_mul_of_nonneg_left hlg (sq_nonneg (c n:ℝ))
    simp only [polynomialInstanceNoiseProfile,lt_irrefl,ite_false,ite_true] at hh
    have hs : (c n:ℝ)^2*Real.log n ≤ (4*K/α)*y^2 := by
      have haux : α*((c n:ℝ)^2*Real.log n) ≤ 4*(K*y^2) := by
        nlinarith only [hh,hprod,sq_nonneg (c n:ℝ)]
      rw [div_mul_eq_mul_div, le_div_iff₀ hα]
      linarith only [haux]
    apply (sq_le_sq₀ (mul_nonneg (c n).val_nonneg hsl.le)
      (mul_nonneg (Real.sqrt_nonneg _) hypos.le)).mp
    rw [mul_pow,mul_pow,hSQ, Real.sq_sqrt (by positivity : 0 ≤ 4*K/α)]
    exact hs
  · intro h
    obtain ⟨K,hK,hbound⟩ := h.exists_pos
    let M := max 1 ((1+α)*K^2)
    refine isBigO_iff.mpr ⟨M,?_⟩
    filter_upwards [hc,hnPos,hlog,hbound.bound] with n hcn hn hl hh
    let y := (n:ℝ)^(-(α/2))
    have hypos : 0 < y := Real.rpow_pos_of_pos hn _
    have hY : y^2=(n:ℝ)^(-α) := negative_half_sq hn.le
    have hsl := Real.sqrt_pos.mpr (zero_lt_one.trans_le hl)
    have hSQ := Real.sq_sqrt (zero_le_one.trans hl)
    have hz := polynomialInstanceNoiseProfile_bounds (ν:=2) (by norm_num) (c n).val_nonneg hcn
    have hQ := (Real.rpow_nonneg (c n).val_nonneg _).trans hz.1
    have hN : ‖polynomialInstanceNoiseProfile 2 (c n)‖=polynomialInstanceNoiseProfile 2 (c n) :=
      Real.norm_of_nonneg hQ
    have hR : ‖(n:ℝ)^(-α)‖=(n:ℝ)^(-α) := Real.norm_of_nonneg (Real.rpow_nonneg hn.le _)
    have hcnorm : ‖(c n:ℝ)‖=(c n:ℝ) := Real.norm_of_nonneg (c n).val_nonneg
    change ‖(c n:ℝ)‖ ≤ K*‖y/Real.sqrt (Real.log n)‖ at hh
    rw [hcnorm, Real.norm_of_nonneg (div_nonneg hypos.le hsl.le), ← mul_div_assoc] at hh
    change ‖polynomialInstanceNoiseProfile 2 (c n)‖ ≤ M*‖(n:ℝ)^(-α)‖
    rw [hN,hR,← hY]
    by_cases hsmall : (c n:ℝ) ≤ y^2
    · exact hz.2.trans (hsmall.trans (le_mul_of_one_le_left (sq_nonneg y) (le_max_left ..)))
    have hcp : 0 < (c n:ℝ) := (sq_pos_of_pos hypos).trans (lt_of_not_ge hsmall)
    have hlow := Real.log_le_log (Real.rpow_pos_of_pos hn (-α))
      (show (n:ℝ)^(-α) ≤ (c n:ℝ) by rw [← hY]; exact le_of_not_ge hsmall)
    rw [Real.log_rpow hn] at hlow
    have hlg : 1+Real.log (1/(c n:ℝ)) ≤ (1+α)*Real.log n := by
      rw [one_div,Real.log_inv]
      linarith
    have hs := pow_le_pow_left₀ (mul_nonneg (c n).val_nonneg hsl.le) ((le_div_iff₀ hsl).mp hh) 2
    rw [mul_pow,mul_pow,hSQ] at hs
    calc polynomialInstanceNoiseProfile 2 (c n) = (c n:ℝ)^2*(1+Real.log (1/(c n:ℝ))) := by
           simp [polynomialInstanceNoiseProfile]
         _ ≤ (c n:ℝ)^2*((1+α)*Real.log n) := mul_le_mul_of_nonneg_left hlg (sq_nonneg _)
         _ = (1+α)*((c n:ℝ)^2*Real.log n) := by ring
         _ ≤ (1+α)*(K^2*y^2) := mul_le_mul_of_nonneg_left hs (by positivity)
         _ ≤ M*y^2 := by
           rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)

end Papers.arxiv_2612_42617
