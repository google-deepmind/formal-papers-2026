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

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # The chi-square rate at the covariance cutoff -/

@[expose] public section

open Set

namespace Papers.arxiv_2612_42617

/-- Chernoff exponent for an upward relative deviation of a chi-square statistic. -/
noncomputable def chiDeviationRate (z : ℝ) : ℝ := (z - Real.log (1 + z)) / 2

theorem chiDeviationRate_pos {z : ℝ} (hz : 0 < z) : 0 < chiDeviationRate z := by
  have h := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1+z) (by linarith : 1+z ≠ 1)
  unfold chiDeviationRate
  linarith

theorem chiDeviationRate_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    chiDeviationRate a ≤ chiDeviationRate b := by
  have h₁ : 0 < 1+a := by linarith
  have h₂ : 0 < 1+b := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos h₂ h₁)
  rw [Real.log_div h₂.ne' h₁.ne'] at h
  have hdiv : (1+b)/(1+a) ≤ 1 + (b-a) := by
    apply (div_le_iff₀ h₁).mpr
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hab)]
  unfold chiDeviationRate
  linarith

/-- The rate at the aspect-ratio cutoff pays for a net with nine points per
coordinate, leaving a strict surplus in the exponent. -/
theorem chiDeviationRate_aspect_lower {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    (9/4)*r^2 ≤ chiDeviationRate ((7/8)*(4*r+4*r^2)) := by
  let q (x : ℝ) := 1 + (7/2)*(x+x^2)
  let f (x : ℝ) := (7/2)*x - x^2 - Real.log (q x)
  let f' (x : ℝ) := (7/2) - 2*x - ((7/2)*(1+2*x))/(q x)
  have hq (x : ℝ) (hx : 0 ≤ x) : 0 < q x := by dsimp [q]; positivity
  have hderiv (x : ℝ) (hx : 0 ≤ x) : HasDerivAt f (f' x) x := by
    have d := hasDerivAt_id x
    have d₂ := hasDerivAt_pow 2 x
    have dq := ((d.add d₂).const_mul (7/2 : ℝ)).const_add 1
    have df := (((d.const_mul (7/2 : ℝ)).sub d₂).sub (dq.log (hq x hx).ne'))
    simpa [f, f', q, mul_comm, Pi.sub_def] using df
  have hmono : MonotoneOn f (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun x hx => (hderiv x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (hderiv x (interior_subset hx).1).hasDerivWithinAt) ?_
    intro x hx
    obtain ⟨hx₀,hx₁⟩ := interior_subset hx
    dsimp [f']
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (hq x hx₀)).mpr
    dsimp [q]
    have hs : x^2 ≤ x := by nlinarith [mul_nonneg hx₀ (sub_nonneg.mpr hx₁)]
    have hpoly : 0 ≤ 13/4 + (21/4)*x - 7*x^2 := by linarith
    nlinarith [mul_nonneg hx₀ hpoly]
  have hf := hmono (show (0 : ℝ) ∈ Icc 0 1 by simp) ⟨hr,hr1⟩ hr
  simp only [f, q, zero_pow (by decide : 2 ≠ 0), mul_zero,
    add_zero, sub_zero, Real.log_one] at hf
  unfold chiDeviationRate
  rw [show (7/8)*(4*r+4*r^2) = (7/2)*(r+r^2) by ring]
  linarith

theorem log_nine_le_cutoff_margin : Real.log 9 ≤ 9/4 - 4/1024 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
  simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
  norm_num

theorem log_nine_lt_nine_fourths : Real.log 9 < 9/4 := by
  linarith [log_nine_le_cutoff_margin]
/-- A positive uniform exponent even when the aspect ratio tends to zero. -/
theorem chiDeviationRate_base_lower : 9/16 ≤ chiDeviationRate (21/8) := by
  have hlog : Real.log (1 + 21/8) ≤ 3/2 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).2
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 5)
    simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
    norm_num
  unfold chiDeviationRate
  linarith

end Papers.arxiv_2612_42617
