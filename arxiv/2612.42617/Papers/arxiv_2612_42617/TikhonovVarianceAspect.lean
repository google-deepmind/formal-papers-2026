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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The variance trace bound in proportional dimension -/

public section

namespace Papers.arxiv_2612_42617

/-- Replace the finite sample Gaussian trace denominator by a multiple of
`1 + r/c`. The two aspect-ratio bounds give a common variance constant. -/
theorem tikhonov_variance_aspect_lower {n p : ℕ} {c r v φlo φhi : ℝ}
    (hn : 0 < n) (hc : 0 < c) (hr : 0 < r) (hv : 0 ≤ v)
    (hlo : 0 < φlo) (hp : φlo ≤ (p : ℝ) / n) (hP : (p : ℝ) / n ≤ φhi) :
    v * φlo / (2 + φhi)^2 * (c/(c+r))^2 ≤
      (v/n)*p*(1/(1+((p : ℝ)+1)/n+r/c))^2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by positivity
  have hφ := hlo.trans_le (hp.trans hP)
  have hC : 0 < 2+φhi := by linarith
  have hratio := div_nonneg hr.le hc.le
  have hden : 0 < 1+((p : ℝ)+1)/n+r/c := by positivity
  have hD : 1+((p : ℝ)+1)/n+r/c ≤ (2+φhi)*(1+r/c) := by
    rw [add_div]
    have hinv : 1/(n : ℝ) ≤ 1 := (div_le_one hn₀).mpr hn'
    nlinarith [mul_nonneg hφ.le hratio]
  have hrec : (c/(c+r))/(2+φhi) ≤ 1/(1+((p : ℝ)+1)/n+r/c) := by
    rw [show (c/(c+r))/(2+φhi) = 1/((2+φhi)*(1+r/c)) by field_simp]
    exact one_div_le_one_div_of_le hden hD
  calc
    _ = (v*φlo)*((c/(c+r))/(2+φhi))^2 := by field_simp
    _ ≤ (v*((p : ℝ)/n))*(1/(1+((p : ℝ)+1)/n+r/c))^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp hv)
        (pow_le_pow_left₀ (by positivity) hrec 2) (sq_nonneg _) (by positivity)
    _ = _ := by ring

end Papers.arxiv_2612_42617
