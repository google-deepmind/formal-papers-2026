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

public import Papers.arxiv_2612_42617.LogLogInstancePrecision

/-! # The Gaussian-decay measurement threshold at critical smoothness -/

@[expose] public section

open Filter Asymptotics
open scoped NNReal Topology

namespace Papers.arxiv_2612_42617

/-- Both implications hold even for oscillatory variances with zero entries. -/
theorem gaussianDecay_instance_critical_precision (c : ℕ → ℝ≥0)
    (hc : ∀ᶠ n in atTop, (c n : ℝ) ≤ 1) :
    (fun n => (c n:ℝ)^2 * Real.log (Real.exp 1 + Real.log (1/(c n:ℝ)))) =O[atTop]
        (fun n : ℕ => Real.sqrt (Real.log n)/n) ↔
      (fun n => (c n:ℝ)) =O[atTop]
        (fun n : ℕ => (Real.log n)^((1:ℝ)/4)/Real.sqrt (n*Real.log (Real.log n))) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hx : ∀ᶠ n : ℕ in atTop, 1/(n:ℝ) ≤ Real.sqrt (Real.log n)/n ∧
      Real.sqrt (Real.log n)/n ≤ Real.log n/n := by
    filter_upwards [hl.eventually_ge_atTop 1] with n hn
    change 1 ≤ Real.log (n:ℝ) at hn
    have h₁ := Real.one_le_sqrt.mpr hn
    exact ⟨div_le_div_of_nonneg_right h₁ (Nat.cast_nonneg _),
      div_le_div_of_nonneg_right (by
        nlinarith [Real.sq_sqrt (Real.log_natCast_nonneg n), mul_le_mul_of_nonneg_right h₁
          (Real.sqrt_nonneg (Real.log n))]) (Nat.cast_nonneg _)⟩
  have he (n : ℕ) : Real.sqrt ((Real.sqrt (Real.log n)/n)/Real.log (Real.log n)) =
      (Real.log n)^((1:ℝ)/4)/Real.sqrt (n*Real.log (Real.log n)) := by
    rw [div_div,Real.sqrt_div (Real.sqrt_nonneg _),Real.sqrt_eq_rpow (Real.sqrt _),
      Real.sqrt_eq_rpow (Real.log n),← Real.rpow_mul (Real.log_natCast_nonneg n)]
    norm_num
  simpa only [he] using logLog_instance_precision _ le_rfl (D:=Real.exp 1)
    (by linarith) hx c hc
end Papers.arxiv_2612_42617
