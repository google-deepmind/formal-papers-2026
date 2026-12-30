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

/-! # Measurement precision at critical exponential instance smoothness -/

@[expose] public section

open Filter Asymptotics
open scoped NNReal Topology

namespace Papers.arxiv_2612_42617

/-- The log–log correction to the fixed-instance noise profile costs a square
root of log log n in the permissible measurement variance. The equivalence
allows arbitrary oscillations, including zero terms. -/
theorem exponential_instance_critical_precision (c : ℕ → ℝ≥0)
    (hc : ∀ᶠ n in atTop, (c n : ℝ) ≤ 1) :
    (fun n => (c n:ℝ)^2 * Real.log (Real.exp 1+1+Real.log (1/(c n:ℝ)))) =O[atTop]
        (fun n : ℕ => Real.log n/n) ↔
      (fun n => (c n:ℝ)) =O[atTop]
        (fun n : ℕ => Real.sqrt (Real.log n/(n*Real.log (Real.log n)))) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hx : ∀ᶠ n : ℕ in atTop, 1/(n:ℝ) ≤ Real.log n/n ∧ Real.log n/n ≤ Real.log n/n := by
    filter_upwards [hl.eventually_ge_atTop 1] with n hn
    exact ⟨div_le_div_of_nonneg_right hn (Nat.cast_nonneg _),le_rfl⟩
  simpa only [div_div] using logLog_instance_precision _ (D:=Real.exp 1+1) (by linarith)
    le_rfl hx c hc

end Papers.arxiv_2612_42617
