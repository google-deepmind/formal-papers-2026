/-
Copyright (c) 2026 Luís Daniel Abreu, Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Shared real-variable helpers

Small facts used in several modules: `x^{3/2} = x √x` and the limits `log d / d² → 0`,
`1 / d² → 0` along the naturals.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07802

open Filter Topology

/-- `x^{3/2} = x √x` for `x ≥ 0`. -/
theorem rpow_three_halves {x : ℝ} (hx : 0 ≤ x) : x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add' hx (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- `log d / d² → 0`. -/
theorem tendsto_log_div_sq :
    Tendsto (fun d : ℕ ↦ Real.log d / (d : ℝ) ^ 2) atTop (𝓝 0) := by
  have := (isLittleO_log_rpow_atTop (r := 2) (by norm_num)).tendsto_div_nhds_zero
  refine (this.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards with d
  simp [Function.comp]

/-- `1 / d² → 0`. -/
theorem tendsto_inv_sq :
    Tendsto (fun d : ℕ ↦ 1 / (d : ℝ) ^ 2) atTop (𝓝 0) := by
  have := tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine this.congr fun d ↦ ?_
  simp [Function.comp]

end Papers.arxiv_2609_07802
