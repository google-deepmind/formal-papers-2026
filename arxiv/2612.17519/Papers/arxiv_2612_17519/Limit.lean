/-
Copyright (c) 2026 WEIWENLAN. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WEIWENLAN
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan McCulloch, "An answer regarding the
   sum of inverses of subgroup orders in finite groups", arXiv:2612.17519 (v1),
   https://arxiv.org/abs/2612.17519.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2612_17519.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Proposition 1

The closed expression of Corollary 2 tends to `(m + 1) d / (m (d - 1))` as `t → ∞`. We write it
as `A + B (1/d)^t` (`cor2Expr_eq`, the computation in the paper's proof) and use `(1/d)^t → 0`.
-/

public section

namespace Papers.arxiv_2612_17519

open Filter Topology

/-- The paper's rewriting of the expression of Corollary 2:
`cor2Expr m d t = (m + 1) d / (m (d - 1)) + ((m² - m) d - (m² + 1)) / (m (d - 1)) · (1/d)^t`. -/
theorem cor2Expr_eq {m d : ℕ} (hm : 0 < m) (hd : 1 < d) (t : ℕ) :
    cor2Expr m d t = ((m : ℝ) + 1) * d / ((m : ℝ) * (d - 1)) +
      (((m : ℝ) ^ 2 - m) * d - ((m : ℝ) ^ 2 + 1)) / ((m : ℝ) * (d - 1)) * ((d : ℝ)⁻¹) ^ t := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1 : (d : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr hd.ne')
  rw [cor2Expr, inv_pow, pow_succ]
  field_simp
  ring

/-- **Proposition 1.** For positive integers `m, d` with `d > 1`,
`lim_{t → ∞} (1/(m d^t)) [(m² + 1)(d^{t+1} - 1)/(d - 1) - m(m - 1) d (d^t - 1)/(d - 1)]
  = (m + 1) d / (m (d - 1))`. -/
theorem proposition1 {m d : ℕ} (hm : 0 < m) (hd : 1 < d) :
    Tendsto (fun t ↦ cor2Expr m d t) atTop (𝓝 (((m : ℝ) + 1) * d / ((m : ℝ) * (d - 1)))) := by
  have hd' : (1 : ℝ) < d := Nat.one_lt_cast.mpr hd
  have h0 : Tendsto (fun t : ℕ ↦ ((d : ℝ)⁻¹) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by positivity))
      (inv_lt_one_of_one_lt₀ hd')
  have h1 := (h0.const_mul ((((m : ℝ) ^ 2 - m) * d - ((m : ℝ) ^ 2 + 1)) /
    ((m : ℝ) * (d - 1)))).const_add (((m : ℝ) + 1) * d / ((m : ℝ) * (d - 1)))
  rw [mul_zero, add_zero] at h1
  exact h1.congr fun t ↦ (cor2Expr_eq hm hd t).symm

end Papers.arxiv_2612_17519
