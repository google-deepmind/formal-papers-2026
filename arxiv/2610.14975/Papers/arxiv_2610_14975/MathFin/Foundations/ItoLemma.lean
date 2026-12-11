module

/- Source paper attribution (adapted work):
   Adapted from Qi Lü and Yu Wang, "A Unified Kalman-Type Classification of
   Controllability for Linear Stochastic Systems", arXiv:2610.14975v2,
   https://arxiv.org/abs/2610.14975v2. Copyright (c) 2026 Qi Lü and Yu Wang.
   The paper is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
   and is provided without warranties (https://creativecommons.org/licenses/by/4.0/legalcode).
   Adaptation: mathematical statements and proofs expressed in Lean 4 with AI assistance.
   See README.md for software provenance and scope.
-/

/-
Copyright (c) 2026 Yu Wang and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Papers.arxiv_2610_14975

open Papers.arxiv_2610_14975

/-! # Scalar drift under Itô's change of variables -/

public section

namespace MathFin

/-- Drift for a scalar observable with first and second derivatives at the current state. -/
@[expose] noncomputable def itoDrift (f' f'' μ_X σ_X : ℝ) : ℝ :=
  μ_X * f' + (1 / 2) * σ_X ^ 2 * f''

/-- The identity observable keeps the drift coefficient. -/
lemma itoDrift_id (μ_X σ_X : ℝ) :
    itoDrift 1 0 μ_X σ_X = μ_X := by
  simp [itoDrift]

/-- The logarithmic drift at a nonzero state under multiplicative drift and noise. -/
theorem itoDrift_log_gbm (μ σ S : ℝ) (hS : S ≠ 0) :
    itoDrift (1 / S) (-1 / S ^ 2) (μ * S) (σ * S) = μ - σ ^ 2 / 2 := by
  unfold itoDrift
  field_simp [hS]
  ring

/-- Multiplication by the logarithmic derivative cancels the state in the noise coefficient. -/
lemma gbm_log_volatility (σ S : ℝ) (hS : S ≠ 0) :
    σ * S * (1 / S) = σ := by
  simp [hS]

end MathFin
end
end Papers.arxiv_2610_14975
