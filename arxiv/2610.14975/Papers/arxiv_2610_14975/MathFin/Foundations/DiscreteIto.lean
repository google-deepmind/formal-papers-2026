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


public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Papers.arxiv_2610_14975

open Papers.arxiv_2610_14975

/-! # Second-order increments along a finite path -/

public section

namespace MathFin

/-- The residual after subtracting the linear and quadratic increments at the left endpoint. -/
@[expose] noncomputable def discreteTaylorRemainder
    (f f' f'' : ℝ → ℝ) (Xk Xkp1 : ℝ) : ℝ :=
  f Xkp1 - f Xk - f' Xk * (Xkp1 - Xk) - (1 / 2) * (f'' Xk * (Xkp1 - Xk) ^ 2)

/-- Summing the increments and their residuals gives the change between endpoints. -/
theorem discrete_ito_formula
    (N : ℕ) (X : ℕ → ℝ) (f f' f'' : ℝ → ℝ) :
    f (X N) - f (X 0) =
      (∑ k ∈ Finset.range N, f' (X k) * (X (k + 1) - X k)) +
      (1 / 2) *
        (∑ k ∈ Finset.range N, f'' (X k) * (X (k + 1) - X k) ^ 2) +
      ∑ k ∈ Finset.range N,
        discreteTaylorRemainder f f' f'' (X k) (X (k + 1)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    simp only [discreteTaylorRemainder] at ih ⊢
    linear_combination ih

end MathFin
end
end Papers.arxiv_2610_14975
