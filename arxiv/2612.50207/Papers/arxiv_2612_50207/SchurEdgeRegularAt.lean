/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FiniteSchurFirstPole
public import Papers.arxiv_2612_50207.FiniteShiftedEdgeDerivative

/-! # Regularity bounds for the finite conditional edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Set

/-- Bounds at level `t` with common lower and upper constants. The curvature is
the second derivative in the Schur coordinate `u`; the slope is the total derivative
of the shifted edge in `t`. The last inequality uses the Fan–Johnstone normalization. -/
def SchurEdgeRegularAt {n : ℕ} (p : ℕ) (x : ℝ) (h : Fin n → ℝ)
    (lower upper t : ℝ) : Prop :=
  let u := finiteSchurCriticalPoint p h t
  let γ := (p : ℝ)/n
  let r := finiteSchurWeights h t
  t ∈ Ioo 0 (Real.sqrt (⨆ j, h j)) ∧
    u ∈ Icc lower upper ∧ lower ≤ finiteSchurFirstPole h t - u ∧
    -deriv (deriv (finiteEdgeMap γ r)) u ∈ Icc lower upper ∧
    deriv (finiteShiftedEdge p x h) t ∈ Icc lower upper ∧
    ∀ j, lower ≤ 1+u*r j ∧
      (r j ≠ 0 → lower ≤ |u+1/r j| ∧ lower ≤ |u/γ+1/(γ*r j)|)

end Papers.arxiv_2612_50207
