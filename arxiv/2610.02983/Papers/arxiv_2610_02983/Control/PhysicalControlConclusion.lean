module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Control.PhysicalEquations

/-! Explicit joint conclusion for the original physical observation and control statements. -/
public noncomputable section

open scoped BigOperators
namespace Papers.arxiv_2610_02983.Physical
variable {X U : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Adjoint observability with a terminal remainder together with forward controls satisfying
both an energy bound and an exponentially small terminal-state bound. -/
@[expose]
def PhysicalObservationControl (g : TimeGrid) (L : Fin g.steps → X →L[ℝ] X)
    (B : U →L[ℝ] X) (C d S : ℝ) : Prop :=
  (∀ p : Fin (g.steps+1) → X, AdjointEquation g.dt L p →
    ‖p 0‖^2 ≤ C*((g.dt*∑ i : Fin g.steps, ‖B.adjoint (p i.castSucc)‖^2)+
      Real.exp (-2*d*S)*‖p (Fin.last g.steps)‖^2)) ∧
  (∀ y0 : X, ∃ u : Fin g.steps → U, ∃ y : Fin (g.steps+1) → X,
    y 0 = y0 ∧ ForwardEquation g.dt L B u y ∧ controlNorm g.dt u ≤ Real.sqrt C*‖y0‖ ∧
      ‖y (Fin.last g.steps)‖ ≤ Real.sqrt C*Real.exp (-d*S)*‖y0‖)

/-- Observability for terminal adjoint data in the filter space together with bounded controls
that cancel the filtered terminal state and bound the remaining error. -/
@[expose]
def PhysicalFilteredObservationControl [FiniteDimensional ℝ X]
    (g : TimeGrid) (L : Fin g.steps → X →L[ℝ] X) (B : U →L[ℝ] X)
    (C0 θ d S : ℝ) (F : Submodule ℝ X) : Prop :=
  (∀ p : Fin (g.steps+1) → X, AdjointEquation g.dt L p → p (Fin.last g.steps) ∈ F →
    ‖p 0‖^2 ≤ 2*C0*(g.dt*∑ i : Fin g.steps, ‖B.adjoint (p i.castSucc)‖^2)) ∧
  (∀ y0 : X, ∃ u : Fin g.steps → U, ∃ y : Fin (g.steps+1) → X,
    y 0 = y0 ∧ ForwardEquation g.dt L B u y ∧ controlNorm g.dt u ≤ Real.sqrt (2*C0)*‖y0‖ ∧
      F.starProjection (y (Fin.last g.steps)) = 0 ∧
      ‖y (Fin.last g.steps)‖ ≤ C0*Real.exp (-(1-θ)*d*S)*‖y0‖)

end Papers.arxiv_2610_02983.Physical
