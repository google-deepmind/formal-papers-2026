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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# A positive periodic time grid

Section 2.4 of `paper/main.tex` uses the representatives `0, …, N - 1`,
with indices interpreted modulo `N` and `T = N * δt`. The shared interface
allows every `N > 0`; in particular it includes the paper's `N ≥ 2` grids.
-/

public section


namespace Papers.arxiv_2610_02983

/-- A finite nonempty periodic grid with positive time step. -/
structure TimeGrid where
  /-- The positive number of time steps in one period. -/
  steps : ℕ
  steps_pos : 0 < steps
  /-- The positive length of one uniform time step. -/
  dt : ℝ
  dt_pos : 0 < dt

namespace TimeGrid

variable (g : TimeGrid)

instance : NeZero g.steps := ⟨Nat.ne_of_gt g.steps_pos⟩

/-- The representatives of one full period. -/
abbrev Index := Fin g.steps

/-- All states on the grid, without a frequency or spatial restriction. -/
abbrev Sequence (E : Type*) := g.Index → E

/-- The time period `T = N * δt`. -/
@[expose] def period : ℝ := g.steps * g.dt

theorem period_pos : 0 < g.period :=
  mul_pos (Nat.cast_pos.mpr g.steps_pos) g.dt_pos

/-- The equivalent convention `δt = T / N` used in the manuscript. -/
theorem dt_eq_period_div_steps : g.dt = g.period / g.steps := by
  exact (mul_div_cancel_left₀ g.dt (Nat.cast_ne_zero.mpr (NeZero.ne g.steps))).symm

/-- Cyclic successor, including the step from `N - 1` to `0`. -/
@[expose] def next : Equiv.Perm g.Index := finRotate g.steps

/-- Cyclic predecessor, including the step from `0` to `N - 1`. -/
@[expose] def prev : Equiv.Perm g.Index := g.next.symm

theorem next_eq_add_one (i : g.Index) : g.next i = i + 1 :=
  finRotate_apply i

theorem prev_eq_sub_one (i : g.Index) : g.prev i = i - 1 :=
  finRotate_symm_apply i

@[simp] theorem prev_next (i : g.Index) : g.prev (g.next i) = i :=
  g.next.symm_apply_apply i

@[simp] theorem next_prev (i : g.Index) : g.next (g.prev i) = i :=
  g.next.apply_symm_apply i

end TimeGrid
end Papers.arxiv_2610_02983
