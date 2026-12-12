/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.SpatialSignOrder

/-! # The maximally mixed density matrix -/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.ConditionalContinuity

open Matrix
open scoped MatrixOrder ComplexOrder

/-- The normalized identity on a finite-dimensional space. -/
@[expose] def uniformMatrix (D : Type*) [Fintype D] [DecidableEq D] : Matrix D D ℂ :=
  (1 / (Fintype.card D : ℂ)) • 1

theorem uniformMatrix_density (D : Type*) [Fintype D] [DecidableEq D] [Nonempty D] :
    (uniformMatrix D).PosSemidef ∧ (uniformMatrix D).trace = 1 := by
  have hd : (Fintype.card D : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨?_, by simp [uniformMatrix, Matrix.trace_smul, Matrix.trace_one, hd]⟩
  have he : uniformMatrix D = (1 / (Fintype.card D : ℝ)) • (1 : Matrix D D ℂ) := by
    ext i j
    simp [uniformMatrix, Matrix.smul_apply, Complex.real_smul]
  rw [he]
  exact Matrix.PosSemidef.one.smul (by positivity : (0 : ℝ) ≤ 1 / (Fintype.card D : ℝ))

end Papers.arxiv_2611_30220.ConditionalContinuity
