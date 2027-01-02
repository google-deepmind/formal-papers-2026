/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.RidgeMatrixBounds
import Mathlib.Tactic

/-! # Trace bound for the inverse of a positive Schur matrix -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- If a two-dimensional Schur matrix is bounded below by rI, each eigenvalue
of its inverse is at most 1/r. Summing gives the trace bound. -/
theorem two_trace_inv_le_of_scalar_lower {A : Two} {r : ℝ}
    (hr : 0 < r) (hA : r • (1 : Two) ≤ A) : (A⁻¹).trace ≤ 2/r := by
  obtain ⟨hpos,hn⟩ := posDef_and_inverse_norm_of_lower_bound A hr hA
  let h := hpos.inv.isHermitian
  have he (i : Fin 2) : h.eigenvalues i ≤ 1/r :=
    (Real.le_norm_self _).trans ((spectrum.norm_le_norm_of_mem (h.eigenvalues_mem_spectrum_real i)).trans hn)
  rw [h.trace_eq_sum_eigenvalues, Fin.sum_univ_two]
  calc
    h.eigenvalues 0 + h.eigenvalues 1 ≤ 1/r + 1/r := add_le_add (he 0) (he 1)
    _ = 2/r := by ring

end Papers.arxiv_2612_50207.SphericalDesign
