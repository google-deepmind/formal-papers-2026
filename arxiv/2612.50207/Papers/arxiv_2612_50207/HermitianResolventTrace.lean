/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! # Trace of the resolvent of a Hermitian matrix -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix

/-- At a positive imaginary argument, the ordinary resolvent trace sums the scalar
resolvents of all eigenvalues in an orthonormal eigenbasis, including repetitions. -/
theorem hermitian_resolvent_trace {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {w : ℝ} (hw : 0 < w) :
    ((H - ((w : ℂ) * Complex.I) • 1)⁻¹).trace =
      ∑ j, ((hH.eigenvalues j : ℂ) - (w : ℂ) * Complex.I)⁻¹ := by
  classical
  let z : ℂ := (w : ℂ) * Complex.I
  let v := fun j ↦ (hH.eigenvalues j : ℂ) - z
  let U := Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
  have hv (j) : v j ≠ 0 := by
    intro hz
    have he := congrArg Complex.im (sub_eq_zero.mp hz)
    simp [z, Complex.mul_im] at he
    exact hw.ne' he.symm
  have hd : diagonal v = diagonal (RCLike.ofReal ∘ hH.eigenvalues : d → ℂ) - z • 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [v]
    · simp [v, hij]
  have hshift : H - z • 1 = U (diagonal v) := by
    rw [hd, map_sub, map_smul, map_one]
    exact congrArg (fun M ↦ M - z • 1) hH.spectral_theorem
  have hinv : (H - z • 1)⁻¹ = U (diagonal fun j ↦ (v j)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [hshift, ← map_mul U, diagonal_mul_diagonal]
    simp [hv]
  change ((H - z • 1)⁻¹).trace = ∑ j, (v j)⁻¹
  rw [hinv, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
  simp only [Unitary.coe_star_mul_self, one_mul, trace_diagonal]

end Papers.arxiv_2612_50207
