/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SmallestSchurSign
import Mathlib.Tactic

/-! # Bracketing the leading root from inner evaluation points -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix SphericalDesign
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {p q r : ℕ} (n : ℕ) (X : Matrix (Fin r) (Fin p) ℝ) (Y : Matrix (Fin r) (Fin q) ℝ)
local notation "I" => Fin p ⊕ Fin q

/-- The smallest Schur eigenvalue increases at least as fast as the first-view penalty
on positive intervals. This slope is independent of the sample Gram norm. -/
theorem signedSampleSchurMinEigenvalue_increment_lower (hp : 0 < p) (hn : 0 < n)
    (x : ℝ) {y u v : ℝ} (hy : 0 < y) (hu : 0 < u) (huv : u ≤ v) :
    x*(v-u) ≤ signedSampleSchurMinEigenvalue n X Y x y hp v -
      signedSampleSchurMinEigenvalue n X Y x y hp u := by
  let G := (n:ℝ)⁻¹ • (Xᵀ*X)
  have hh : G.IsHermitian := by
    simpa only [G, conjTranspose_eq_transpose_of_trivial] using
      (isHermitian_conjTranspose_mul_self X).smul (show IsSelfAdjoint (n:ℝ)⁻¹ from rfl)
  have hG : G ≤ ‖G‖ • 1 := by
    rw [← Algebra.algebraMap_eq_smul_one]
    apply le_algebraMap_of_spectrum_le (ha := hh)
    intro z hz
    exact (Real.le_norm_self z).trans (spectrum.norm_le_norm_of_mem hz)
  exact (signedSampleSchurEigenvalue_increment_order n X Y x y hn hy hu hG le_rfl huv
    ⟨p-1, by omega⟩).1

/-- Control of the smallest Schur eigenvalue at e ± d gives signs at the outer
endpoints e ± h by the lower slope, and hence a bracket for the leading pencil root. -/
theorem signedSampleSchurMinEigenvalue_bracket_from_inner (hp : 0 < p)
    (dim : 0 < Fintype.card I) (hn : 0 < n) {x y e d h : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hd : 0 ≤ d) (hdh : d ≤ h) (he : 0 < e-h)
    (hlo : signedSampleSchurMinEigenvalue n X Y x y hp (e-d) ≤ x*(h-d))
    (hhi : -(x*(h-d)) ≤ signedSampleSchurMinEigenvalue n X Y x y hp (e+d)) :
    let s := selectedRidgeRoot x y ⟨0,dim⟩ (bulkGram n (fromCols X Y))
    e-h ≤ s ∧ s ≤ e+h := by
  apply signedSampleSchurMinEigenvalue_bracket n X Y hp dim hn hx hy he (by linarith)
  · have hleft := signedSampleSchurMinEigenvalue_increment_lower n X Y hp hn x hy he
        (show e-h ≤ e-d by linarith)
    rw [show e-d-(e-h) = h-d by ring] at hleft
    linarith only [hlo, hleft]
  · have hright := signedSampleSchurMinEigenvalue_increment_lower n X Y hp hn x hy
        (show 0 < e+d by linarith) (show e+d ≤ e+h by linarith)
    rw [show e+h-(e+d) = h-d by ring] at hright
    linarith only [hhi, hright]

end Papers.arxiv_2612_50207
