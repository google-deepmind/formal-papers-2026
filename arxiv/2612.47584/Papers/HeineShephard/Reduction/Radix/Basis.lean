/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Reduction.BinaryMoments

/-! # The change of basis for bivariate quadratics in §6.3 -/

@[expose] public section

namespace Papers.HeineShephard.Arithmetic.Binary

open Matrix

/-- Each polynomial in 1, X, Y, X², Y², XY has a unique expansion in the six
coordinates of p. -/
theorem quadratic_basis (a : Column) : ∃! c : Column, ∀ x y : ℚ,
    c ⬝ᵥ p x y = a 0 + a 1 * x + a 2 * y + a 3 * x^2 + a 4 * y^2 + a 5 * x * y := by
  refine ⟨![a 0 - a 5 / 4, a 1, a 2, a 3 + a 5 / 2, a 4 + a 5 / 2, -a 5 / 4], ?_, ?_⟩
  · intro x y
    simp [p, dotProduct, Fin.sum_univ_succ]
    ring
  · intro c hc
    have h₀ := hc 0 0
    have h₁ := hc 1 0
    have h₂ := hc 0 1
    have h₃ := hc (-1) 0
    have h₄ := hc 0 (-1)
    have h₅ := hc 1 1
    norm_num [p, dotProduct, Fin.sum_univ_succ] at h₀ h₁ h₂ h₃ h₄ h₅
    ext i
    fin_cases i <;> simp <;> linarith

end Papers.HeineShephard.Arithmetic.Binary
