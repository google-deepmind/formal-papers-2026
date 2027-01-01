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

public import Papers.HeineShephard.Approximation.Syntax

/-!
# Numerators and denominators of the sparse terms

The bounds use a representative of the rational coefficient. Passing to
lowest terms can only decrease the numerator and denominator in magnitude.
-/

@[expose] public section

namespace Papers.HeineShephard.Approximation.Program

variable {B : ℕ}

/-- A representation with bounded integer numerator and positive denominator. -/
def Small (B : ℕ) (q : ℚ) : Prop :=
  ∃ (m : ℤ) (r : ℕ), m.natAbs ≤ B ∧ 0 < r ∧ r ≤ B ∧ q = (m : ℚ) / r

theorem Small.neg {q : ℚ} (h : Small B q) : Small B (-q) := by
  obtain ⟨m, r, hm, hr, hu, rfl⟩ := h
  exact ⟨-m, r, by simpa using hm, hr, hu, by simp [neg_div]⟩

theorem small_nat (hB : 1 ≤ B) {u : ℕ} (h : u ≤ B) : Small B (u : ℚ) :=
  ⟨u, 1, by simpa using h, by decide, hB, by simp⟩

end Papers.HeineShephard.Approximation.Program
