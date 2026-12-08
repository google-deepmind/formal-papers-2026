/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.Basic

/-!
# Rational and complex root tests for the PaperLib incidence matrix
-/

public section

open Polynomial
open SymbolicDynamics.Substitution

namespace Papers.pisot.Compatibility.Pisot

/-- The real simple Pisot root and the other complex roots satisfy the rational root tests. -/
theorem paperlib_root_data {n : ℕ} (s : Fin n → List (Fin n)) (h : IsIrreduciblePisot s) :
    let p := ((incidenceMatrix s).map (Nat.cast : ℕ → ℚ)).charpoly
    ∃ β : ℝ, Irreducible p ∧ 1 < β ∧ p.eval₂ (algebraMap ℚ ℂ) (β : ℂ) = 0 ∧
      ∀ z : ℂ, p.eval₂ (algebraMap ℚ ℂ) z = 0 → z ≠ (β : ℂ) → ‖z‖ < 1 := by
  obtain ⟨_, hirr, β, hβ, hmult, hother⟩ := h
  let M := incidenceMatrix s
  let Z := M.map (Nat.cast : ℕ → ℤ)
  let Q := M.map (Nat.cast : ℕ → ℚ)
  let R := Z.map (Int.cast : ℤ → ℝ)
  let C := Z.map (Int.cast : ℤ → ℂ)
  have hcq : Q.charpoly.map (algebraMap ℚ ℂ) = C.charpoly := by
    rw [← Matrix.charpoly_map]
    congr 1
  have hcr : C.charpoly = R.charpoly.map (algebraMap ℝ ℂ) := by
    rw [← Matrix.charpoly_map]
    congr 1
  have hroot : R.charpoly.IsRoot β :=
    (rootMultiplicity_pos R.charpoly_monic.ne_zero).mp (by rw [hmult]; exact zero_lt_one)
  have hβc : (β : ℂ) ∈ C.charpoly.roots := by
    rw [mem_roots C.charpoly_monic.ne_zero, hcr, IsRoot.def, eval_map_algebraMap]
    simpa [IsRoot.def.mp hroot] using aeval_algebraMap_apply ℂ β R.charpoly
  have hmem (z : ℂ) :
      Q.charpoly.eval₂ (algebraMap ℚ ℂ) z = 0 ↔ z ∈ C.charpoly.roots := by
    rw [← Polynomial.eval_map, hcq, mem_roots C.charpoly_monic.ne_zero, IsRoot.def]
  exact ⟨β, hirr, hβ, (hmem _).mpr hβc, fun z hz ↦ hother z ((hmem _).mp hz)⟩

/-- On an empty alphabet the rational characteristic polynomial is the unit polynomial. -/
theorem paperlib_empty : PisotSubstitutionConjectureFor (Fin 0) := by
  intro s hs
  have hi := (isIrreduciblePisot_iff.mp hs).2.1
  rw [Matrix.charpoly_isEmpty] at hi
  exact (hi.not_isUnit isUnit_one).elim

end Papers.pisot.Compatibility.Pisot
