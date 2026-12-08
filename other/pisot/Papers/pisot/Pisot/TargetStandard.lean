/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.Target
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

public section

/-! # Equivalence with the usual conjugate-modulus hypothesis -/

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

/-- A rational irreducible characteristic polynomial of a native incidence
matrix has no zero root since its degree is the alphabet size, at least two. -/
theorem charpoly_complex_zero_ne_zero [Nat.AtLeastTwo AlphabetSize.card]
    (σ : Substitution) (h : Irreducible (rationalCharpoly σ)) :
    (rationalCharpoly σ).eval₂ (algebraMap ℚ ℂ) 0 ≠ 0 := by
  intro hz
  have hdeg : (rationalCharpoly σ).natDegree ≠ 1 := by
    rw [rationalCharpoly, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    exact Nat.AtLeastTwo.ne_one
  apply h.not_isRoot_of_natDegree_ne_one hdeg (x := 0)
  rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero]
  rw [Polynomial.eval₂_at_zero] at hz
  exact (algebraMap ℚ ℂ).injective (hz.trans (map_zero _).symm)

/-- The native hypothesis only constrains other conjugates to have modulus
strictly smaller than one. It requires no determinant or unit hypothesis. -/
theorem isIrreduciblePisot_iff_standard (σ : Substitution) (β : ℝ) :
    IsIrreduciblePisot σ β ↔ Irreducible (rationalCharpoly σ) ∧ 1 < β ∧
      (rationalCharpoly σ).eval₂ (algebraMap ℚ ℂ) (β : ℂ) = 0 ∧
      ∀ z : ℂ, (rationalCharpoly σ).eval₂ (algebraMap ℚ ℂ) z = 0 → z ≠ (β : ℂ) → ‖z‖ < 1 := by
  constructor
  · rintro ⟨h,hβ,hr,hc⟩
    exact ⟨h,hβ,hr,fun z hz hne ↦ (hc z hz hne).2⟩
  · rintro ⟨h,hβ,hr,hc⟩
    refine ⟨h,hβ,hr,fun z hz hne ↦ ⟨norm_pos_iff.mpr ?_,hc z hz hne⟩⟩
    rintro rfl
    by_cases hone : AlphabetSize.card = 1
    · let p := (rationalCharpoly σ).map (algebraMap ℚ ℂ)
      have hdeg : p.natDegree = 1 := by
        simp only [p, Polynomial.natDegree_map, rationalCharpoly, Matrix.charpoly_natDegree_eq_dim,
          Fintype.card_fin, hone]
      have hzero : p.IsRoot 0 := by
        simpa only [p, Polynomial.IsRoot.def, Polynomial.eval_map] using hz
      have hroot : p.IsRoot (β : ℂ) := by
        simpa only [p, Polynomial.IsRoot.def, Polynomial.eval_map] using hr
      exact hne (Polynomial.subsingleton_isRoot_of_natDegree_eq_one hdeg hzero hroot)
    · let _ : Nat.AtLeastTwo AlphabetSize.card := ⟨by
        change 2 ≤ alphabetCard
        have hp : 0 < alphabetCard := AlphabetSize.pos
        have hne : alphabetCard ≠ 1 := hone
        omega⟩
      exact charpoly_complex_zero_ne_zero σ h hz

end Papers.pisot.Pisot.Native
