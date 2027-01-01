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

public import Papers.HeineShephard.Five.Outer
public import Papers.HeineShephard.Five.RationalVolume
public import Papers.HeineShephard.VolumePolynomial.RationalInterpolation

/-!
# Rationality of the majorants in §5.4

The rounded radii and grid vertices are rational. Interpolating from
volumes at positive integer weights therefore recovers rational
coefficients, even when some dilates are points.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials
open scoped Pointwise

variable {n d s : ℕ}

theorem RationalHull.weighted {K : Fin n → Body d}
    (h : ∀ i, RationalHull (K i : Set (Space d))) (t : Fin n → ℚ) :
    RationalHull (weightedSum K (fun i => (t i : ℝ)) : Set (Space d)) := by
  rw [weightedSum, coe_sum_body]
  exact RationalHull.sum _ _ fun i _ => (h i).smul (t i)

/-- The coefficient map takes tuples of rational polytopes to rational vectors. -/
theorem rational_coefficients {K : Fin n → Body d}
    (h : ∀ i, RationalHull (K i : Set (Space d))) (α : MultiIndex n d) :
    ∃ q : ℚ, coefficientMap K α = q := by
  have he (j : Fin (interpolationSize n d)) :
      ∃ q : ℚ, evaluate (coefficientMap K) (fun i => (interpolationWeight j i : ℝ)) = q := by
    rw [coefficientMap_realizes K _ (fun i => by exact_mod_cast (interpolationWeight_pos j i).le)]
    exact (RationalHull.weighted h (interpolationWeight j)).rational_volume
      (weightedSum K _).nonempty
  choose q hq using he
  refine ⟨∑ j, coefficientExtractionWeight α j * q j, ?_⟩
  rw [coefficient_eq_rational_samples (coefficientMap K) α, Rat.cast_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [hq j, Rat.cast_mul]

theorem GridHull.rational (B : GridHull d s) : RationalHull (B.body : Set (Space d)) := by
  refine ⟨B.val, (finite_grid d s).subset B.property.1, ?_, rfl⟩
  intro x hx
  obtain ⟨z, rfl⟩ := B.property.1 hx
  simpa only [Rat.cast_inv, Rat.cast_natCast] using RationalVector.smul (x := latticePoint z)
    (fun i => ⟨(z i).val, by simp [latticePoint]⟩) (s : ℚ)⁻¹

theorem GridChoice.rational (a : GridChoice n d s) (i : Fin n) :
    RationalHull (a.tuple i : Set (Space d)) := by
  have h := (a i).2.rational.smul ((a i).1.val / (2 * (n : ℚ)))
  push_cast at h
  exact h

/-- All the inequalities cutting out the grid cover have rational coefficients. -/
theorem rational_majorants (g : Coefficients n d) (hg : g ∈ majorants n d s)
    (i : MultiIndex n d) : ∃ q : ℚ, g i = q := by
  obtain ⟨⟨a, rfl⟩, _⟩ := hg
  exact rational_coefficients a.rational i

end Papers.HeineShephard.Comparison

end
