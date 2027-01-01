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

public import Papers.HeineShephard.Five.PlanarApproximation
public import Papers.HeineShephard.Approximation.Endpoints

/-!
# Ordinary coefficients of the cubic family

The indexing agrees with that of the lifted ternary family at lift zero.
Each variable has a pure coefficient of zero and, within the range of
parameters in §5.6, a quadratic coefficient uniformly bounded below.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials VolumePolynomials.SectionFour Approximation

theorem cubic_coefficient (R u b : ℝ) (j : Fin 7) :
    family R u b (HigherLift.termIndex 0 j) = ![u, u, b, b, b * R, b, R + 1] j := by
  classical
  have he : SectionFour.polynomial R u b = ∑ k : Fin 7, MvPolynomial.monomial
      (HigherLift.termExponent 0 k) (![u, u, b, b, b * R, b, R + 1] k) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, HigherLift.termExponent,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Nat.zero_add]
    simp only [← HigherLift.ternaryMonomial, SectionFour.polynomial, pow_zero, pow_one, mul_one,
      map_add, map_one, map_mul]
    ring
  simp only [family, coefficientsOfPolynomial, he, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial, HigherLift.exponent_termIndex,
    (HigherLift.termExponent_injective 0).eq_iff, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem cubic_pure (R u b : ℝ) (i : Fin 3) : family R u b (pureIndex 3 i) = 0 := by
  rw [← pure_value (family R u b) i, evaluate_family]
  fin_cases i <;> simp

theorem cubic_mass (R u b : ℝ) :
    ∑ α, family R u b α = 2 * u + (R + 3) * b + R + 1 := by
  have he := evaluate_family R u b (fun _ => 1)
  simp only [evaluate, one_pow, Finset.prod_const_one, mul_one] at he
  rw [he]
  ring

/-- A small coefficient error forces all three affine dimensions to be at least two. -/
theorem cubic_dimensions {u b : ℝ} (hu : 2 ≤ u) (hb : 1 / 2 ≤ b) {K : Fin 3 → Body 3}
    (hK : ∀ α, |coefficientMap K α - family 2 u b α| < 1 / 2) (i : Fin 3) :
    2 ≤ affineDimension (K i) := by
  have hex : ∃ α, 0 < coefficientMap K α ∧ partialExponent {i} α = 2 := by
    let j : Fin 7 := ![0, 2, 5] i
    refine ⟨HigherLift.termIndex 0 j, ?_, ?_⟩
    · have h := (abs_lt.mp (hK (HigherLift.termIndex 0 j))).1
      rw [cubic_coefficient] at h
      fin_cases i <;> norm_num [j] at h ⊢ <;> linarith
    · fin_cases i <;> simp [partialExponent, j, HigherLift.termExponent]
  obtain ⟨α, hα, he⟩ := hex
  have hr := coefficientMap_realizes K
  have hv : 0 < bodyVolume (∑ i, K i) := by
    rw [← hr.sum_coefficients]
    exact hα.trans_le (Finset.single_le_sum (fun β _ => hr.coefficients_nonnegative β)
      (Finset.mem_univ α))
  obtain ⟨_, _, _, h⟩ := degree_dimension hr hv {i}
  simpa only [he, partialBodySum, Finset.sum_singleton] using h α hα.ne'

end Papers.HeineShephard.Comparison

end
