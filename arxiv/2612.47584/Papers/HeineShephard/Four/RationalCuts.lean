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

public import Papers.HeineShephard.Four.CutWitness

/-!
# Rational coefficients of the cut examples

Only the squared amplitude enters the areas and the mixed coefficient.
In particular, no rationality assumption on the actual edge lengths
or the common dilation is needed.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials.SectionFour

open MvPolynomial

private theorem dyadic_rational (z : ℤ) :
    dyadic z = ((min ((2 : ℚ)^z) ((2 : ℚ)^(-z)) : ℚ) : ℝ) := by
  simp [dyadic]

private theorem weight_rational {n : ℕ} (i : Offsets n) :
    weight i = (((n : ℚ) - |(offset i : ℚ)| : ℚ) : ℝ) := by simp [weight]

theorem singleSum_rational (n : ℕ) : ∃ t : ℚ, singleSum n = t := by
  simp_rw [singleSum, dyadic_rational]
  simp only [← Rat.cast_sum]
  exact ⟨_, rfl⟩

theorem mergedSum_rational (n : ℕ) : ∃ t : ℚ, mergedSum n = t := by
  simp_rw [mergedSum, dyadic_rational, weight_rational]
  simp only [← Rat.cast_mul, ← Rat.cast_sum]
  exact ⟨_, rfl⟩

theorem family_rational (R u b : ℚ) (i : MultiIndex 3 3) :
    ∃ t : ℚ, family R u b i = t := by
  let p : MvPolynomial (Fin 3) ℚ :=
    C u * X 0 ^ 2 * (X 1 + X 2) +
      C b * (X 1 ^ 2 * (X 0 + X 2) + X 2 ^ 2 * (C R * X 0 + X 1)) +
      C (R + 1) * X 0 * X 1 * X 2
  have he : polynomial R u b = MvPolynomial.map (Rat.castHom ℝ) p := by
    simp [p, polynomial]
  refine ⟨p.coeff (exponent i), ?_⟩
  rw [family, he, coefficientsOfPolynomial, MvPolynomial.coeff_map]
  rfl

theorem cutFamily_rational (n : ℕ) (R q m : ℚ) (i : MultiIndex 3 3) :
    ∃ t : ℚ, cutFamily n R q m i = t := by
  obtain ⟨b, hb⟩ := singleSum_rational n
  obtain ⟨u, hu⟩ := mergedSum_rational n
  let c := R / (R + 1) * q
  let T := 1 - m * (c * q * u) / (R + 1)
  have he : retained n R q m = (T : ℝ) := by simp [T, c, retained, cutScale, hu]
  have h₁ : (R : ℝ) + cutGain n R q m = ((R + m * (c ^ 2 * u) / 2 / T : ℚ) : ℝ) := by
    simp [cutGain, firstLoss, he, hu, cutScale, c]
  have h₂ : cutCoefficient n R q m = (((1 - m * (q * b) / 2) / T : ℚ) : ℝ) := by
    simp [cutCoefficient, he, squareLoss, hb]
  rw [cutFamily, h₁, h₂]
  exact family_rational _ _ _ _

/-- Rationality for the amplitude prescribed in (4.7), including the zonoid variant. -/
theorem geometric_rational (R ε : ℚ) (s : Bool) (i : MultiIndex 3 3) :
    let n := cutLength ε
    let m := copies s
    ∃ t : ℚ, cutFamily n R (amplitudeSq n ε m) m i = t := by
  intro n m
  let m' : ℚ := if s then 2 else 1
  have hm : m = (m' : ℝ) := by cases s <;> norm_num [m', m, copies]
  have hq : amplitudeSq n ε m = ((ε / (2 * m' * n) : ℚ) : ℝ) := by simp [amplitudeSq, hm]
  rw [hq, hm]
  exact cutFamily_rational _ _ _ _ _

end VolumePolynomials.SectionFour

end

end

end Papers.HeineShephard
