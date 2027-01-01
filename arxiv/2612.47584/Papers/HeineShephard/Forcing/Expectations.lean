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

public import Papers.HeineShephard.Forcing.RoundAverage
public import Papers.HeineShephard.Forcing.Tails

/-!
# The two expectation identities (6.2)

The lattice law uses the lower integer part of w+t with a uniform t.
This is the convention obtained by putting t=1−v in the rounding rule
away from the endpoints of its intervals.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Arithmetic.Forcing

open Shear Sections MeasureTheory

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem expected_drops (hμ : Integrable (fun x => x) μ) :
    (∫ t, dropSum (mass μ t) ∂unitInterval) = T μ / 2 := by
  have he (t) := (drop_sum (discrete_value hμ 0 t)).tsum_eq
  have hm := global_mean hμ 0 0
  simp only [zero_add, lawCost_formula hμ, zero_mul, add_zero] at hm
  simp_rw [dropSum, he]
  rw [integral_div, hm]
  rfl

theorem expected_area (hμ : Integrable (fun x => x) μ) :
    (∫ t, areaSum (mass μ t) ∂unitInterval) = E μ / 2 := by
  have he (t) := (area_sum (discrete_value hμ 0 t) (discrete_value hμ 1 t)).tsum_eq
  have hi (l) : Integrable (roundedValue μ l) unitInterval := by
    simpa only [zero_add] using! (jointly_integrable hμ l 0).integral_prod_left
  have hm (l) : (∫ t, roundedValue μ l t ∂unitInterval) = T μ + l * E μ := by
    simpa only [zero_add, lawCost_formula hμ, T, E] using global_mean hμ l 0
  simp_rw [areaSum, he]
  rw [integral_sub ((hi 1).div_const 2) ((hi 0).div_const 2), integral_div, integral_div, hm, hm]
  ring

/-- Average a statistic over a uniformly chosen chain and an independent uniform shift. -/
def chainMean (K : K2) (f : (ℤ → ℝ) → ℝ) :=
  ((∫ t, f (mass (leftLaw K) t) ∂unitInterval) +
    ∫ t, f (mass (rightLaw K) t) ∂unitInterval) / 2

/-- Equation (6.2) with the actual two chain laws and the horizontal face lengths. -/
theorem round_shear {K : K2} (hK : ht K = 1) :
    area K = chainMean K areaSum + faceLength K / 2 ∧
    mixed K - area K = chainMean K dropSum := by
  let := left_probability hK
  let := right_probability hK
  have hp : 0 < ht K := hK.symm ▸ zero_lt_one
  have hl := left_moment hp
  have hr := right_moment hp
  constructor
  · rw [chainMean, expected_area hl, expected_area hr, area_formula hp, hK]
    ring
  · rw [chainMean, expected_drops hl, expected_drops hr, mixed_formula hp]
    ring

end Papers.HeineShephard.Arithmetic.Forcing

end
