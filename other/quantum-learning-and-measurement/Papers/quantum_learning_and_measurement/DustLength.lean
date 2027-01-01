/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.DustRay

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The area gained by the contact ellipse as an integral of positive radial excess
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate

open scoped Real

/-- `radialExcess` is given by `max ((along a θ ^ 2)⁻¹ - 1) 0`. -/
def radialExcess (a : Circle) (θ : ℝ) := max ((along a θ ^ 2)⁻¹ - 1) 0

theorem ray_section (a : Circle) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    (∫ ρ in Ioi (0:ℝ), radial (fresh a r) (ρ,θ)) =
      ∫ ρ in Ioc r (r/along a θ), ρ := by
  let s := Ioc r (r/along a θ)
  have sub : s ⊆ Ioi (0:ℝ) := fun _ ht => hr.trans ht.1
  have he : (∫ ρ in Ioi (0:ℝ), radial (fresh a r) (ρ,θ)) =
      ∫ ρ in Ioi (0:ℝ), s.indicator id ρ := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro ρ hρ
    have hh := on_ray a r θ hρ
    by_cases hm : ρ ∈ s
    · exact (indicator_of_mem (hh.mpr hm) Prod.fst).trans (indicator_of_mem hm id).symm
    · exact (indicator_of_notMem (mt hh.mp hm) Prod.fst).trans (indicator_of_notMem hm id).symm
  rw [he,setIntegral_indicator (show MeasurableSet s from measurableSet_Ioc),
      inter_eq_self_of_subset_right sub]
  rfl

theorem section_length {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    (∫ ρ in Ioc r (r/x), ρ) = r^2/2*max ((x^2)⁻¹-1) 0 := by
  by_cases h : r ≤ r/x
  · have hm := pow_le_pow_left₀ hr.le h 2
    rw [div_pow,div_eq_mul_inv] at hm
    have h1 : 1 ≤ (x^2)⁻¹ := by
      apply le_of_mul_le_mul_left _ (pow_pos hr 2)
      rwa [mul_one]
    rw [← intervalIntegral.integral_of_le h,integral_id,max_eq_left (sub_nonneg.mpr h1),
      div_pow,div_eq_mul_inv]
    ring
  · have hm := pow_le_pow_left₀ (div_pos hr hx).le (le_of_not_ge h) 2
    rw [div_pow, div_eq_mul_inv] at hm
    have h1 : (x^2)⁻¹ ≤ 1 := by
      apply le_of_mul_le_mul_left _ (pow_pos hr 2)
      rwa [mul_one]
    rw [Ioc_eq_empty (not_lt_of_ge (le_of_not_ge h)),setIntegral_empty,max_eq_right (sub_nonpos.mpr
        h1),mul_zero]

theorem area_radial (a : Circle) {r : ℝ} (hr : 0 < r) :
    volume.real (meets r \ reference r) =
      r^2/2 * ∫ θ in Ioo (-π) π, radialExcess a θ := by
  have hm : MeasurableSet (meets r \ reference r) :=
    (meets_meas r).diff measurableSet_closedBall
  have hp : volume.real (fresh a r) = volume.real (meets r \ reference r) :=
    (rotation a).measurePreserving.measureReal_preimage hm.nullMeasurableSet
  rw [← hp,radial_area (fresh_meas a r) (fresh_inside a r),← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun θ =>
    (ray_section a hr θ).trans (section_length hr (along_pos a θ)))

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
