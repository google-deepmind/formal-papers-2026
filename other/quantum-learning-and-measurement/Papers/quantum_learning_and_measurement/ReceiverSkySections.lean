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

public import Papers.quantum_learning_and_measurement.ReceiverSkyExclusive
public import Papers.quantum_learning_and_measurement.ReceiverSkyTwin

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Area of the part of one contact ellipse outside the other
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open MeasureTheory

lemma twin_section {r x y : ℝ} (hr : 0 < r) (hx : 0 < x) (hy : 0 < y) :
    (∫ ρ in Ioc (r/y) (r/x), ρ) = r^2/2*max ((x^2)⁻¹-(y^2)⁻¹) 0 := by
  by_cases h : r/y ≤ r/x
  · have hm := pow_le_pow_left₀ (div_pos hr hy).le h 2
    rw [div_pow,div_pow,div_eq_mul_inv,div_eq_mul_inv] at hm
    have h1 := le_of_mul_le_mul_left hm (pow_pos hr 2)
    rw [← intervalIntegral.integral_of_le h,integral_id,max_eq_left (sub_nonneg.mpr h1),
      div_pow,div_pow,div_eq_mul_inv,div_eq_mul_inv]
    ring
  have hm := pow_le_pow_left₀ (div_pos hr hx).le (le_of_not_ge h) 2
  rw [div_pow,div_pow,div_eq_mul_inv,div_eq_mul_inv] at hm
  have h1 := le_of_mul_le_mul_left hm (pow_pos hr 2)
  rw [Ioc_eq_empty (not_lt_of_ge (le_of_not_ge h)),setIntegral_empty,
    max_eq_right (sub_nonpos.mpr h1),mul_zero]

variable (p q : Uniform.Run)

lemma twin_area (a : Circle) {r : ℝ} (hr : 0 < r) :
    volume.real (p.meets r \ q.meets r) =
      r^2/2 * ∫ θ in Ioo (-π) π, twinExcess p q a θ := by
  have hm := (p.meets_meas r).diff (q.meets_meas r)
  have hp : volume.real (exclusive p q a r) = volume.real (p.meets r \ q.meets r) :=
    (_root_.rotation a).measurePreserving.measureReal_preimage hm.nullMeasurableSet
  rw [← hp,radial_area (exclusive_meas p q a r) (exclusive_inside p q a r),← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun θ =>
    (exclusive_section p q a hr θ).trans (twin_section hr (p.along_pos a θ) (q.along_pos a θ)))

/-- `uniqueShare` is given by `Grain.fraction r (p.meets r \ q.meets r)`. -/
def uniqueShare (r : ℝ) := Grain.fraction r (p.meets r \ q.meets r)

lemma twin_probability {r : ℝ} (hr : 0 < r) :
    uniqueShare p q r = (∫ θ in -π..π, twinExcess p q p.axis θ)/(8*π) := by
  rw [uniqueShare,Grain.fraction,twin_area p q p.axis hr,impact,disk_area (by positivity),
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π),
    integral_Ioc_eq_integral_Ioo]
  have hp := Real.pi_pos
  field_simp
  ring
end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
