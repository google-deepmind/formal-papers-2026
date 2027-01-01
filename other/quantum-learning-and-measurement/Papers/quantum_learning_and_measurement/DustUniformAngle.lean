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

public import Papers.quantum_learning_and_measurement.DustUniformExcess

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# First-order contact probability and the quadratic remainder
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Uniform

namespace Run
open Set MeasureTheory
open scoped ComplexConjugate



variable (p : Run)

open scoped Real

theorem linear_integral : (∫ θ in -π..π, p.linearExcess θ) = 4*p.magnitude := by
  have h : p.linearExcess = fun θ => (2*p.magnitude)*halfCos (2*θ) := by
    funext θ
    rw [linearExcess,halfCos,mul_max_of_nonneg _ _ (mul_nonneg (by norm_num) p.mag_bound.1),
        mul_zero]
  rw [h,intervalIntegral.integral_const_mul,double_cosine]
  ring

theorem excess_integrated :
    |(∫ θ in -π..π, p.radialExcess p.axis θ) - 4*p.magnitude| ≤ 14*p.ξ^2 * (2*π) := by
  have hc : Continuous p.linearExcess := by unfold linearExcess; fun_prop
  have hl : -π ≤ π := by linarith [Real.pi_pos]
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -π) (b := π) (f := fun θ => p.radialExcess p.axis θ - p.linearExcess θ)
    (C := 14*p.ξ^2) (fun θ _ => by rw [Real.norm_eq_abs]; exact p.excess_error θ)
  rw [intervalIntegral.integral_sub ((p.excess_cont p.axis).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _),linear_integral,Real.norm_eq_abs,abs_of_nonneg
      (sub_nonneg.mpr hl)] at he
  linarith only [he]

theorem radial_probability {r : ℝ} (hr : 0 < r) :
    p.newly r = (∫ θ in -π..π, p.radialExcess p.axis θ)/(8*π) := by
  rw [newly,fraction,p.area_radial p.axis hr,impact,disk_area (by positivity),
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π),
    integral_Ioc_eq_integral_Ioo]
  have hp := Real.pi_pos
  field_simp
  ring

theorem angular_bound {r : ℝ} (hr : 0 < r) :
    |p.newly r - p.magnitude/(2*π)| ≤ 7/2*p.ξ^2 := by
  rw [p.radial_probability hr]
  have he (x : ℝ) : x/(8*π)-p.magnitude/(2*π) = (x-4*p.magnitude)/(8*π) := by
    have hp := Real.pi_pos
    field_simp
    ring
  rw [he,abs_div,abs_of_pos (show 0 < 8*π by positivity),div_le_iff₀ (by positivity)]
  linarith only [p.excess_integrated]
end Run

end QuantumLearning.Receiver.Grain.Uniform


end

end Papers.quantum_learning_and_measurement
