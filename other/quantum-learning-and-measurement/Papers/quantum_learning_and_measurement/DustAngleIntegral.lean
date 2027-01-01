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

public import Papers.quantum_learning_and_measurement.DustAngles
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An explicit error bound for the probability of new encounters
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate

open scoped Real

theorem excess_integrated :
    |(∫ θ in -π..π, radialExcess axis θ) - 4*magnitude| ≤ 3/10^63 * (2*π) := by
  have hc : Continuous linearExcess := by unfold linearExcess; fun_prop
  have hl : -π ≤ π := by linarith [Real.pi_pos]
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -π) (b := π) (f := fun θ => radialExcess axis θ - linearExcess θ)
    (C := (3:ℝ)/10^63) (fun θ _ => by rw [Real.norm_eq_abs]; exact excess_error θ)
  rw [intervalIntegral.integral_sub ((excess_cont axis).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _),linear_integral,Real.norm_eq_abs,abs_of_nonneg
      (sub_nonneg.mpr hl)] at he
  linarith only [he]

theorem radial_probability {r : ℝ} (hr : 0 < r) :
    newly r = (∫ θ in -π..π, radialExcess axis θ)/(8*π) := by
  rw [newly,fraction,area_radial axis hr,impact,disk_area (by positivity),
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π),
    integral_Ioc_eq_integral_Ioo]
  have hp := Real.pi_pos
  field_simp
  ring

theorem angular_bound {r : ℝ} (hr : 0 < r) :
    |newly r - magnitude/(2*π)| ≤ 1/10^63 := by
  rw [radial_probability hr]
  have he (x : ℝ) : x/(8*π)-magnitude/(2*π) = (x-4*magnitude)/(8*π) := by
    have hp := Real.pi_pos
    field_simp
    ring
  rw [he,abs_div,abs_of_pos (show 0 < 8*π by positivity),div_le_iff₀ (by positivity)]
  linarith only [excess_integrated,Real.pi_pos]

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
