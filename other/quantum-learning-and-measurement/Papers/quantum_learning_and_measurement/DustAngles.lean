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

public import Papers.quantum_learning_and_measurement.DustExcess
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Integration of the compressive angular sectors
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate

open scoped Real

/-- `halfSin` is given by `max (Real.sin x) 0`. -/
def halfSin (x : ℝ) := max (Real.sin x) 0
/-- `halfCos` is given by `max (Real.cos x) 0`. -/
def halfCos (x : ℝ) := max (Real.cos x) 0

theorem positive_sine (t : ℝ) : (∫ x in t..t+2*π, halfSin x) = 2 := by
  have hc : Continuous halfSin := Real.continuous_sin.max continuous_const
  have hp : Function.Periodic halfSin (2*π) := Real.sin_periodic.comp (fun x => max x 0)
  rw [hp.intervalIntegral_add_eq t (-π),show -π+2*π = π by ring]
  have h1 : (∫ x in -π..(0:ℝ), halfSin x) = 0 := by
    have he : EqOn halfSin (fun _ => 0) (uIcc (-π) 0) := by
      rw [uIcc_of_le (by linarith [Real.pi_pos])]
      exact fun x hx => max_eq_right (Real.sin_nonpos_of_nonpos_of_neg_pi_le hx.2 hx.1)
    rw [intervalIntegral.integral_congr he]
    simp
  have h2 : (∫ x in (0:ℝ)..π, halfSin x) = 2 := by
    have he : EqOn halfSin Real.sin (uIcc 0 π) := by
      rw [uIcc_of_le Real.pi_pos.le]
      exact fun x hx => max_eq_left (Real.sin_nonneg_of_mem_Icc hx)
    rw [intervalIntegral.integral_congr he,integral_sin,Real.cos_zero,Real.cos_pi]
    norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-π) 0) (hc.intervalIntegrable 0 π),h1,h2,zero_add]

theorem positive_cosine (t : ℝ) : (∫ x in t..t+2*π, halfCos x) = 2 := by
  have h : halfCos = fun x => halfSin (x+π/2) := by
    funext x
    rw [halfCos,halfSin,Real.sin_add_pi_div_two]
  rw [h,intervalIntegral.integral_comp_add_right,show t+2*π+π/2=t+π/2+2*π by ring]
  exact positive_sine _

theorem double_cosine :
    (∫ θ in -π..π, halfCos (2*θ)) = 2 := by
  have hc : Continuous halfCos := Real.continuous_cos.max continuous_const
  have h := positive_cosine (2 * -π)
  rw [show 2 * -π + 2 * π = 0 by ring] at h
  have h' := positive_cosine 0
  rw [zero_add] at h'
  rw [intervalIntegral.integral_comp_mul_left halfCos (by norm_num : (2:ℝ) ≠ 0),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (2 * -π) 0) (hc.intervalIntegrable 0 (2*π)),h,h',smul_eq_mul]
  norm_num

theorem linear_integral : (∫ θ in -π..π, linearExcess θ) = 4*magnitude := by
  have h : linearExcess = fun θ => (2*magnitude)*halfCos (2*θ) := by
    funext θ
    rw [linearExcess,halfCos,mul_max_of_nonneg _ _ (mul_nonneg (by norm_num) mag_bound.1),mul_zero]
  rw [h,intervalIntegral.integral_const_mul,double_cosine]
  ring

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
