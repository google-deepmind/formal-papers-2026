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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteJointIntegral

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
    ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
variable {κ Ω d D : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  {h B ε δ : ℝ}

open Real

/-- `wave` is given by `cos (π / (2*h) * t) / √h`. -/
def wave (h t : ℝ) := cos (π / (2*h) * t) / √h
/-- `slope` is given by `-sin (π / (2*h) * t) * (π / (2*h)) / √h`. -/
def slope (h t : ℝ) := -sin (π / (2*h) * t) * (π / (2*h)) / √h

theorem wave_deriv (h t : ℝ) : HasDerivAt (wave h) (slope h t) t := by
  unfold wave slope
  simpa only [mul_one] using (((hasDerivAt_id' t).const_mul (π / (2*h))).cos.div_const (√h))

theorem wave_smooth (h : ℝ) : ContDiff ℝ 1 (wave h) := by
  unfold wave
  fun_prop

theorem slope_cont (h : ℝ) : Continuous (slope h) := by
  unfold slope
  fun_prop

theorem wave_even (h t : ℝ) : wave h (-t) = wave h t := by
  simp [wave]

private theorem endpoint (hh : 0 < h) : π / (2*h) * h = π / 2 := by
  field_simp

theorem wave_zero (hh : 0 < h) : wave h h = 0 := by
  simp [wave,endpoint hh]

theorem wave_integral (hh : 0 < h) :
    ∫ t in Icc (-h) h, wave h t ^ 2 = 1 := by
  simp only [wave, div_pow, sq_sqrt hh.le]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_le_self hh.le),
    intervalIntegral.integral_div, intervalIntegral.integral_comp_mul_left
      (fun t => cos t ^ 2) (by positivity : π/(2*h) ≠ 0), integral_cos_sq]
  simp only [mul_neg,endpoint hh,cos_neg,cos_pi_div_two,zero_mul,smul_eq_mul]
  field_simp
  ring

theorem slope_integral (hh : 0 < h) :
    ∫ t in Icc (-h) h, slope h t ^ 2 = π^2/(4*h^2) := by
  simp only [slope, div_pow, mul_pow, neg_sq, sq_sqrt hh.le]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_le_self hh.le),
    intervalIntegral.integral_div, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_mul_left
      (fun t => sin t ^ 2) (by positivity : π/(2*h) ≠ 0), integral_sin_sq]
  simp only [mul_neg,endpoint hh,cos_neg,cos_pi_div_two,mul_zero,smul_eq_mul]
  field_simp
  ring

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
