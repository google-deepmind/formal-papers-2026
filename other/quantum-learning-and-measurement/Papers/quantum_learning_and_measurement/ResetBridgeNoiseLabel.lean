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

public import Papers.quantum_learning_and_measurement.ResetBridgeNoiseGates

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two-label simulation and its Fisher information
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}


open QuantumLearning.Reset.Labels

/-- `amplitude` is given by `√(1-v^2)`. -/
def amplitude (v : ℝ) := √(1-v^2)

theorem amplitude_sq (hv : v ^ 2 ≤ 1) : amplitude v ^ 2 = 1-v^2 :=
  Real.sq_sqrt (sub_nonneg.mpr hv)

theorem on_circle (hv : v ^ 2 ≤ 1) : v^2 + amplitude v ^ 2 = 1 := by
  rw [amplitude_sq hv]
  ring

theorem amplitude_pos (hv : Valid v) : 0 < amplitude v :=
  Real.sqrt_pos.mpr (Fringe.positive hv)

theorem valid_sq (hv : Valid v) : v^2 ≤ 1 := sub_nonneg.mp (Fringe.positive hv).le

/-- `hidden` in the two-label simulation and its Fisher information. -/
def hidden (hv : Valid v) : Source Bool channelSpace where
  p _ := 1/2
  d i := if i then v/(2*amplitude v) else -(v/(2*amplitude v))
  Z i := output v (if i then amplitude v else -amplitude v)
  positive _ := by norm_num
  mass := by norm_num
  centered := by simp
  valid i := by
    apply output_valid
    cases i <;> simpa using on_circle (valid_sq hv)

theorem hidden_nominal (hv : Valid v) : (hidden hv).X = channel v := by
  have h := on_circle (valid_sq hv)
  have h' : v^2 + (-amplitude v)^2 = 1 := by rw [neg_sq,h]
  simp only [Source.X,hidden,Fintype.sum_bool,↓reduceIte,Bool.false_eq_true,
    output_eq h,output_eq h']
  module

theorem derivative_one (v : ℝ) : v • phaseDerivative 1 = phaseDerivative v := by
  rw [phaseDerivative,phaseDerivative,← scaled_smul,direction_scale]

theorem hidden_derivative (hv : Valid v) : (hidden hv).D = phaseDerivative v := by
  have h := on_circle (valid_sq hv)
  have h' : v^2 + (-amplitude v)^2 = 1 := by rw [neg_sq,h]
  simp only [Source.D,hidden,Fintype.sum_bool,↓reduceIte,Bool.false_eq_true,
    output_eq h,output_eq h']
  have he : v/(2*amplitude v) * amplitude v = v/2 := by
    have := amplitude_pos hv
    field_simp
  rw [← derivative_one v]
  simp only [smul_add,neg_smul,smul_neg,smul_smul,neg_mul,he]
  module

theorem hidden_information (hv : Valid v) :
    (hidden hv).K = v^2 / (1-v^2) := by
  simp only [Source.K,hidden,Fintype.sum_bool,↓reduceIte,Bool.false_eq_true,
    neg_sq,div_pow,mul_pow,amplitude_sq (valid_sq hv)]
  have := Fringe.positive hv
  field_simp
  ring

end QuantumLearning.GuardedPhase.Visibility

end

end Papers.quantum_learning_and_measurement
