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

public import Papers.quantum_learning_and_measurement.PaperAuditFifthMargin

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Interpolating between zero and unit squared advantage
-/

noncomputable section
namespace QuantumLearning.Fifth

open Finset Matrix _root_.Papers.quantum_learning_and_measurement.Phase WordBinary
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


variable {v t : ℝ}

/-- `sineLoss` is given by `1/18 + 9/100 * v^2`. -/
def sineLoss (v : ℝ) := 1/18 + 9/100 * v^2
/-- `envelope` is given by `1467/2000 * v * ((1 + (7/16)/v)/2)^2 / (31/20)`. -/
def envelope (v : ℝ) :=
  1467/2000 * v * ((1 + (7/16)/v)/2)^2 / (31/20)

theorem endpoint_one (hv : 7 / 23 ≤ v) (hv' : v ≤ 1) :
    1/5 ≤ envelope v * (1 - sineLoss v) * (1 + rebate v) := by
  have hp : 0 < v := by linarith only [hv]
  have h := margin_pos hv hv'
  unfold margin at h
  unfold envelope sineLoss rebate penalty
  field_simp
  linarith only [h]

theorem endpoint_zero (hv : 0 < v) : 1/5 ≤ envelope v := by
  unfold envelope
  field_simp
  linarith only [hv, sq_nonneg (v - 7/16)]

theorem chord (hv : 7 / 23 ≤ v) (hv' : v ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1/5 ≤ envelope v * (1 - sineLoss v * t) * (1 + rebate v * t) := by
  have hp : 0 < v := by linarith only [hv]
  have h₀ := endpoint_zero hp
  have h₁ := endpoint_one hv hv'
  have h₂ : 0 ≤ envelope v * sineLoss v * rebate v * t * (1-t) := by
    have hq := penalty_nonneg hv
    have hs := sub_nonneg.mpr ht'
    unfold envelope sineLoss rebate
    positivity
  linarith only [h₂, mul_le_mul_of_nonneg_right h₀ (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_right h₁ ht]

end QuantumLearning.Fifth
end

end Papers.quantum_learning_and_measurement
