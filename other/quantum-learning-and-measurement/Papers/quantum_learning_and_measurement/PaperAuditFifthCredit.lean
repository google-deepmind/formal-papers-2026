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

public import Papers.quantum_learning_and_measurement.PaperAuditFifthAdjustment
public import Papers.quantum_learning_and_measurement.PaperAuditFifthFactor

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Retaining the unused part of the square root tangent
-/

noncomputable section
namespace QuantumLearning.Fifth

open Finset Matrix _root_.Papers.quantum_learning_and_measurement.Phase WordBinary
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


variable {c d : ℂ} {u T : ℝ}

theorem discount (ht : 0 < T) (hu : T ≤ 1) (h : Pair c d)
    (ha : Adjusted (price T) c d) :
    16/25 * T^2 * (1 - c.re) ≤ 1 - ‖c‖^2 := by
  have hp := price_pos ht hu
  have hp' := price_small ht.le hu
  have hlo : 277/200 * T ≤ price T := by
    unfold price
    linarith only [ht, mul_nonneg (sub_nonneg.mpr (pow_le_one₀ ht.le hu (n := 2))) ht.le]
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlo 2) h.loss
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hp' 2)
    (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) h.center (n := 2)))
  linarith only [energy_credit hp h ha,h₁,h₂,mul_nonneg (sq_nonneg T) h.loss]

theorem tangent (c : ℂ) (hu : u < 1) :
    ‖1 - (u : ℂ) * c‖ + u ≤
      1 + (2 * u * (1 - c.re) - u ^ 2 * (1 - ‖c‖ ^ 2)) / (2 * (1 - u)) := by
  have he : ‖1 - (u : ℂ) * c‖ ^ 2 =
      1 + u ^ 2 * ‖c‖ ^ 2 - 2 * u * c.re := by
    simp [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_mul]
    ring
  rw [← sub_le_iff_le_add', le_div_iff₀ (by linarith : 0 < 2 * (1 - u))]
  linarith only [he, sq_nonneg (‖1 - (u : ℂ) * c‖ - (1 - u))]

/-- `charge` is given by `u / (1-u) * (1 - (8/25 * T^2) * u^2)`. -/
def charge (T u : ℝ) := u / (1-u) * (1 - (8/25 * T^2) * u^2)

theorem charge_bound (ht : 0 < T) (ht' : T ≤ 1) (hu : 0 < u) (hu' : u < 1)
    (h : Pair c d) (ha : Adjusted (price T) c d) :
    (2 * u * (1 - c.re) - u ^ 2 * (1 - ‖c‖ ^ 2)) / (2 * (1 - u)) +
      (u * ‖d‖)^2/2 ≤ charge T u * (1 - c.re) := by
  have hs := mul_le_mul_of_nonneg_left h.energy
      (mul_nonneg hu.le (sub_nonneg.mpr hu'.le))
  have h₁ := mul_le_mul_of_nonneg_left (discount ht ht' h ha) (sq_nonneg u)
  have h₂ : 0 < 1-u := sub_pos.mpr hu'
  unfold charge
  field_simp
  linarith only [hs,h₁]

theorem slot_upper (ht : 0 < T) (ht' : T ≤ 1) (hu : 0 < u) (hu' : u < 1)
    (h : Pair c d) (ha : Adjusted (price T) c d) :
    N u c d ≤ Real.exp (charge T u * (1 - c.re)) := by
  apply (factor h hu).trans
  have hbase := tangent c hu'
  rw [add_comm 1] at hbase
  have hs := hbase.trans (Real.add_one_le_exp _)
  apply (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le).trans
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (charge_bound ht ht' hu hu' h ha)

end QuantumLearning.Fifth
end

end Papers.quantum_learning_and_measurement
