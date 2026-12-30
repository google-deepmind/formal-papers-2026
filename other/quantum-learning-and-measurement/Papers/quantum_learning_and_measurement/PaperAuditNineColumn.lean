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

public import Papers.quantum_learning_and_measurement.PaperAuditNineCubic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The simultaneous price for one nominal column
-/

noncomputable section
namespace QuantumLearning.Nine

open Finset WordContour


variable {l x p t b r β T κ : ℝ}

lemma column {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hp : 0 ≤ p) (hx : x ^ 2 ≤ 1) (hr : 0 ≤ r)
    (hT : 0 < T) (hb : |b| ≤ t * Real.sqrt (p * (1 - x ^ 2)))
    (h : T * (u⁻¹ - 1) ^ 2 * (1 - x ^ 2) + β * (1 - u) ≤ κ * x ^ 2) :
    2*r*(b-u⁻¹*b)+β*p*(1-u) ≤ r^2/T*t^2 + κ*p*x^2 := by
  have he : 0 ≤ u⁻¹-1 := sub_nonneg.mpr ((one_le_inv₀ hu).mpr hu')
  have h₀ : 0 ≤ p*(1-x^2) := mul_nonneg hp (sub_nonneg.mpr hx)
  let a := Real.sqrt (p*(1-x^2))
  have ha : a^2 = p*(1-x^2) := Real.sq_sqrt h₀
  have h₁ : b-u⁻¹*b ≤ (u⁻¹-1)*(t*a) := by
    rw [show b-u⁻¹*b = (u⁻¹-1)*(-b) by ring]
    exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hb) he
  have h₂ : 2*r*((u⁻¹-1)*(t*a)) ≤ r^2/T*t^2 + T*(u⁻¹-1)^2*a^2 := by
    field_simp
    linarith only [sq_nonneg (r*u*t-T*(1-u)*a)]
  rw [ha] at h₂
  linarith only [mul_le_mul_of_nonneg_left h hp, h₂,
    mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ 2*r)]

/-- `rate` is given by `∀ β T κ : ℝ, 0 ≤ β → 0 < T → 0 ≤ κ → covers l β T κ → K + β*y ≤
r^2*(1+1/T)*s^2 + (κ-1)*d^2 + r/l*L`. -/
def rate (r s l d y K L : ℝ) : Prop :=
  ∀ β T κ : ℝ, 0 ≤ β → 0 < T → 0 ≤ κ → covers l β T κ →
    K + β*y ≤ r^2*(1+1/T)*s^2 + (κ-1)*d^2 + r/l*L

end QuantumLearning.Nine
end

end Papers.quantum_learning_and_measurement
