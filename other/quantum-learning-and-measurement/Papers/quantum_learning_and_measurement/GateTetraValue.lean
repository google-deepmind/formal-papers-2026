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

public import Papers.quantum_learning_and_measurement.GateTetraUpper

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The analytic ceiling and a rational interval for the error
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

/-- `c` is given by `Real.sqrt ((1-b^2)/3)`. -/
def c : ℝ := Real.sqrt ((1-b^2)/3)
/-- `right` is given by `b+3*c`. -/
def right : ℝ := b+3*c
/-- `wrong` is given by `b-c`. -/
def wrong : ℝ := b-c
/-- `optimum` is given by `right^2/4`. -/
def optimum : ℝ := right^2/4

lemma c_sq : 3*c^2 = 1-b^2 := by
  rw [c,Real.sq_sqrt (by norm_num [b,a])]
  ring

lemma c_bounds : 496367873/1000000000 < c ∧ c < 496367874/1000000000 := by
  have hs := c_sq
  have hn : 0 ≤ c := Real.sqrt_nonneg _
  norm_num [b,a] at hs
  constructor <;> nlinarith

lemma weights : 0 < wrong ∧ wrong < right := by
  unfold wrong right
  obtain ⟨h₁,h₂⟩ := c_bounds
  norm_num [b,a]
  constructor <;> linarith

lemma balance : right^2 + 3*wrong^2 = 4 := by
  unfold right wrong
  linarith [c_sq]

lemma ideal : 8*b = right + 3*wrong + (4*optimum)/right + (4-4*optimum)/wrong := by
  have hx : 4*optimum = right^2 := by unfold optimum; ring
  have hy : 4-4*optimum = 3*wrong^2 := by linarith [balance]
  rw [hy,hx,sq, mul_div_cancel_right₀ _ (ne_of_gt (weights.1.trans weights.2)),
    sq,← mul_assoc,mul_div_cancel_right₀ _ (ne_of_gt weights.1)]
  unfold right wrong
  ring

theorem success_bound {F : Label → Mat Space} (hp : ∀ g, (F g).PosSemidef)
    (ho : Ordered (∑ j, F j)) : success F ≤ optimum := by
  have hw := weighted hp ho (weights.1.trans weights.2) weights.1
  have ha := ideal
  have hl : 0 < wrong⁻¹ - right⁻¹ := by
    simpa only [one_div] using sub_pos.mpr (one_div_lt_one_div_of_lt weights.1 weights.2)
  simp only [div_eq_mul_inv] at ha hw
  by_contra! hn
  linarith [mul_pos hl (sub_pos.mpr hn)]

theorem error_bounds : 15494/100000000 < 1-optimum ∧ 1-optimum < 15496/100000000 := by
  have hh := c_sq
  have ⟨h₁,h₂⟩ := c_bounds
  norm_num [optimum,right,b,a] at hh ⊢
  constructor <;> linarith

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
