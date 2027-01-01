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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionCircleWave

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A constant fit for the pair of opposite phases with the slowest projected variation
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real

open QuantumLearning.Receiver.Grain

/-- `midValue` is given by `⟨major,0⟩`. -/
def midValue : ℂ := ⟨major,0⟩
/-- `curvatureCost` is given by `3336/1000`. -/
def curvatureCost : ℝ := 3336/1000

theorem axis_positive : 0 < major ∧ 0 < minor :=
  ⟨lt_of_lt_of_le (by norm_num) axis_limits.1,
    lt_of_lt_of_le (by norm_num) axis_limits.2.2.1⟩

theorem relative_width : major^2/4 ≤ 2*curvatureCost*minor^2 := by
  have a := pow_le_pow_left₀ axis_positive.1.le axis_limits.2.1 2
  have b := pow_le_pow_left₀ (by norm_num) axis_limits.2.2.1 2
  unfold curvatureCost
  linarith only [a,b]

theorem distance_residual (x : ℝ) :
    ‖orbitWave x - midValue‖ ≤ minor * (|x| + curvatureCost * |x|^3) := by
  have h : (Real.cos x-1)^2 ≤ x^4/4 := by
    have a := pow_le_pow_left₀ (sub_nonneg.mpr (Real.cos_le_one x))
      (show 1-Real.cos x ≤ x^2/2 by
        linarith only [Real.one_sub_sq_div_two_le_cos (x:=x)]) 2
    linarith only [a]
  have hx := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x:=x)) 2
  rw [sq_abs,sq_abs] at hx
  have hr : 0 ≤ curvatureCost := by norm_num [curvatureCost]
  apply le_of_sq_le_sq _ (mul_nonneg axis_positive.2.le (by positivity))
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  simp only [orbitWave,midValue,sub_zero]
  have ha := mul_le_mul_of_nonneg_left h (sq_nonneg major)
  have hb := mul_le_mul_of_nonneg_left hx (sq_nonneg minor)
  have hc := mul_le_mul_of_nonneg_right relative_width (show 0 ≤ x^4 by positivity)
  have hd : 0 ≤ minor^2*curvatureCost^2*x^6 := by positivity
  have he : (|x| + curvatureCost * |x|^3)^2 =
      x^2 + 2*curvatureCost*x^4 + curvatureCost^2*x^6 := by
    calc
      _ = |x|^2 + 2*curvatureCost*(|x|^2)^2 + curvatureCost^2*(|x|^2)^3 := by ring
      _ = _ := by rw [sq_abs]; ring
  rw [mul_pow minor,he]
  linarith only [ha,hb,hc,hd]

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
