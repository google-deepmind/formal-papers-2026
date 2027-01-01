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

public import Papers.quantum_learning_and_measurement.PaperAuditFifthSine

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The one-fifth visibility bound
-/

noncomputable section
namespace QuantumLearning.Fifth

open Finset Matrix _root_.Papers.quantum_learning_and_measurement.Phase WordBinary
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


variable {T v : ℝ}

theorem sin_factor_nonneg (ht : 0 < T) (ht' : T ≤ 1)
    (hv : 0 < v) (hv' : v ≤ 1) :
    0 ≤ 1467/2000 * T * v * (1 - sineLoss v * T^2) := by
  have hs : 0 ≤ sineLoss v := by unfold sineLoss; positivity
  have h : sineLoss v ≤ 1 := by
    unfold sineLoss
    linarith only [pow_le_one₀ hv.le hv' (n := 2)]
  exact mul_nonneg (by positivity)
    (sub_nonneg.mpr ((mul_le_of_le_one_right hs (pow_le_one₀ ht.le ht')).trans h))

theorem vis_bound (ht : 0 < T) (ht' : T ≤ 1) (hv : 7 / 23 ≤ v) (hv' : v ≤ 1) :
    T/5 ≤ Real.sin (price T * v / 2) *
      Real.exp (-(penalty v - rebate v * T^2)) := by
  have h₀ : 0 < v := by linarith
  have h₁ := sin_factor_nonneg ht ht' h₀ hv'
  have h₂ := sin_lower ht ht' h₀
  have h₃ : 0 ≤ rebate v := by
    have hb := penalty_nonneg hv
    unfold rebate
    positivity
  have h₄ : 1 + rebate v * T^2 ≤ Real.exp (rebate v * T^2) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  have h₅ := mul_le_mul (exp_lower h₀) h₄ (by positivity) (Real.exp_pos _).le
  have h₆ := mul_le_mul h₂ h₅ (by positivity) (h₁.trans h₂)
  rw [← Real.exp_add, show -penalty v + rebate v * T^2 =
    -(penalty v - rebate v * T^2) by ring] at h₆
  apply le_trans _ h₆
  have hm := mul_le_mul_of_nonneg_left
    (chord hv hv' (sq_nonneg T) (pow_le_one₀ ht.le ht')) ht.le
  unfold envelope at hm
  linarith only [hm]

end QuantumLearning.Fifth
end

end Papers.quantum_learning_and_measurement
