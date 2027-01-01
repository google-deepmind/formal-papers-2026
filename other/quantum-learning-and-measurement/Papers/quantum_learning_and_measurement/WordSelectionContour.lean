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

public import Papers.quantum_learning_and_measurement.WordSelectionLocate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Using the slack in the contour bound to pay for locating the scale
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate

open WordArms WordContour

lemma exp_margin : Real.exp ((31/20)*(444/1075)) < 1 + (499/50)*(9/100) := by
  refine lt_of_le_of_lt (Real.exp_bound' (n := 5) (by norm_num) (by norm_num) (by decide)) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

variable {α r J : ℝ}

theorem scaled_angle (ha : α ∈ Icc (0 : ℝ) 1) (hr : 0 < r) (w : ℂ) :
    WordArms.angular r ((↑(α*r) : ℂ)*w) ≤ max (‖w‖^2) |w.im| * α := by
  have he : (↑(α*r) : ℂ)*w / (r : ℂ) = ↑α*w := by
    rw [Complex.ofReal_mul, mul_right_comm, mul_div_cancel_right₀ _
      (Complex.ofReal_ne_zero.mpr hr.ne')]
  rw [WordArms.angular, he, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero, abs_mul,
        abs_of_nonneg ha.1]
  apply max_le
  · have hh : α^2 ≤ α := by nlinarith [ha.1,ha.2]
    rw [mul_comm]
    exact mul_le_mul (le_max_left _ _) hh (sq_nonneg _)
      ((sq_nonneg _).trans (le_max_left _ _))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) ha.1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {A : ℂ → E}

theorem scaled_information (ha : ∀ z, AnalyticAt ℂ A z)
    (h₀ : ‖A 0‖ ^ 2 = 1) (hj : J ≤ 4 * ‖deriv A 0‖ ^ 2)
    (hb : ∀ w : ℂ, ‖A ((↑(α*r) : ℂ)*w)‖^2 ≤
      Real.exp (max (‖w‖^2) |w.im| * (31/20))) :
    α^2*J*r^2 < 499/50 := by
  have hh := (contour_bound ha h₀ hj hb).trans_lt exp_margin
  linarith only [hh]

end QuantumLearning.WordSelection


end

end Papers.quantum_learning_and_measurement
