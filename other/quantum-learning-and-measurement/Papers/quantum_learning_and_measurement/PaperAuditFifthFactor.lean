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

public import Papers.quantum_learning_and_measurement.PaperAuditFifthSeries

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A Gaussian bound for the interpolation factor
-/

noncomputable section
namespace QuantumLearning.Fifth

open Finset WordBinary


variable {u : ℝ} {c d : ℂ}

theorem coefficient_bound (hu : 0 < u) (d : ℂ) :
    ∃ t : ℂ, B u d = u * t ∧
      ‖t‖ + ‖Complex.cosh (u * d) - t‖ ≤ Real.cosh ‖(u : ℂ) * d‖ := by
  by_cases h : d = 0
  · exact ⟨1, by simp [h, B], by simp [h]⟩
  have he : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  refine ⟨B u d / (u : ℂ), (mul_div_cancel₀ _ he).symm, coupled (mul_ne_zero he h) ?_⟩
  rw [mul_comm _ d, mul_assoc, mul_div_cancel₀ _ he, mul_comm, B_mul, mul_comm _ d]

theorem base_one (h : Pair c d) (hu : 0 ≤ u) :
    1 ≤ ‖1 - (u : ℂ) * c‖ + u := by
  have h₁ := norm_sub_norm_le (1 : ℂ) (u * c)
  rw [norm_one, norm_mul, Complex.norm_of_nonneg hu] at h₁
  linarith only [h₁, mul_le_of_le_one_right hu h.center]

theorem factor (h : Pair c d) (hu : 0 < u) :
    N u c d ≤ (‖1 - (u : ℂ) * c‖ + u) * Real.exp ((u * ‖d‖)^2 / 2) := by
  obtain ⟨t,ht,he⟩ := coefficient_bound hu d
  rw [norm_arg hu.le] at he
  have ha : A u c d = (1 - (u : ℂ) * c) * t + (Complex.cosh (u * d) - t) := by
    rw [A,ht]
    ring
  have ho := base_one h hu.le
  have hm := mul_le_mul_of_nonneg_left (he.trans (Real.cosh_le_exp_half_sq _))
    (zero_le_one.trans ho)
  apply le_trans _ hm
  rw [N, ha, ht, norm_mul, Complex.norm_of_nonneg hu.le]
  have hs := norm_add_le ((1 - (u : ℂ) * c) * t) (Complex.cosh (u * d) - t)
  rw [norm_mul] at hs
  linarith only [hs, mul_le_mul_of_nonneg_right ho (norm_nonneg (Complex.cosh (u * d) - t))]

end QuantumLearning.Fifth
end

end Papers.quantum_learning_and_measurement
