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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionCircleConverse

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A uniform lower bound on the probability of a click
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real

open QuantumLearning.Receiver.Grain

/-- `almost` is given by `9999999/10^7`. -/
def almost : ℝ := 9999999/10^7

theorem small_rotation {x : ℝ} (h : |x| ≤ 1 / 10 ^ 4) :
    (almost*x)^2 ≤ Real.sin x ^ 2 := by
  have hh := Real.sin_ge_sub_cube (abs_nonneg x)
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  have hm := mul_le_mul_of_nonneg_left hs (abs_nonneg x)
  have he : almost*|x| ≤ Real.sin |x| := by
    unfold almost
    linarith only [hh,hm,abs_nonneg x]
  have ht := pow_le_pow_left₀ (show 0 ≤ almost*|x| by unfold almost; positivity) he 2
  rw [mul_pow,sq_abs] at ht
  rw [mul_pow]
  rcases le_total 0 x with ha|ha
  · rwa [abs_of_nonneg ha] at ht
  · rwa [abs_of_nonpos ha,Real.sin_neg,neg_sq] at ht

theorem power_floor {r l y : ℝ} (hl : 0 ≤ l) (hr : l ≤ r)
    (hu : r ≤ 2) (hy : |y| ≤ 1) :
    (almost * (5211939/10^40) * l)^2 * y^2 ≤ power r y := by
  have hn : 0 ≤ r := hl.trans hr
  have hp := le_trans (by norm_num : (0:ℝ) ≤ 5211939/10^40) sine_range.1
  have h : |oddMoment*r*y| ≤ 1/10^4 := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg hp hn)]
    have hm := mul_le_mul sine_range.2 hu hn (by norm_num)
    exact (mul_le_mul hm hy (abs_nonneg _) (by norm_num)).trans (by norm_num)
  apply le_trans _ (small_rotation h)
  have ha : 0 ≤ almost := by norm_num [almost]
  have ht := mul_le_mul_of_nonneg_left (mul_le_mul sine_range.1 hr hl hp) ha
  have he := pow_le_pow_left₀ (show 0 ≤ almost*(5211939/10^40*l) by positivity) ht 2
  rw [mul_assoc,← mul_assoc almost (oddMoment*r),mul_pow _ y]
  exact mul_le_mul_of_nonneg_right he (sq_nonneg _)

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
