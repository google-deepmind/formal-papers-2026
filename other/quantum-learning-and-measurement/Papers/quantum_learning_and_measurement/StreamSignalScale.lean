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

public import Papers.quantum_learning_and_measurement.StreamSignalDiscount

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Choosing the scale for a sign group

The reciprocal maximum implements the minimum of the three allowed
scales without dividing by a vanishing loss or contrast.
-/

noncomputable section
namespace Phase.Stream

variable {s y k g : ℝ}

/-- `signalScale` is given by `1 / max (max 1 y) (20*s/21)`. -/
def signalScale (s y : ℝ) := 1 / max (max 1 y) (20*s/21)

theorem signalScale_bounds (s y : ℝ) :
    0 ≤ signalScale s y ∧ signalScale s y ≤ 1 ∧
    signalScale s y * y ≤ 1 ∧ signalScale s y * s ≤ 21/20 := by
  let d := max (max 1 y) (20*s/21)
  have h1 : 1 ≤ d := le_trans (le_max_left _ _) (le_max_left _ _)
  have hy : y ≤ d := le_trans (le_max_right _ _) (le_max_left _ _)
  have hs : 20*s/21 ≤ d := le_max_right _ _
  have hd := lt_of_lt_of_le zero_lt_one h1
  change 0 ≤ 1/d ∧ 1/d ≤ 1 ∧ 1/d * y ≤ 1 ∧ 1/d * s ≤ 21/20
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, one_mul]
  exact ⟨by positivity,(div_le_one hd).mpr h1,(div_le_one hd).mpr hy,
    (div_le_iff₀ hd).mpr (by linarith only [hs])⟩

lemma signalScale_discount (h : 20 * s / 21 ≤ max 1 y) :
    signalScale s y * Real.exp (-(signalScale s y * y)) * signalCost y = 1 := by
  rw [signalScale, max_eq_left h]
  rcases le_total y 1 with h₁|h₁
  · rw [max_eq_left h₁, signalCost_of_le h₁, div_one, one_mul, one_mul, Real.exp_neg,
      inv_mul_cancel₀ (Real.exp_pos _).ne']
  · have hy := lt_of_lt_of_le zero_lt_one h₁
    rw [max_eq_right h₁, signalCost_of_ge h₁, one_div, inv_mul_cancel₀ hy.ne', Real.exp_neg]
    field_simp

lemma signalScale_capped (h : max 1 y ≤ 20 * s / 21) :
    signalScale s y * s = 21/20 := by
  have hs : 0 < s := by linarith only [h,le_max_left 1 y]
  rw [signalScale, max_eq_right h]
  field_simp

/-- A sign test falling short forces the uncapped contrast estimate.
When the contrast cap binds, the gap already exceeds one eighth. -/
theorem signal_shortfall (hk : k ≤ 50 / 33)
    (hl : 33 / 100 * (signalScale s y * s) * Real.exp (-(signalScale s y * y)) ≤ g)
    (hg : g < 33 / 400 * k) : s < k/4 * signalCost y := by
  rcases le_total (20*s/21) (max 1 y) with h|h
  · have he := congrArg (fun v => v*s) (signalScale_discount h)
    linarith only [he,mul_lt_mul_of_pos_right (hl.trans_lt hg) (signalCost_pos y)]
  rw [signalScale_capped h] at hl
  have hgap : 1/8 < 33/100 * (21/20) * Real.exp (-1) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)]
    linarith only [signal_exp_one]
  have he := Real.exp_le_exp.mpr (neg_le_neg (signalScale_bounds s y).2.2.1)
  linarith only [he, hgap, hl, hk, hg]


end Phase.Stream
end

end Papers.quantum_learning_and_measurement
