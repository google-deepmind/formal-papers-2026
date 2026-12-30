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

public import Papers.quantum_learning_and_measurement.ListVisibility

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # The total loss at the rescaled exposure
The loss divided by the scheduler guarantee dominates the actual loss.
The exposure shrinks with the available projected contrast. -/

noncomputable section
namespace QuantumLearning.FifthSearch

open Set Matrix _root_.Papers.quantum_learning_and_measurement.Phase WordBinary WordFamily
    WordSelection Fifth
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator


variable {ι : Type} [Fintype ι] {c d : ι → ℂ} {α T u : ℝ}

theorem loss_price (ht : 0 < T) (ht' : T ≤ 1) (h : ∀ i, Pair (c i) (d i))
    (ha : ∀ i, Adjusted (price T) (c i) (d i))
    {Y : ℝ} (hL : loss c ≤ Y) (hu : 0 < u) (hw : u ≤ 1 - portion Y) :
    totalN u c d ≤ Real.exp (penalty (portion Y) - rebate (portion Y) * T^2) := by
  have hy := (loss_nonneg h).trans hL
  have hw' : 1 - portion Y < 1 := by linarith [(range_portion hy).1]
  have hu' := hw.trans_lt hw'
  have hn : 0 ≤ Fifth.charge T u := by
    have h0 := charge_mono ht' ht.le le_rfl hu.le hu'
    simpa [Fifth.charge] using h0
  rw [← total_charge T hy]
  refine le_trans (b:=Real.exp (Fifth.charge T u * loss c)) ?_
    (Real.exp_le_exp.mpr (mul_le_mul (charge_mono ht' ht.le hu.le hw hw') hL
      (loss_nonneg h) (hn.trans (charge_mono ht' ht.le hu.le hw hw'))))
  rw [loss, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => zero_le_one.trans ((h i).one_le _)) fun i _ => ?_
  exact slot_upper ht ht' hu hu' (h i) (ha i)

/-- `useTime` is given by `price T * (α*portion (loss c/α)) / 2 / ‖∑ i, d i‖`. -/
def useTime (α T : ℝ) (c d : ι → ℂ) :=
  price T * (α*portion (loss c/α)) / 2 / ‖∑ i, d i‖

theorem time_ok (ht : 0 < T) (ht' : T ≤ 1) (hα : 0 < α)
    (h : ∀ i, Pair (c i) (d i))
    (hs : price T * (α * (7 / 16) + loss c) ≤ 2 * ‖∑ i, d i‖) :
    0 < useTime α T c d ∧ useTime α T c d ≤ 1 - portion (loss c/α) ∧
    ‖((useTime α T c d : ℝ) : ℂ) * ∑ i, d i‖ = price T * (α*portion (loss c/α)) / 2 := by
  have hy := loss_nonneg h
  have hp := price_pos ht ht'
  have hd : 0 < ‖∑ i, d i‖ := by
    linarith only [hs, show 0 < price T * (α*(7/16) + loss c) by positivity]
  obtain ⟨h₀,h₁⟩ := range_portion (div_nonneg hy hα.le)
  have hv : 0 < portion (loss c/α) := by linarith
  have hu : 0 < useTime α T c d := by unfold useTime; positivity
  refine ⟨hu,?_,?_⟩
  · rw [useTime, div_le_iff₀ hd]
    have he : α*portion (loss c/α) = (1 - portion (loss c/α)) * (α*(7/16) + loss c) := by
      have hne : 0 < 1 + (7/16 + loss c/α) := by positivity
      unfold portion
      field_simp
      ring
    conv_lhs => rw [he]
    linarith only [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr h₁.le)]
  · rw [norm_arg hu.le, useTime, div_mul_cancel₀ _ hd.ne']

end QuantumLearning.FifthSearch

end

end Papers.quantum_learning_and_measurement
