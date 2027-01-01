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

public import Papers.quantum_learning_and_measurement.PaperAuditFifthCredit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Multiplying the sharper site bounds
-/

noncomputable section
namespace QuantumLearning.Fifth

open Finset Matrix _root_.Papers.quantum_learning_and_measurement.Phase WordBinary
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


variable {T u w Y : ℝ}
theorem charge_mono (ht : T ≤ 1) (h₀ : 0 ≤ T)
    (hu : 0 ≤ u) (hle : u ≤ w) (hw : w < 1) : charge T u ≤ charge T w := by
  have h₁ := sub_pos.mpr hw
  have h₂ := sub_pos.mpr (hle.trans_lt hw)
  have hm : u / (1-u) ≤ w / (1-w) := by
    rw [div_le_div_iff₀ h₂ h₁]
    linarith only [hle]
  have hd : 0 ≤ 1 - 8/25 * T^2 := by linarith [pow_le_one₀ h₀ ht (n := 2)]
  have idn (v : ℝ) (h : 0 < 1 - v) :
      charge T v = (1-8/25*T^2) * (v / (1-v)) + (8/25*T^2) * (v + v^2) := by
    unfold charge
    field_simp
    ring
  rw [idn u h₂, idn w h₁]
  exact add_le_add (mul_le_mul_of_nonneg_left hm hd)
    (mul_le_mul_of_nonneg_left (add_le_add hle (pow_le_pow_left₀ hu hle 2)) (by positivity))

/-- `portion` is given by `(7/16 + Y) / (1 + (7/16 + Y))`. -/
def portion (Y : ℝ) := (7/16 + Y) / (1 + (7/16 + Y))
/-- `penalty` is given by `1 + 7/16 - (7/16)/v`. -/
def penalty (v : ℝ) := 1 + 7/16 - (7/16)/v
/-- `rebate` is given by `8/25 * penalty v * (1-v)^2`. -/
def rebate (v : ℝ) := 8/25 * penalty v * (1-v)^2

theorem range_portion (hy : 0 ≤ Y) : 7/23 ≤ portion Y ∧ portion Y < 1 := by
  unfold portion
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    linarith

theorem penalty_nonneg {v : ℝ} (hv : 7 / 23 ≤ v) : 0 ≤ penalty v := by
  rw [penalty, sub_nonneg, div_le_iff₀ (by linarith : 0 < v)]
  linarith only [hv]

theorem total_charge (T : ℝ) (hy : 0 ≤ Y) :
    charge T (1-portion Y) * Y = penalty (portion Y) - rebate (portion Y) * T^2 := by
  have hv : 0 < portion Y := by linarith [(range_portion hy).1]
  have he : (1 - portion Y) / portion Y * Y = penalty (portion Y) := by
    unfold penalty portion
    field_simp
    ring
  rw [charge, sub_sub_cancel, rebate, ← he]
  ring

theorem product_discount {ι : Type} [Fintype ι] {c d : ι → ℂ}
    (ht : 0 < T) (ht' : T ≤ 1)
    (h : ∀ i, Pair (c i) (d i)) (ha : ∀ i, Adjusted (price T) (c i) (d i))
    (hu : 0 < u) (hw : u ≤ 1 - portion (loss c)) :
    totalN u c d ≤ Real.exp (penalty (portion (loss c)) - rebate (portion (loss c)) * T^2) := by
  have hy := loss_nonneg h
  have hw' : 1 - portion (loss c) < 1 := by linarith [(range_portion hy).1]
  have hu' := hw.trans_lt hw'
  rw [← total_charge T hy, loss, Finset.mul_sum, Real.exp_sum]
  refine prod_le_prod₀ (fun i _ => zero_le_one.trans ((h i).one_le _)) fun i _ => ?_
  exact (slot_upper ht ht' hu hu' (h i) (ha i)).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (charge_mono ht' ht.le hu.le hw hw') (h i).loss))

end QuantumLearning.Fifth
end

end Papers.quantum_learning_and_measurement
