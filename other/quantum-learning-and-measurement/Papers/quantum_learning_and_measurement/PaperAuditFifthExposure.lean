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

public import Papers.quantum_learning_and_measurement.PaperAuditFifthVisibility

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An explicit one-qubit exposure for every feasible price
-/

noncomputable section
namespace QuantumLearning.Fifth

open Finset Matrix _root_.Papers.quantum_learning_and_measurement.Phase WordBinary
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


variable {ι : Type} [Fintype ι] {c d : ι → ℂ} {T : ℝ}

/-- `exposure` is given by `price T * portion (loss c) / 2 / ‖∑ i, d i‖`. -/
def exposure (T : ℝ) (c d : ι → ℂ) :=
  price T * portion (loss c) / 2 / ‖∑ i, d i‖

theorem exposure_ok (ht : 0 < T) (ht' : T ≤ 1) (h : ∀ i, Pair (c i) (d i))
    (hs : price T * (7 / 16 + loss c) ≤ 2 * ‖∑ i, d i‖) :
    0 < exposure T c d ∧ exposure T c d ≤ 1 - portion (loss c) ∧
    ‖((exposure T c d : ℝ) : ℂ) * ∑ i, d i‖ = price T * portion (loss c) / 2 := by
  have hy := loss_nonneg h
  have hp := price_pos ht ht'
  have hd : 0 < ‖∑ i, d i‖ := by
    linarith only [hs, show 0 < price T * (7/16 + loss c) by positivity]
  obtain ⟨h₀,h₁⟩ := range_portion hy
  have hv : 0 < portion (loss c) := by linarith
  have hu : 0 < exposure T c d := by unfold exposure; positivity
  refine ⟨hu,?_,?_⟩
  · rw [exposure, div_le_iff₀ hd]
    have he : portion (loss c) = (1 - portion (loss c)) * (7/16 + loss c) := by
      unfold portion
      field_simp
      ring
    conv_lhs => rw [he]
    linarith only [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr h₁.le)]
  · rw [norm_arg hu.le, exposure, div_mul_cancel₀ _ hd.ne']

theorem gap_fifth (ht : 0 < T) (ht' : T ≤ 1)
    (h : ∀ i, Pair (c i) (d i)) (ha : ∀ i, Adjusted (price T) (c i) (d i))
    (hs : price T * (7 / 16 + loss c) ≤ 2 * ‖∑ i, d i‖) :
    T/5 ≤ gap (exposure T c d) c d := by
  obtain ⟨hu,hw,he⟩ := exposure_ok ht ht' h hs
  obtain ⟨hv,hv'⟩ := range_portion (loss_nonneg h)
  have hb := vis_bound ht ht' hv hv'.le
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)] at hb
  have hl := sinh_lower ((exposure T c d : ℂ) * ∑ i, d i)
  rw [he] at hl
  rw [gap_eq h, le_div_iff₀ (totalN_pos h _)]
  exact (mul_le_mul_of_nonneg_left (product_discount ht ht' h ha hu hw)
    (by positivity : 0 ≤ T/5)).trans (hb.trans hl)

end QuantumLearning.Fifth
end

end Papers.quantum_learning_and_measurement
