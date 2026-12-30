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

public import Papers.quantum_learning_and_measurement.ReceiverScale

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Converting integer information bounds to the scale of the paper
-/

noncomputable section
namespace QuantumLearning.Receiver


/-- `precisionAt` is given by `((L:ℝ)*reference / D)^2`. -/
def precisionAt (L D : ℕ) := ((L:ℝ)*reference / D)^2

variable {L D U C W : ℕ} {a : ℝ}

theorem precisionAt_pos (hl : 0 < L) (hd : 0 < D) : 0 < precisionAt L D :=
  pow_pos (div_pos (mul_pos (Nat.cast_pos.mpr hl) reference_pos) (Nat.cast_pos.mpr hd)) 2

theorem to_upper (hd : 0 < D) (hu : U * D ^ 2 ≤ (L * lowScale) ^ 2) : (U:ℝ) ≤ precisionAt L D := by
  rw [precisionAt, div_pow, le_div_iff₀ (by positivity)]
  apply le_trans (b := ((L:ℝ)*lowScale)^2)
  · exact_mod_cast hu
  · exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left scale_bounds.1 (Nat.cast_nonneg _)) 2

theorem below_high (D L : ℕ) :
    precisionAt L D ≤ ((L:ℝ)*highScale / D)^2 := by
  apply pow_le_pow_left₀
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) reference_pos.le) (Nat.cast_nonneg _)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left scale_bounds.2
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem to_lower (hd : 0 < D) (hc : 0 < C) (ht : (L * highScale) ^ 2 * C ≤ W * D ^ 2) :
    precisionAt L D ≤ (W:ℝ) / C := by
  apply le_trans (below_high D L)
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast ht

theorem scaled_gain (hd : 0 < D) (hc : 0 < C) (ht : (L * highScale) ^ 2 * C ≤ W * D ^ 2)
    (ha : a ^ 2 = (W : ℝ) / C) : precisionAt L D ≤ a^2 := by
  rw [ha]
  exact to_lower hd hc ht

theorem precision_lt {p q : ℕ} (hd : 0 < D) (hp : p < q) :
    precisionAt p D < precisionAt q D := by
  apply pow_lt_pow_left₀ _ _ (by decide : (2:ℕ) ≠ 0)
  · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hp)
      reference_pos) (Nat.cast_pos.mpr hd)
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) reference_pos.le) (Nat.cast_nonneg _)

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
