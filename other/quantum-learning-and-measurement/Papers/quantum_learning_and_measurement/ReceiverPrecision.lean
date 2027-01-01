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

public import Papers.quantum_learning_and_measurement.ReceiverUnits

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Comparing optimal precisions without rounding the field reference
-/

noncomputable section
namespace QuantumLearning.Receiver

variable {p q L D M E : ℕ} {x y : ℝ}


theorem precision_compare (hd : 0 < D) (he : 0 < E) (hq : 0 < q)
    (hc : p * M ^ 2 * D ^ 2 < q * L ^ 2 * E ^ 2) :
    (p:ℝ)/q * precisionAt M E < precisionAt L D := by
  have h : (p:ℝ)*M^2*D^2 < (q:ℝ)*L^2*E^2 := by exact_mod_cast hc
  have hr := reference_pos
  rw [precisionAt,precisionAt]
  field_simp
  linarith only [h]

theorem ratio_lower (hd : 0 < D) (he : 0 < E) (hq : 0 < q)
    (hc : p * M ^ 2 * D ^ 2 < q * L ^ 2 * E ^ 2)
    (hx : precisionAt L D ≤ x) (hy : y ≤ precisionAt M E) (hp : 0 < y) :
    (p:ℝ)/q < x/y := by
  rw [lt_div_iff₀ hp]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hy (by positivity))
    ((precision_compare hd he hq hc).trans_le hx)

theorem ratio_upper (hd : 0 < D) (he : 0 < E) (hq : 0 < q) (hp : 0 < p)
    (hc : q * L ^ 2 * E ^ 2 < p * M ^ 2 * D ^ 2)
    (hx : x ≤ precisionAt L D) (hy : precisionAt M E ≤ y) (h : 0 < y) :
    x/y < (p:ℝ)/q := by
  have hu := precision_compare he hd hp hc
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr hp
  rw [div_lt_div_iff₀ h hq']
  rw [div_mul_eq_mul_div,div_lt_iff₀ hp'] at hu
  calc
    _ ≤ precisionAt L D * q := mul_le_mul_of_nonneg_right hx hq'.le
    _ < (p:ℝ)*precisionAt M E := by rwa [mul_comm, mul_comm (p:ℝ)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hy hp'.le

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
