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

public import Papers.quantum_learning_and_measurement.ReceiverTariff

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A checked ceiling on the largest normalized phase coefficient
-/

noncomputable section
namespace QuantumLearning.Receiver

open GuardedPhase

variable {T J x w : ℕ}

theorem mass_pos (ht : 0 < T) (hq : quote T J x w = true) : 0 < mass T w := by
  have he := of_decide_eq_true ((Bool.and_eq_true _ _).mp hq).1
  exact div_pos (Nat.cast_pos.mpr he) (Nat.cast_pos.mpr ht)

theorem peak_interior (ht : 0 < T) (hw : ¬high T w)
    (hi : x ^ 2 * T ^ 2 * 9801 ≤ J * 199 * w * (T - w)) :
    (x:ℝ)^2 * cap costRatio (mass T w)^2 ≤ (J:ℝ) * mass T w ^ 2 := by
  have hp : 0 < (T:ℝ) := Nat.cast_pos.mpr ht
  have hs : 0 < (T:ℝ)-w := sub_pos.mpr (by exact_mod_cast weight_lt hw)
  have hh : (x:ℝ)^2*T^2*9801 ≤ (J:ℝ)*199*w*(T-w) := by
    have e : (x:ℝ)^2*T^2*9801 ≤ (J:ℝ)*199*w*((T-w : ℕ):ℝ) := by exact_mod_cast hi
    rwa [Nat.cast_sub (weight_lt hw).le] at e
  rw [interior_eq ht hw,mass]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) w)]

theorem peak_local (ht : 0 < T) (hq : quote T J x w = true) :
    (x:ℝ) * cap costRatio (mass T w) ≤ Real.sqrt J * mass T w := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (mass_pos ht hq).le)
  rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hc := ((Bool.and_eq_true _ _).mp hq).2
  by_cases hw : high T w
  · rw [ite_eq_left hw,decide_eq_true_eq] at hc
    rw [cap,ite_eq_left ((mass_high ht).mpr hw),mass]
    have hp : 0 < (T:ℝ) := Nat.cast_pos.mpr ht
    field_simp
    exact_mod_cast hc
  · rw [ite_eq_right hw,decide_eq_true_eq] at hc
    exact peak_interior ht hw hc

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
