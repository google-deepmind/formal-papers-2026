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

public import Papers.quantum_learning_and_measurement.ReceiverGain

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A strict advantage over compulsory storage, by integer comparison
-/

noncomputable section
namespace QuantumLearning.Receiver

open GuardedPhase


theorem gain_pos : 0 < gain :=
  div_pos (div_pos (div_pos (Nat.cast_pos.mpr spread_pos) (by norm_num)) size_pos)
    (normalizer_pos ratios_pos _)

theorem gain_bound :
    (26:ℝ)/25 * upper < gain ^ 2 := by
  have hr : 26*(upper:ℝ)*200^2*199*201^200 < (spread:ℝ)*9801*200^200*25 := by
    exact_mod_cast comparison
  have hx : (26:ℝ)/25 * upper * ((201:ℝ)/200)^200 <
      (spread:ℝ)/200 ^ 2 / costRatio := by
    rw [div_pow, costRatio]
    field_simp
    linarith only [hr]
  have hs : 0 < (spread : ℝ) := Nat.cast_pos.mpr spread_pos
  have hi : (spread / 200 / size : ℝ)^2 = (spread:ℝ)/200 ^ 2 / costRatio := by
    rw [div_pow,div_pow,size_sq]
    have hc := costRatio_pos
    field_simp
  rw [gain,div_pow,hi,lt_div_iff₀ (pow_pos (normalizer_pos ratios_pos _) 2)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left norm_bound (by positivity)) hx

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
