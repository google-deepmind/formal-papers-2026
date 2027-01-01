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

public import Papers.quantum_learning_and_measurement.ReceiverOther

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The specified five lengths beat every different fixed timing
-/

noncomputable section
namespace QuantumLearning.Receiver


theorem alternative_value {gs : List (List Panel)} (h : Proper gs)
    (ht : gs.flatten = template) (hh : gs.map List.length ≠ [46, 38, 33, 37, 46]) :
    planValue location.center gs ≤ (detourCeiling:ℝ) := by
  have hu := detour_upper h (detour_input.trans ht.symm) detour_all detour_named
    (by rfl) (by rwa [lengths_named])
  rw [detour_end,Nat.cast_add] at hu
  exact le_of_add_le_add_left hu

/-- `Alternative` is given by `∃ sizes, sizes ≠ [46,38,33,37,46] ∧ TimedFixed (99/100) template
sizes f s`. -/
def Alternative (f : Direction → ℝ → ℝ) (s : ℝ) :=
  ∃ sizes, sizes ≠ [46,38,33,37,46] ∧ TimedFixed (99/100) template sizes f s

theorem alternative_ceiling : Ceiling Alternative location detourCeiling := by
  rintro f s ⟨lens,hl,gs,hg,hs,h⟩ hc
  have hb := alternative_value h.proper hg (by rwa [hs])
  obtain ⟨_,a,hd,hu⟩ := (h.directional location.center).weaken hb
  have he : a = 1 := by simpa [probe] using hd.unique (hc (probe location.center))
  rw [he,one_pow] at hu
  exact hu

theorem alternative_best :
    best Alternative location ≤ precisionAt otherHigh units16 :=
  (alternative_ceiling.best_le (Nat.cast_nonneg _)).trans (to_upper units16_pos detour_scale)

theorem alternative_normalized :
    normalized Alternative location ≤ 19374320143634 / 10000000000000000 := by
  simpa only [otherHigh,units16,Nat.cast_ofNat] using normalized_le units16_pos alternative_best

theorem unique_fixed {lens : List ℕ} (h : lens ≠ [46, 38, 33, 37, 46]) :
    best (TimedFixed (99/100) template lens) location < best Five location := by
  have hc : Ceiling (TimedFixed (99/100) template lens) location detourCeiling :=
    fun f s he => alternative_ceiling f s ⟨lens,h,he⟩
  have hu := (hc.best_le (Nat.cast_nonneg _)).trans (to_upper units16_pos detour_scale)
  exact lt_of_le_of_lt hu ((precision_lt units16_pos detour_smaller).trans_le fixed_five.bounds.1)

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
