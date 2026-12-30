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

public import Papers.quantum_learning_and_measurement.ReceiverRefine

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform exclusion at the high-precision fit
-/

noncomputable section
namespace QuantumLearning.Receiver


theorem value_at_store : planValue storeFit.center selected ≤ storeCeiling := by
  have hu := plan_upper selected_proper (store_input.trans selected_inputs.symm) store_all
  rw [store_end] at hu
  simpa [origin] using hu

theorem alternate_focus {gs : List (List Panel)} (h : Proper gs)
    (ht : gs.flatten = template) (hh : gs.map List.length ≠ [46, 38, 33, 37, 46]) :
    planValue storeFit.center gs ≤ (focusCeiling:ℝ) := by
  have hu := detour_upper h (focus_input.trans ht.symm) focus_all focus_named
    (by rfl) (by rwa [focus_lengths])
  rw [focus_end,Nat.cast_add] at hu
  exact le_of_add_le_add_left hu

theorem refined_gap :
    inflate storedWeight focusCeiling (200*(12*(storedRadius:ℝ))) < precisionAt fiveLow units16 :=
  envelope_lt (by decide) units16_pos (by decide +kernel)

theorem refined_exclusion {w : Fit} (h : Window storeFit.center storedRadius w)
    {gs : List (List Panel)} (hg : Proper gs) (ht : gs.flatten = template) (hne : gs ≠ selected) :
    planValue w gs < planValue w selected := by
  have he : gs.map List.length ≠ [46,38,33,37,46] := fun hlen =>
    hne (same_groups (ht.trans selected_inputs.symm) (hlen.trans selected_lengths.symm))
  have hu := alternate_focus hg ht he
  have hd := plan_drift h stored_weight_pos gs
  rw [ht,template_size,Nat.cast_ofNat] at hd
  exact lt_of_le_of_lt (hd.trans (price_increase stored_weight_pos hu))
    (refined_gap.trans_le (selected_lower w))

theorem refined_ceiling {w : Fit} (h : Window storeFit.center storedRadius w) :
    Ceiling Stored location (planValue w selected) :=
  uniform_upper w (fun _ hg ht hn => (refined_exclusion h hg ht hn).le)


end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
