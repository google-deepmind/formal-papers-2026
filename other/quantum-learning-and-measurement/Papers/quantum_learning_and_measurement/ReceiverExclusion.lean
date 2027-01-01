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

public import Papers.quantum_learning_and_measurement.ReceiverSelected
public import Papers.quantum_learning_and_measurement.ReceiverDrift
public import Papers.quantum_learning_and_measurement.ReceiverFractionCheck

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Strict exclusion throughout the two fit windows
-/

noncomputable section
namespace QuantumLearning.Receiver

/-- `storedRadius` is given by `10000000000000000`. -/
def storedRadius : ℕ := 10000000000000000
/-- `protectedRadius` is given by `100000000000000000000`. -/
def protectedRadius : ℕ := 100000000000000000000
/-- `storedWeight` is given by `100000000`. -/
def storedWeight : ℕ := 100000000
/-- `protectedWeight` is given by `3000`. -/
def protectedWeight : ℕ := 3000

theorem stored_radius_pos : 0 < (storedRadius:ℝ) := Nat.cast_pos.mpr (by decide)
theorem protected_radius_pos : 0 < (protectedRadius:ℝ) := Nat.cast_pos.mpr (by decide)
theorem stored_weight_pos : 0 < (storedWeight:ℝ) := Nat.cast_pos.mpr (by decide)
theorem protected_weight_pos : 0 < (protectedWeight:ℝ) := Nat.cast_pos.mpr (by decide)

theorem price_increase {x y k t : ℝ} (hk : 0 < k) (h : x ≤ y) :
    inflate k x t ≤ inflate k y t :=
  add_le_add_left (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1+1/k)) _


theorem stored_window_gap :
    inflate storedWeight detourCeiling (200*(12*(storedRadius:ℝ))) < precisionAt fiveLow units16 :=
  envelope_lt (by decide) units16_pos (by decide +kernel)

theorem protected_window_gap :
    inflate protectedWeight cutCeiling (200*(12*(protectedRadius:ℝ))) < precisionAt left17 units17
        :=
  envelope_lt (by decide) units17_pos (by decide +kernel)

theorem window_exclusion {w : Fit} (h : Window location.center storedRadius w)
    {gs : List (List Panel)} (hg : Proper gs) (ht : gs.flatten = template) (hne : gs ≠ selected) :
    planValue w gs < planValue w selected := by
  have he : gs.map List.length ≠ [46,38,33,37,46] := fun hlen =>
    hne (same_groups (ht.trans selected_inputs.symm) (hlen.trans selected_lengths.symm))
  have hu := alternative_value hg ht he
  have hd := plan_drift h stored_weight_pos gs
  rw [ht,template_size,Nat.cast_ofNat] at hd
  exact lt_of_le_of_lt (hd.trans (price_increase stored_weight_pos hu))
    (stored_window_gap.trans_le (selected_lower w))

theorem window_ceiling {w : Fit} (h : Window location.center storedRadius w) :
    Ceiling Stored location (planValue w selected) :=
  uniform_upper w (fun _ hg ht hn => (window_exclusion h hg ht hn).le)

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
