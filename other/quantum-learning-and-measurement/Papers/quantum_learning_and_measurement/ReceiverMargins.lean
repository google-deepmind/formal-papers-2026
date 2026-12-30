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

public import Papers.quantum_learning_and_measurement.ReceiverSharpWindow
public import Papers.quantum_learning_and_measurement.ReceiverProtectedOptimum
public import Papers.quantum_learning_and_measurement.ReceiverProtectedTable

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two normalized gaps against a different partition
-/

noncomputable section
namespace QuantumLearning.Receiver


/-- `nearK` is given by `37000000`. -/
def nearK : ℕ := 37000000
/-- `farK` is given by `3750`. -/
def farK : ℕ := 3750
/-- `nearGap` is given by `2900000`. -/
def nearGap : ℕ := 2900000
/-- `farGap` is given by `341000000000`. -/
def farGap : ℕ := 341000000000

/-- `detourPrice` is given by `inflate nearK focusCeiling (200*shift storedRadius)`. -/
def detourPrice : ℝ := inflate nearK focusCeiling (200*shift storedRadius)
/-- `splitPrice` is given by `inflate farK cutCeiling (200*shift protectedRadius)`. -/
def splitPrice : ℝ := inflate farK cutCeiling (200*shift protectedRadius)

theorem nearK_pos : 0 < (nearK:ℝ) := Nat.cast_pos.mpr (by decide)
theorem farK_pos : 0 < (farK:ℝ) := Nat.cast_pos.mpr (by decide)

theorem verified_detour : detourPrice < precisionAt (fiveLow-nearGap) units16 := by
  have he : shift storedRadius = ((85000000000000000:ℕ) : ℝ) := by
    norm_num [shift,storedRadius]
  rw [detourPrice,he]
  exact sharp_envelope_lt (by decide) units16_pos (by decide +kernel)

theorem verified_split : splitPrice < precisionAt (left17-farGap) units17 := by
  have he : shift protectedRadius = ((850000000000000000000:ℕ) : ℝ) := by
    norm_num [shift,protectedRadius]
  rw [splitPrice,he]
  exact sharp_envelope_lt (by decide) units17_pos (by decide +kernel)

theorem protected_floor (w : Fit) : precisionAt left17 units17 ≤ fullPrice w := by
  have h := full_price_bound w corrected_scale corrected_input corrected_valid
  rw [centered_rate corrected_center] at h
  change ((correctedSignal:ℝ)*1/controlScale)^2 /
    ((totalCost controlScale correctedEntries:ℝ) / (scaledCost controlScale:ℝ)^200) ≤ _ at h
  apply le_trans _ h
  have hl := to_lower (L := left17) (D := units17)
    (C := controlScale ^ 2 * totalCost controlScale correctedEntries)
    (W := correctedSignal ^ 2 * (scaledCost controlScale) ^ 200) units17_pos
    (Nat.mul_pos (pow_pos corrected_scale 2) (cost_pos correctedEntries corrected_scale))
    (by with_reducible exact protected_left_check)
  push_cast at hl
  apply le_trans hl
  rw [mul_one,div_pow]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_inv]
  exact le_of_eq (by ring)

theorem split_strict (w : Fit) : splitPrice < fullPrice w :=
  verified_split.trans ((precision_lt units17_pos (by decide +kernel :
    left17-farGap < left17)).trans_le (protected_floor w))

theorem detour_bound {w : Fit} (hw : Window storeFit.center storedRadius w)
    {gs : List (List Panel)} (hg : Proper gs) (ht : gs.flatten = template) (hn : gs ≠ selected) :
    planValue w gs ≤ detourPrice := by
  have he : gs.map List.length ≠ [46,38,33,37,46] := fun hlen =>
    hn (same_groups (ht.trans selected_inputs.symm) (hlen.trans selected_lengths.symm))
  have hx := sharp_plan_drift hw nearK_pos gs
  rw [ht,template_size,Nat.cast_ofNat] at hx
  exact hx.trans (price_increase nearK_pos (alternate_focus hg ht he))

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
