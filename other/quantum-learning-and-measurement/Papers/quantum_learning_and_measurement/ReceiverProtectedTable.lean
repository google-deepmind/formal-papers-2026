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

public import Papers.quantum_learning_and_measurement.ReceiverFractionCheck
public import Papers.quantum_learning_and_measurement.ReceiverFeasible
public import Papers.quantum_learning_and_measurement.ReceiverBest
public import Papers.quantum_learning_and_measurement.ReceiverCeiling

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Protected precision with two unknown background components
-/

noncomputable section
namespace QuantumLearning.Receiver


/-- Abbreviation for `Protocol 200 template`. -/
abbrev Protected := Protocol 200 template
/-- Abbreviation for `Protocol 199 template`. -/
abbrev HasCut := Protocol 199 template

theorem Achieves.feasible {a : ℝ} (ha : Achieves a) (fit : Point) :
    a^2 ∈ informationSet Protected fit := by
  obtain ⟨f,h,hc,h0⟩ := ha.protocol
  exact ⟨f,_,h,hc,by simp [h0]⟩

theorem protected_attainable :
    ∃ a : ℝ, Achieves a ∧ precisionAt left17 units17 ≤ a^2 := by
  obtain ⟨a,ha,hs⟩ := realize_corrected corrected_input corrected_scale corrected_positive
    corrected_center corrected_valid
  have hcheck := protected_left_check
  refine ⟨a, ha, ?_⟩
  apply scaled_gain (L := left17) (D := units17)
    (C := controlScale ^ 2 * totalCost controlScale correctedEntries)
    (W := correctedSignal ^ 2 * (scaledCost controlScale) ^ 200) units17_pos
    (Nat.mul_pos (pow_pos corrected_scale 2) (cost_pos correctedEntries corrected_scale))
  · with_reducible exact hcheck
  push_cast
  exact hs

theorem protected_range :
    precisionAt left17 units17 ≤ best Protected protectedFit ∧
    best Protected protectedFit ≤ (protectedCeiling : ℝ) ∧
    (protectedCeiling : ℝ) ≤ precisionAt right17 units17 := by
  have hc : Ceiling Protected protectedFit protectedCeiling :=
    fun _ _ => all_protected
  obtain ⟨a,ha,hl⟩ := protected_attainable
  have hu : 0 ≤ (protectedCeiling:ℝ) := Nat.cast_nonneg _
  exact ⟨hl.trans (hc.le_best hu (ha.feasible _)),hc.best_le hu,
    to_upper units17_pos protected_right_check⟩

theorem internal_cut :
    best HasCut protectedFit ≤ precisionAt cut17 units17 ∧
    best HasCut protectedFit < best Protected protectedFit := by
  have hc : Ceiling HasCut protectedFit cutCeiling := fun _ _ => protected_cut
  have h := (hc.best_le (Nat.cast_nonneg _)).trans (to_upper units17_pos protected_cut_check)
  exact ⟨h,lt_of_le_of_lt h ((precision_lt units17_pos protected_gap_check).trans_le
    protected_range.1)⟩

theorem protected_endpoints :
    (197843810502303:ℝ)/100000000000000000 ≤ normalized Protected protectedFit ∧
    normalized Protected protectedFit ≤ (197843810502304:ℝ)/100000000000000000 ∧
    normalized HasCut protectedFit ≤ (197450153181512:ℝ)/100000000000000000 := by
  have h1 := le_normalized units17_pos protected_range.1
  have h2 := normalized_le units17_pos (protected_range.2.1.trans protected_range.2.2)
  have h3 := normalized_le units17_pos internal_cut.1
  simpa only [left17,right17,cut17,units17,Nat.cast_ofNat] using And.intro h1 (And.intro h2 h3)

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
