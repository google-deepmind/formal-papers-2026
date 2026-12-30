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

public import Papers.quantum_learning_and_measurement.ReceiverPrecision
public import Papers.quantum_learning_and_measurement.ReceiverCompetition
public import Papers.quantum_learning_and_measurement.ReceiverProtectedTable

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Three precision ratios for the stated finite field
-/

noncomputable section
namespace QuantumLearning.Receiver


theorem five_over_single {P : Experiments} (h : Bracket P location fiveLow fiveHigh) :
    648280845/100000000 < best P location / best FinalOnly singleTiming.fit ∧
    best P location / best FinalOnly singleTiming.fit < 648280849/100000000 := by
  have hy := fixed_single.bounds
  have hp := (precisionAt_pos (by decide) units16_pos).trans_le hy.1
  have h1 := ratio_lower (p := 648280845) (q := 100000000) units16_pos units16_pos
    (by decide) (by decide +kernel) h.bounds.1 hy.2 hp
  have h2 := ratio_upper (p := 648280849) (q := 100000000) units16_pos units16_pos
    (by decide) (by decide) (by decide +kernel) h.bounds.2 hy.1 hp
  simpa only [Nat.cast_ofNat] using And.intro h1 h2

theorem five_over_equal {P : Experiments} (h : Bracket P location fiveLow fiveHigh) :
    100935619/100000000 < best P location / best EqualFifths equalTiming.fit ∧
    best P location / best EqualFifths equalTiming.fit < 100935621/100000000 := by
  have hy := fixed_equal.bounds
  have hp := (precisionAt_pos (by decide) units16_pos).trans_le hy.1
  have h1 := ratio_lower (p := 100935619) (q := 100000000) units16_pos units16_pos
    (by decide) (by decide +kernel) h.bounds.1 hy.2 hp
  have h2 := ratio_upper (p := 100935621) (q := 100000000) units16_pos units16_pos
    (by decide) (by decide) (by decide +kernel) h.bounds.2 hy.1 hp
  simpa only [Nat.cast_ofNat] using And.intro h1 h2

theorem protected_over_stored {P : Experiments} (h : Bracket P location fiveLow fiveHigh) :
    10427780009/10000000000 < best Protected protectedFit / best P location ∧
    best Protected protectedFit / best P location < 10427780030/10000000000 := by
  have hx := protected_range
  have hy := h.bounds
  have hp := (precisionAt_pos (by decide) units16_pos).trans_le hy.1
  have h1 := ratio_lower (p := 10427780009) (q := 10000000000) units17_pos units16_pos
    (by decide) (by decide +kernel) hx.1 hy.2 hp
  have h2 := ratio_upper (p := 10427780030) (q := 10000000000) units17_pos units16_pos
    (by decide) (by decide) (by decide +kernel) (hx.2.1.trans hx.2.2) hy.1 hp
  simpa only [Nat.cast_ofNat] using And.intro h1 h2

theorem optimized_gains :
    648280845/100000000 < best Stored location / best FinalOnly singleTiming.fit ∧
    best Stored location / best FinalOnly singleTiming.fit < 648280849/100000000 ∧
    100935619/100000000 < best Stored location / best EqualFifths equalTiming.fit ∧
    best Stored location / best EqualFifths equalTiming.fit < 100935621/100000000 ∧
    10427780009/10000000000 < best Protected protectedFit / best Stored location ∧
    best Protected protectedFit / best Stored location < 10427780030/10000000000 :=
  ⟨(five_over_single stored_bracket).1,(five_over_single stored_bracket).2,
    (five_over_equal stored_bracket).1,(five_over_equal stored_bracket).2,
    protected_over_stored stored_bracket⟩

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
