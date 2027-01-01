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

public import Papers.quantum_learning_and_measurement.ReceiverFive
public import Papers.quantum_learning_and_measurement.ReceiverSingle
public import Papers.quantum_learning_and_measurement.ReceiverEqual

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Precision of a selected five-readout schedule against arbitrary feedback
-/

noncomputable section
namespace QuantumLearning.Receiver

/-- Abbreviation for `Report template`. -/
abbrev Stored := Report template
/-- Abbreviation for `TimedFixed (99/100) template [200]`. -/
abbrev FinalOnly := TimedFixed (99/100) template [200]
/-- Abbreviation for `TimedFixed (99/100) template [40,40,40,40,40]`. -/
abbrev EqualFifths := TimedFixed (99/100) template [40,40,40,40,40]
/-- Abbreviation for `TimedFixed (99/100) template [46,38,33,37,46]`. -/
abbrev Five := TimedFixed (99/100) template [46,38,33,37,46]
/-- `fiveLow` is given by `19374323069058`. -/
def fiveLow : ℕ := 19374323069058
/-- `fiveHigh` is given by `19374323087629`. -/
def fiveHigh : ℕ := 19374323087629

theorem five_times : [46,38,33,37,46].map (fun k : ℕ => 500*k) =
    [23000,19000,16500,18500,23000] := by decide +kernel

theorem fixed_five : Bracket Five location fiveLow fiveHigh := five_bracket

theorem stored_limit : Ceiling Stored location upper := by
  intro f s hf hs
  simpa only [one_pow] using template_upper hf hs

theorem stored_high : upper*units16^2 ≤ (fiveHigh*lowScale)^2 := by decide +kernel

theorem Ceiling.increase {P : Experiments} {fit : Point} {a b : ℝ}
    (h : Ceiling P fit a) (h0 : 0 ≤ a) (h1 : a ≤ b) : Ceiling P fit b := by
  intro f s hf hs
  have he := h f s hf hs
  have hn : 0 ≤ s - f (residual fit) 0 ^ 2 := by
    by_contra! ht
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg ht.le h0)) (zero_lt_one.trans_le he)
  exact he.trans (mul_le_mul_of_nonneg_left h1 hn)

theorem stored_bracket : Bracket Stored location fiveLow fiveHigh := by
  obtain ⟨f,s,hf,hs,h⟩ := fixed_five.lower
  exact ⟨⟨f,s,fixed_report hf,hs,h⟩,stored_limit.increase (Nat.cast_nonneg _)
    (to_upper units16_pos stored_high)⟩

theorem stored_endpoints :
    (19374323069058:ℝ) / 10000000000000000 ≤ normalized Stored location ∧
    normalized Stored location ≤ (19374323087629:ℝ) / 10000000000000000 := by
  simpa only [fiveLow,fiveHigh,units16,Nat.cast_ofNat] using stored_bracket.normalized_bounds

theorem fixed_single : Bracket FinalOnly singleTiming.fit 7609304119506 7609304129055 :=
  single_bracket

theorem fixed_equal : Bracket EqualFifths equalTiming.fit 19284319126309 19284319154326 :=
  equal_bracket

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
