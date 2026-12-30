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

public import Papers.quantum_learning_and_measurement.PaperFigureTotals
public import Papers.quantum_learning_and_measurement.PaperFigureFloor
public import Papers.quantum_learning_and_measurement.PaperFigureRoof

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact threshold counts for the distribution shown in Figure 3a
-/

noncomputable section
namespace Phase.MemorySchedule.Timing.Figure

open Set Filter Topology
open Phase.MemorySchedule Phase.MemorySchedule.Timing
open scoped BigOperators

lemma from_equal_bounds {a b x c : ℕ} (bnd : a ≤ x ∧ x ≤ b)
    (ha : a = c) (hb : b = c) : x = c :=
  le_antisymm (bnd.2.trans_eq hb) (ha.symm.trans_le bnd.1)

theorem plot_tally : tally plotValues =
    ((0x20002000100010002001900080010001b00610042006500fa018a01e803b30537075c
    * 2 ^ 288 + 0xa110a0f067b0192000b0000000000000000000000000000000000000000000000000000)
    * 2 ^ 288 + 0x2184719693246) :=
  from_equal_bounds squeeze_tally lower_tally upper_tally

lemma decode_counts (l : List ℝ) (hn : l.length = 12870)
    (ht : tally l = ((0x20002000100010002001900080010001b00610042006500fa018a01e803b30537075c
    * 2 ^ 288 + 0xa110a0f067b0192000b0000000000000000000000000000000000000000000000000000)
    * 2 ^ 288 + 0x2184719693246)) :
    above l 2815 = 6505 ∧ above l 2825 = 6215 ∧ above l 4465 = 2 ∧
    above l 4475 = 0 ∧ bulk l = ((0x20002000100010002001900080010001b00610042006500fa
    * 2 ^ 288 + 0x18a01e803b30537075c0a110a0f067b0192000b00000000000000000000000000000000)
    * 2 ^ 288 + 0x0) := by
  have hs : ∀ k, above l k < 65536 := fun k =>
    lt_of_le_of_lt (above_length l k) (by rw [hn]; decide)
  have rep : ((0x20002000100010002001900080010001b00610042006500fa018a01e803b30537075c
    * 2 ^ 288 + 0xa110a0f067b0192000b0000000000000000000000000000000000000000000000000000)
    * 2 ^ 288 + 0x2184719693246) =
      12870 + 65536*(6505 + 65536*(6215 + 65536*(2 + 65536*(0 +
          65536*((0x20002000100010002001900080010001b00610042006500fa
    * 2 ^ 288 + 0x18a01e803b30537075c0a110a0f067b0192000b00000000000000000000000000000000)
    * 2 ^ 288 + 0x0))))) := by
    decide +kernel
  have h₀ := ((tally_structure l).symm.trans ht).trans rep
  have h₁ := (unpair (by rw [hn]; decide) (by decide) h₀).2
  obtain ⟨ha,h₂⟩ := unpair (hs _) (by decide) h₁
  obtain ⟨hb,h₃⟩ := unpair (hs _) (by decide) h₂
  obtain ⟨hc,h₄⟩ := unpair (hs _) (by decide) h₃
  obtain ⟨hd,he⟩ := unpair (hs _) (by decide) h₄
  exact ⟨ha,hb,hc,hd,he⟩

theorem plot_counts :
    above plotValues 2815 = 6505 ∧ above plotValues 2825 = 6215 ∧
    above plotValues 4465 = 2 ∧ above plotValues 4475 = 0 ∧
    bulk plotValues = ((0x20002000100010002001900080010001b00610042006500fa
    * 2 ^ 288 + 0x18a01e803b30537075c0a110a0f067b0192000b00000000000000000000000000000000)
    * 2 ^ 288 + 0x0) :=
  decode_counts plotValues length_plot plot_tally

end Phase.MemorySchedule.Timing.Figure

end

end Papers.quantum_learning_and_measurement
