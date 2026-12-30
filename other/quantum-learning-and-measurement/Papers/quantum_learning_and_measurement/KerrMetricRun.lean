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

public import Papers.quantum_learning_and_measurement.KerrTurnTime

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Checking the 4,040-step results against the recorded times and the exact turning radii
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Timing

open Set Filter Topology
open MeasureTheory
open scoped Real

/-- `close` is given by `0 < reference ∧ |observed-reference|/reference < tolerance`. -/
def close (observed reference tolerance : ℝ) :=
  0 < reference ∧ |observed-reference|/reference < tolerance

/-- Five comparisons of stored decimals from the two integration methods. -/
theorem final_time_differences :
    close 222416.4362217615 222416.43618609707 (1.84/10^10) ∧
    close 222419.74905184808 222419.74901103432 (1.84/10^10) ∧
    close 110581.4484669155 110581.44846692724 (1.84/10^10) ∧
    close 110581.44870762383 110581.44870762982 (1.84/10^10) ∧
    close 110581.44870762383 110581.44870762982 (1.84/10^10) := by
  norm_num [close,abs_of_nonneg,abs_of_nonpos]

theorem turn_brackets :
    turn 6 ∈ Ioo 16.2739260375673 16.2739260375674 ∧
    turn (-6) ∈ Ioo 15.0091596750294 15.0091596750295 := by
  have bounds (l a b : ℝ) (h : 0 < discr l) (hb : 0 < 4*b-l^2)
      (hl : (4*a-l^2)^2 < discr l) (hu : discr l < (4*b-l^2)^2) :
      turn l ∈ Ioo a b := by
    have hs := Real.sq_sqrt h.le
    have hp := Real.sqrt_nonneg (discr l)
    have ht₁ : 4*a-l^2 < Real.sqrt (discr l) := by nlinarith only [hp,hl,hs]
    have ht₂ : Real.sqrt (discr l) < 4*b-l^2 := by nlinarith only [hb,hu,hs]
    unfold turn
    constructor <;> linarith only [ht₁,ht₂]
  constructor <;> apply bounds <;> norm_num [discr,spin]

/-- The periapsis comparison uses the exact Kerr roots, independently of the quadrature. -/
theorem final_turn_differences :
    |16.273926037458327 - turn 6| < 1.3/10^10 ∧
    |15.00915967490821 - turn (-6)| < 1.3/10^10 := by
  obtain ⟨⟨hl,hu⟩,⟨hl',hu'⟩⟩ := turn_brackets
  refine ⟨abs_lt.mpr ⟨?_,?_⟩,abs_lt.mpr ⟨?_,?_⟩⟩ <;> linarith only [hl,hu,hl',hu']

end QuantumLearning.Tidal.Flow.Timing


end

end Papers.quantum_learning_and_measurement
