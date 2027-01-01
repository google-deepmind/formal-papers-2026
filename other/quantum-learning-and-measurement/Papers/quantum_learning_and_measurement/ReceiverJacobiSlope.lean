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

public import Papers.quantum_learning_and_measurement.ReceiverJacobiChecks

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Relative response of the exact nominal five-block experiment
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust.Jacobi




/-- `gainLo` is given by `172845549/10^11`. -/
def gainLo : ℝ := 172845549/10^11
/-- `gainHi` is given by `172845561/10^11`. -/
def gainHi : ℝ := 172845561/10^11

theorem scalar_limits :
    gainLo * top < sumAll lo rows limits ∧
      sumAll hi rows limits < gainHi * low^2 := by
  norm_num [sumAll,rows,limits,lo,hi,unit,Row.left,Row.right,Row.lower,Row.upper,
    visibility,List.zipWith,gainLo,gainHi,top,low]

theorem response {w : Fit} (hw : Window storeFit.center storedRadius w)
    (he : best Stored location = planValue w selected) (v : ℝ) :
    gainLo * planValue w selected < offset w (atlas v) ∧
      offset w (atlas v) < gainHi * planValue w selected := by
  have hp : List.Forall₂ (Envelope w) rows (grouped (atlas v)) := by
    rw [selected_group]; exact certified hw
  obtain ⟨ha,hb⟩ := offset_bounds hw window_ok hp
  have hh := pow_pos reference_pos 2
  refine ⟨lt_of_lt_of_le ?_ ha,lt_of_le_of_lt hb ?_⟩
  · calc
      _ ≤ gainLo * (top*reference^2) :=
        mul_le_mul_of_nonneg_left (plan_ceiling he) (by norm_num [gainLo])
      _ < _ := by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right scalar_limits.1 hh
  · calc
      _ < gainHi * low^2 * reference^2 := mul_lt_mul_of_pos_right scalar_limits.2 hh
      _ = gainHi * (low*reference)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (five_lower w) (by norm_num [gainHi])

theorem changed_slope {w : Fit} (hw : Window storeFit.center storedRadius w)
    (he : best Stored location = planValue w selected) (v : ℝ) :
    1 + gainLo < total w (atlas v) / planValue w selected ∧
      total w (atlas v) / planValue w selected < 1 + gainHi := by
  obtain ⟨a,b⟩ := response hw he v
  rw [lt_div_iff₀ (selected_pos _),div_lt_iff₀ (selected_pos _),total]
  constructor <;> linarith only [a,b]

end QuantumLearning.Receiver.Robust.Jacobi


end

end Papers.quantum_learning_and_measurement
