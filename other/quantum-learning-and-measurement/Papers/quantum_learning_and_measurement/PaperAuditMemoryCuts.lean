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

public import Papers.quantum_learning_and_measurement.ResetBridgeClockObstruction

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# What is lost if no qubit can enter the next call?
-/

noncomputable section
namespace QuantumLearning.Reset.Precision.Clock

open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology QuantumLearning.GuardedPhase
open _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.StopBridge
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


/-- A fresh input on every call. The isolated archive may still be measured. -/
def singles (m : ℕ) : Set (List ℕ) := {List.replicate m 1}

theorem singles_schedule (m : ℕ) : Schedules m (singles m) := by
  refine ⟨Set.singleton_nonempty _, ?_, ?_⟩
  · rintro l (rfl : l = List.replicate m 1)
    simp [List.sum_replicate]
  · rintro l (rfl : l = List.replicate m 1) i hi
    exact (List.eq_of_mem_replicate hi) ▸ Nat.zero_lt_one

theorem singles_weight (m : ℕ) : weight (singles m) = m := by
  simp [singles, weight, best, Declared.cost, duration, List.sum_replicate]

theorem information_cut (m : ℕ) :
    optimum channelSpace X (singles m) 1 = m ∧
      jAll channelSpace m (X 0) (D 0) = (m : ℝ) ^ 2 := by
  rw [schedule_exact (singles_schedule m),singles_weight,all_exact]
  exact ⟨rfl,rfl⟩

theorem contrast_cut (m : ℕ) (hm : 0 < m) :
    archiveValue channelSpace (singles m) (X 0) (X (Real.pi/m)) ≤
      Real.pi / (2 * Real.sqrt m) ∧
    phaseGap m (X 0) (X (Real.pi/m)) branch = 1 := by
  have h : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  constructor
  · have hb := archive_bound (singles_schedule m) hm (Real.pi/m)
    rw [singles_weight,abs_of_pos (by positivity)] at hb
    apply hb.trans_eq
    field_simp
    nlinarith only [Real.sq_sqrt h.le]
  · rw [power_gap, mul_div_cancel₀ _ h.ne',Real.sin_pi_div_two,abs_one]

end QuantumLearning.Reset.Precision.Clock
end

end Papers.quantum_learning_and_measurement
