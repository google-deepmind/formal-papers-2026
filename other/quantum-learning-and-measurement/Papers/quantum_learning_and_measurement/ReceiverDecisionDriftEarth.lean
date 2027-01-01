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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionDriftTable
public import Papers.quantum_learning_and_measurement.ReceiverDecisionSignEarth

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The phase available when every foreground column is fitted
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift

open Set Filter Topology
open scoped RealInnerProductSpace Real


/-- `recordLo` is given by `324465973718708005873165118832`. -/
def recordLo : ℕ := 324465973718708005873165118832
/-- `recordHi` is given by `324465973718708005873165120032`. -/
def recordHi : ℕ := 324465973718708005873165120032

theorem reference_bound :
    (recordLo:ℝ) ≤ base fine ∧ base fine ≤ (recordHi:ℝ) := by
  let s := run fitOffset400 fine testsOffset400
  have ht : s.ok = true ∧ s.baseLo = recordLo ∧ s.baseHi = recordHi := by
    decide +kernel
  have hr := run_valid (p := fitOffset400) (by decide +kernel) ht.1
  rw [← ht.2.1,← ht.2.2]
  exact ⟨hr.baseLo,hr.baseHi⟩

/-- `finput` is given by `signal fine unitAction`. -/
def finput := signal fine unitAction
/-- `full` is given by `space curvature fine unitAction`. -/
def full := space curvature fine unitAction

theorem record_norm :
    509725868464310834/10^49 < ‖finput‖ ∧ ‖finput‖ < 509725868464310836/10^49 := by
  rw [finput,init_norm _ unit_pos.le]
  obtain ⟨a,b⟩ := reference_bound
  have hx := mul_le_mul_of_nonneg_left a unit_pos.le
  have hy := mul_le_mul_of_nonneg_left b unit_pos.le
  unfold recordLo at hx
  unfold recordHi at hy
  push_cast at hx hy
  exact ⟨by linarith only [hx,unit_bounds.1],by linarith only [hy,unit_bounds.2]⟩

theorem full_phase :
    377686316/10^47 < Metric.infDist finput (full : Set _) ∧
    Metric.infDist finput (full : Set _) < 377686327/10^47 := by
  obtain ⟨a,b⟩ := metric unit_pos bracketCurvature400
  change frac _ * ‖finput‖ ≤ Metric.infDist finput (full : Set _) at a
  change Metric.infDist finput (full : Set _) ≤ frac _ * ‖finput‖ at b
  unfold frac places at a b
  push_cast at a b
  exact ⟨by linarith only [a,record_norm.1],by linarith only [b,record_norm.2]⟩

end QuantumLearning.Receiver.Decision.Drift


end

end Papers.quantum_learning_and_measurement
