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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionCircleScales

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A pair of equal pulse weights at each offset from the midpoint
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real

open QuantumLearning.Receiver.Grain

/-- Abbreviation for `Fin 100 × Fin 3`. -/
abbrev Tick := Fin 100 × Fin 3
/-- Abbreviation for `Tick × Bool`. -/
abbrev Times := Tick × Bool

/-- `delay` is given by `250*(2*i.1.val+i.2.val)`. -/
def delay (i : Tick) : ℕ := 250*(2*i.1.val+i.2.val)
/-- `mult` is given by `if i.2.val = 1 then 4 else 1`. -/
def mult (i : Tick) : ℕ := if i.2.val = 1 then 4 else 1
/-- `duration` is given by `500/6 * mult i`. -/
def duration (i : Tick) : ℝ := 500/6 * mult i
/-- `weight` is given by `base * mult i`. -/
def weight (i : Tick) : ℝ := base * mult i
/-- `turn` is given by `2*rate * delay i`. -/
def turn (i : Tick) : ℝ := 2*rate * delay i
/-- `sampleTime` is given by `if k.2 then 50000 + (delay k.1:ℝ) else 50000 - delay k.1`. -/
def sampleTime (k : Times) : ℝ := if k.2 then 50000 + (delay k.1:ℝ) else 50000 - delay k.1

theorem delay_le (i : Tick) : delay i ≤ 50000 := by
  unfold delay
  omega

theorem time_bounds (k : Times) : 0 ≤ sampleTime k ∧ sampleTime k ≤ 100000 := by
  have h : (delay k.1:ℝ) ≤ 50000 := by exact_mod_cast delay_le k.1
  unfold sampleTime
  split <;> constructor <;> linarith only [h,Nat.cast_nonneg (α:=ℝ) (delay k.1)]

theorem weight_pos (i : Tick) : 0 < weight i := by
  exact mul_pos base_positive (Nat.cast_pos.mpr (by unfold mult; split <;> decide))

theorem turn_bounds (i : Tick) : 0 ≤ turn i ∧ turn i ≤ swing := by
  have hr : 0 ≤ rate := le_trans (by norm_num) solar_frequency.1
  have h : (delay i:ℝ) ≤ 50000 := by exact_mod_cast delay_le i
  unfold turn swing
  exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_left h hr]⟩

theorem count_all : (∑ i : Tick, mult i) = 600 := by decide +kernel
theorem count_one : (∑ i : Tick, mult i * delay i) = 15000000 := by decide +kernel
theorem count_three :
    (∑ i : Tick, mult i * (delay i)^3) = 18750000000000000 := by decide +kernel

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
