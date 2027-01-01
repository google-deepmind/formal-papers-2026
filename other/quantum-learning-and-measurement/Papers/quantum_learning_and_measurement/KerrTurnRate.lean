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

public import Papers.quantum_learning_and_measurement.KerrReciprocalRoot

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A pair of elementary bounds for the regularized turning trajectory
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Timing

open Set Filter Topology
open MeasureTheory
open scoped Real

/-- `comparison` is given by `Real.sqrt 2 * (swing l x + inner l / 2 + k * inner l ^ 2 / swing l
x)`. -/
def comparison (l k x : ℝ) :=
  Real.sqrt 2 * (swing l x + inner l / 2 + k * inner l ^ 2 / swing l x)

variable {l : ℝ}

theorem roots_sum (h : incoming l) : turn l + inner l = 18 := by
  rcases h with rfl|rfl <;> unfold turn inner <;> ring

theorem inner_bounds (h : incoming l) : 0 < inner l ∧ inner l < 3 := by
  have hs := roots_sum h
  have ht : turn l < 17 := by
    rcases h with rfl|rfl
    · linarith only [exact_turns.1.2]
    · linarith only [exact_turns.2.2]
  exact ⟨by linarith only [ht,hs],(roots_order h).1⟩

theorem ratio_bounds (h : incoming l) (x : ℝ) :
    0 ≤ inner l / swing l x ∧ inner l / swing l x ≤ 1/5 := by
  have hr := (swing_pos h x).1
  refine ⟨div_nonneg (inner_bounds h).1.le hr.le,(div_le_iff₀ hr).mpr ?_⟩
  unfold swing
  linarith only [(inner_bounds h).2,(roots_order h).2.2.1,sq_nonneg x]

theorem swing_weight (h : incoming l) (x : ℝ) :
    weight l x = Real.sqrt 2 * swing l x * amp (inner l / swing l x) := by
  obtain ⟨hr,hd⟩ := swing_pos h x
  have hy : inner l / swing l x < 1 := by linarith only [(ratio_bounds h x).2]
  have ha : 0 ≤ amp (inner l / swing l x) := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ (weight_pos h x).le (by positivity)).mp
  unfold weight
  rw [Real.sq_sqrt (by positivity),mul_pow,mul_pow,Real.sq_sqrt (by norm_num),amp_sq hy]
  rw [show 1-inner l/swing l x = (swing l x-inner l)/swing l x by field_simp]
  field_simp

theorem comparison_form (h : incoming l) (k x : ℝ) :
    comparison l k x = Real.sqrt 2 * swing l x * approxRoot k (inner l / swing l x) := by
  have hr := (swing_pos h x).1
  unfold comparison approxRoot
  field_simp

theorem swing_bounds (h : incoming l) (x : ℝ) :
    comparison l (3/8) x ≤ weight l x ∧ weight l x ≤ comparison l (1/2) x := by
  rw [swing_weight h,comparison_form h,comparison_form h]
  have hp := (swing_pos h x).1
  obtain ⟨ha,hb⟩ := ratio_bounds h x
  obtain ⟨hc,hd⟩ := scatter_root ha hb
  exact ⟨mul_le_mul_of_nonneg_left hc (by positivity),mul_le_mul_of_nonneg_left hd (by positivity)⟩

end QuantumLearning.Tidal.Flow.Timing


end

end Papers.quantum_learning_and_measurement
