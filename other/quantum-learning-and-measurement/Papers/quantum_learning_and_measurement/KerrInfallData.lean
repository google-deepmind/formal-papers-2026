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

public import Papers.quantum_learning_and_measurement.KerrExperiment
public import Papers.quantum_learning_and_measurement.KerrTimeBounds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform bounds on the constants of motion up to the example recoil speed
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Timing

open Set Filter Topology
open MeasureTheory
open scoped Real

/-- `binding` is given by `(1-u.e^2)/2`. -/
def binding (u : Momentum) := (1-u.e^2)/2

/-- Fields of `Example` for uniform bounds on the constants of motion up to the example recoil
speed: `bound`, `small`. -/
structure Example (u : Momentum) : Prop extends Drop u where
  /-- `Example.bound` has type `binding u ∈ Icc 0.00000124653 0.00000124654`. -/
  bound : binding u ∈ Icc 0.00000124653 0.00000124654
  /-- `Example.small` has type `carter u ≤ 0.000015`. -/
  small : carter u ≤ 0.000015

theorem binding_bounds {u : Momentum} {g : ℝ} (e : u.e ^ 2 = g / invariant ^ 2)
    (h : g ∈ Icc 1 1.0000000000011) :
    binding u ∈ Icc 0.00000124653 0.00000124654 := by
  have hi := invariant_pos
  have hlo : 1.000001246536576^2 < invariant^2 := by nlinarith [invariant_range.1.1]
  have hhi : invariant^2 < 1.000001246536578^2 := by nlinarith [invariant_range.1.2]
  have hp : 0 < invariant^2 := by linarith
  have hl : 1 - 2 * 0.00000124654 ≤ g / invariant^2 := by
    rw [le_div_iff₀ hp]
    linarith only [h.1,hhi]
  have hu : g / invariant^2 ≤ 1 - 2 * 0.00000124653 := by
    rw [div_le_iff₀ hp]
    linarith only [h.2,hlo]
  unfold binding
  rw [e]
  constructor <;> linarith only [hl,hu]

theorem merged_data : Example merged := by
  refine ⟨merged_drop,binding_bounds (g:=1) ?_ (by constructor <;> norm_num),?_⟩
  · rw [constants_merged.1,div_pow,one_pow]
  · rw [constants_merged.2.2.2]
    norm_num

theorem fragment_data {b : ℝ} (h : |b| ≤ beta) : Example (daughter b) := by
  have hs : b^2 ≤ beta^2 := by simpa using pow_le_pow_left₀ (abs_nonneg b) h 2
  have hk : smallKick b := lt_of_le_of_lt hs example_speed
  have hp := sub_pos.mpr (slow hk)
  have hg : boost b^2 ∈ Icc 1 1.0000000000011 := by
    rw [(boost_props (slow hk)).2]
    constructor
    · rw [le_div_iff₀ hp]
      linarith only [sq_nonneg b]
    · rw [div_le_iff₀ hp]
      unfold beta at hs
      linarith only [hs]
  refine ⟨daughter_drop hk,binding_bounds ?_ hg,?_⟩
  · rw [(constants_daughter b).1,div_pow]
  · rw [(constants_daughter b).2.2,mul_pow,mul_pow]
    calc
      _ ≤ start^2 * 1.0000000000011 * beta^2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hg.2 (sq_nonneg _)) hs
          (sq_nonneg _) (by positivity)
      _ ≤ 0.000015 := by norm_num [start,beta]

end QuantumLearning.Tidal.Flow.Timing


end

end Papers.quantum_learning_and_measurement
