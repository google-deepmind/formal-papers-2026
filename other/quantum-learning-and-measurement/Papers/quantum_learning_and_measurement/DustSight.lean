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

public import Papers.quantum_learning_and_measurement.DustRelease
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Bounding the projection of the ecliptic on the adopted line of sight
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set Filter Topology
open scoped ComplexConjugate

/-- `ascension` is given by `(17 + 45/60 + 40.032863/3600) * Real.pi / 12`. -/
def ascension : ℝ := (17 + 45/60 + 40.032863/3600) * Real.pi / 12
/-- `south` is given by `(29 + 28.24260/3600) * Real.pi / 180`. -/
def south : ℝ := (29 + 28.24260/3600) * Real.pi / 180
/-- `obliquity` is given by `84381.448 * Real.pi / (3600*180)`. -/
def obliquity : ℝ := 84381.448 * Real.pi / (3600*180)
/-- `offset` is given by `3*Real.pi/2 - ascension`. -/
def offset : ℝ := 3*Real.pi/2 - ascension
/-- `aspect` is given by `Real.sin (-south) * Real.cos obliquity - Real.cos (-south) * Real.sin
ascension * Real.sin obliquity`. -/
def aspect : ℝ := Real.sin (-south) * Real.cos obliquity -
    Real.cos (-south) * Real.sin ascension * Real.sin obliquity

theorem ascension_identity : Real.sin ascension = -Real.cos offset := by
  have he : ascension = Real.pi + Real.pi/2 - offset := by unfold offset; ring
  rw [he,Real.sin_sub,Real.sin_add,Real.cos_add,Real.sin_pi,Real.cos_pi,
    Real.sin_pi_div_two,Real.cos_pi_div_two]
  ring

theorem sight_ranges :
    97/1000 ≤ south-obliquity ∧ south-obliquity ≤ 99/1000 ∧
    0 ≤ offset ∧ offset ≤ 7/100 := by
  unfold south obliquity offset ascension
  norm_num
  constructor
  · linarith only [Real.pi_gt_d2]
  constructor
  · linarith only [Real.pi_lt_d2]
  constructor
  · linarith only [Real.pi_pos]
  · linarith only [Real.pi_lt_d2]

theorem sight_sine : 96/1000 ≤ Real.sin (south-obliquity) ∧
    Real.sin (south-obliquity) ≤ 99/1000 := by
  obtain ⟨hl,hu,_⟩ := sight_ranges
  have hp : 0 ≤ south-obliquity := by linarith
  exact ⟨by linarith only [Real.sin_ge_sub_cube hp,hl,pow_le_pow_left₀ hp hu 3],
    (Real.sin_le hp).trans hu⟩

theorem sight_error : |aspect + Real.sin (south-obliquity)| ≤ 3/1000 := by
  have he : aspect + Real.sin (south-obliquity) =
      Real.cos south * Real.sin obliquity * (Real.cos offset - 1) := by
    rw [aspect,Real.sin_sub,ascension_identity,Real.sin_neg,Real.cos_neg]
    ring
  have hc : |Real.cos offset - 1| ≤ 3/1000 := by
    obtain ⟨_,_,h0,hh⟩ := sight_ranges
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
    linarith only [Real.one_sub_sq_div_two_le_cos (x := offset),pow_le_pow_left₀ h0 hh 2]
  rw [he,abs_mul,abs_mul]
  have hm := mul_le_mul (Real.abs_cos_le_one south) (Real.abs_sin_le_one obliquity)
    (abs_nonneg _) zero_le_one
  exact (mul_le_mul hm hc (abs_nonneg _) (by norm_num)).trans_eq (by ring)

theorem source_aspect : 9/100 ≤ |aspect| ∧ |aspect| ≤ 11/100 := by
  obtain ⟨h1,h2⟩ := abs_le.mp sight_error
  obtain ⟨h3,h4⟩ := sight_sine
  rw [abs_of_neg (show aspect < 0 by linarith)]
  constructor <;> linarith

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
