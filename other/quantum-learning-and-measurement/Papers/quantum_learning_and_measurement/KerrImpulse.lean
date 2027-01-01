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

public import Papers.quantum_learning_and_measurement.KerrIncoming

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Radial covector mismatch from counterrotation
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology

/-- `gap` is given by `diff (source 6) (source (-6))`. -/
def gap := diff (source 6) (source (-6))

theorem radial_gap :
    gap.p = 8*start*spin*6/(delta*(rootRad 6+rootRad (-6))) := by
  have hp := root_pos (l := 6) (.inl rfl)
  have hm := root_pos (l := -6) (.inr rfl)
  have hd := metric_gaps.1
  have h : rootRad (-6)^2 - rootRad 6^2 = 8*start*spin*6 := by
    rw [root_sq (.inr rfl),root_sq (.inl rfl)]
    unfold radial
    ring
  simp only [gap,diff,source]
  field_simp
  unfold spin at h
  linarith only [h]

theorem potential_min {l : ℝ} (h : incoming l) :
    start * Real.sqrt start < rootRad l := by
  have p : start^3 < radial spin 1 l 0 start := by
    rcases h with rfl|rfl <;> norm_num [start,radial,spin]
  have e := Real.sq_sqrt (show 0 ≤ start by norm_num [start])
  have u : (start * Real.sqrt start)^2 < rootRad l ^ 2 := by
    rw [mul_pow,e,root_sq h,← pow_succ]
    exact p
  have q := root_pos h
  nlinarith

theorem mismatch :
    0 < gap.p ∧ gap.p < 48*spin/(start^2*Real.sqrt start) := by
  have hp := potential_min (l := 6) (.inl rfl)
  have hm := potential_min (l := -6) (.inr rfl)
  have hd := metric_gaps.1
  have hR : 0 < start := by norm_num [start]
  have ha : 0 < spin := by norm_num [spin]
  have hn : 0 < rootRad 6+rootRad (-6) := add_pos (root_pos (.inl rfl)) (root_pos (.inr rfl))
  have hg := mul_lt_mul_of_pos_right metric_gaps.2.1 hn
  have hf := mul_lt_mul_of_pos_left (add_lt_add hp hm) (by positivity : 0 < start^2/2)
  rw [radial_gap]
  refine ⟨by positivity,?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have H := mul_lt_mul_of_pos_left (hf.trans hg) ha
  unfold start spin at *
  linarith only [H]

theorem mismatch_small : gap.p < 4/10^8 := by
  have p : 61 < Real.sqrt start := by
    have := Real.sq_sqrt (show 0 ≤ start by norm_num [start])
    have := Real.sqrt_nonneg start
    unfold start at *
    nlinarith
  refine mismatch.2.trans ?_
  rw [div_lt_iff₀ (mul_pos (show 0 < start^2 by norm_num [start]) (by linarith))]
  unfold spin start at *
  linarith

end QuantumLearning.Tidal.Flow


end

end Papers.quantum_learning_and_measurement
