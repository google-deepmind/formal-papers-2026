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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionCutoffBudget

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A positive margin in a single pulse gives strict separation for the full experiment
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift.Cutoff

open Set Filter Topology
open scoped RealInnerProductSpace Real


theorem point_fit {x : Tape Grid} {δ : ℝ} (hx : x ∈ tube δ) (m : Mask) (z : Four ℂ) :
    Fits m fine z (δ*mean + dist x (tape m z) / unitAction) := by
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
  have hp := lt_of_lt_of_le unit_pos (weight i)
  apply le_of_mul_le_mul_left _ hp
  rw [← error,mul_add]
  have h₁ := (tube_mem _ δ).mp hx i
  rw [norm_sub_rev] at h₁
  have h₂ : ‖x i-tape m z i‖ ≤ dist x (tape m z) := by
    rw [dist_eq_norm]
    exact PiLp.norm_apply_le (x - tape m z) i
  have ht := dist_triangle (finput i) (x i) (tape m z i)
  simp only [dist_eq_norm] at ht
  refine ht.trans (add_le_add h₁ (h₂.trans ?_))
  calc
    _ = unitAction * (dist x (tape m z) / unitAction) :=
      (mul_div_cancel₀ _ unit_pos.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (weight i) (div_nonneg dist_nonneg unit_pos.le)

theorem margin {m : Mask} {a b : ℕ} (h : Thresholds m a b)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    unitAction * ((cutoff a-δ)*mean) ≤ Family.least (tube δ) (sky m) := by
  apply Family.greatest (disk_nonempty hδ)
  intro x hx
  rw [Metric.le_infDist (sky m).nonempty]
  rintro _ ⟨z,rfl⟩
  have ht := h.1 _ _ (point_fit hx m z)
  rw [mul_comm,← le_div_iff₀ unit_pos]
  change _ ≤ dist x (tape m z) / unitAction
  linarith only [ht]

theorem separated {m : Mask} {a b : ℕ} (h : Thresholds m a b)
    {δ : ℝ} (hδ : 0 ≤ δ) (hd : δ < cutoff a) :
    0 < Family.least (tube δ) (sky m) :=
  lt_of_lt_of_le (mul_pos unit_pos (mul_pos (sub_pos.mpr hd) mean_pos)) (margin h hδ)

end QuantumLearning.Receiver.Decision.Drift.Cutoff


end

end Papers.quantum_learning_and_measurement
