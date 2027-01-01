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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionGain

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Calibrated gain factors for two treatments of the constant tide
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real


theorem ideal_threshold :
    3081649223586301 * 10^16 < threshold earth ⊥ ∧
    threshold earth ⊥ < 3081649223586302 * 10^16 := by
  obtain ⟨a,b⟩ := earth_free
  have hp : 0 < ‖earth‖ := lt_trans (by norm_num) a
  rw [threshold,Submodule.bot_coe,Metric.infDist_singleton,dist_zero_right,
    lt_div_iff₀ hp,div_lt_iff₀ hp]
  exact ⟨by linarith only [b,Real.pi_gt_d20],by linarith only [a,Real.pi_lt_d20]⟩

theorem fitted_threshold :
    5425967394 * 10^24 < threshold earth offsetSpace ∧
    threshold earth offsetSpace < 5425967402 * 10^24 := by
  obtain ⟨a,b⟩ := earth_fitted
  have hp : 0 < Metric.infDist earth (offsetSpace : Set _) := lt_trans (by norm_num) a
  rw [threshold,lt_div_iff₀ hp,div_lt_iff₀ hp]
  exact ⟨by linarith only [b,Real.pi_gt_d20],by linarith only [a,Real.pi_lt_d20]⟩

theorem calibrated_perfect {a : ℝ} (ha : 0 ≤ a) :
    (∃ (u : Slots template → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool),
      ∀ x ∈ offsetSpace, 1 ≤ averageSuccess (tideReading hu M) (a • earth) x) ↔
    threshold earth offsetSpace ≤ a := by
  rw [probability,gain_threshold (lt_trans (by norm_num) earth_fitted.1) ha]

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
