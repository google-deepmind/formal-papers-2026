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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionOdds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The exact gain at which a calibrated signal becomes perfectly distinguishable
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem gain_distance (e : E) (N : Submodule ℝ E) {a : ℝ} (ha : 0 ≤ a) :
    Metric.infDist (a • e) (N : Set E) = a*Metric.infDist e (N : Set E) := by
  rw [← quotient_distance,← quotient_distance,map_smul,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg ha]

theorem amplified (e : E) (N : Submodule ℝ E) {a : ℝ} (ha : 0 ≤ a) :
    odds (a • e) N = (1+Real.sin (min (a*Metric.infDist e (N : Set E)) (π/2)))/2 := by
  rw [odds,separation,gain_distance _ _ ha,clip]

theorem perfect_gain (e : E) (N : Submodule ℝ E) {a : ℝ} (ha : 0 ≤ a) :
    1 ≤ odds (a • e) N ↔ π/2 ≤ a*Metric.infDist e (N : Set E) := by
  rw [amplified _ _ ha]
  rcases le_or_gt (π/2) (a*Metric.infDist e (N : Set E)) with h|h
  · rw [min_eq_right h,Real.sin_pi_div_two]
    exact iff_of_true (by norm_num) h
  · rw [min_eq_left h.le]
    have hx : 0 ≤ a*Metric.infDist e (N : Set E) := mul_nonneg ha Metric.infDist_nonneg
    have ht := Real.strictMonoOn_sin
      (show a*Metric.infDist e (N : Set E) ∈ Icc (-(π/2)) (π/2) from
        ⟨by linarith only [Real.pi_pos,hx],h.le⟩)
      (show π/2 ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [Real.pi_pos],le_rfl⟩) h
    rw [Real.sin_pi_div_two] at ht
    exact iff_of_false (by linarith only [ht]) (not_le_of_gt h)

/-- `threshold` is given by `π/2 / Metric.infDist e (N : Set E)`. -/
def threshold (e : E) (N : Submodule ℝ E) :=
  π/2 / Metric.infDist e (N : Set E)

theorem gain_threshold {e : E} {N : Submodule ℝ E}
    (h : 0 < Metric.infDist e (N : Set E)) {a : ℝ} (ha : 0 ≤ a) :
    1 ≤ odds (a • e) N ↔ threshold e N ≤ a := by
  rw [perfect_gain _ _ ha,threshold,div_le_iff₀ h]

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
