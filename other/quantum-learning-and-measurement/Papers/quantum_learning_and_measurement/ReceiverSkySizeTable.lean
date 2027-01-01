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

public import Papers.quantum_learning_and_measurement.ReceiverSkyAperture

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Error-free size thresholds for four S2 comparisons and one static Virgo example
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open Drift

theorem sizeFree : thresholdBand rawS2 (nuisance knownOnly) (42173/1000) (42174/1000) := by
  apply valid_band (by norm_num)
  · change gain _ * s2Distance knownOnly < π/2
    unfold gain
    linarith only [s2Free.2,Real.pi_gt_d20]
  · change π/2 ≤ gain _ * s2Distance knownOnly
    unfold gain
    linarith only [s2Free.1,Real.pi_lt_d20]

theorem sizeFlat : thresholdBand rawS2 (nuisance Drift.offset) (105555/1000) (105556/1000) := by
  apply valid_band (by norm_num)
  · change gain _ * s2Distance Drift.offset < π/2
    unfold gain
    linarith only [s2Flat.2,Real.pi_gt_d20]
  · change π/2 ≤ gain _ * s2Distance Drift.offset
    unfold gain
    linarith only [s2Flat.1,Real.pi_lt_d20]

theorem sizeLine : thresholdBand rawS2 (nuisance Drift.drift) (287885/1000) (287886/1000) := by
  apply valid_band (by norm_num)
  · change gain _ * s2Distance Drift.drift < π/2
    unfold gain
    linarith only [s2Line.2,Real.pi_gt_d20]
  · change π/2 ≤ gain _ * s2Distance Drift.drift
    unfold gain
    linarith only [s2Line.1,Real.pi_lt_d20]

theorem sizeCurve : thresholdBand rawS2 (nuisance S2.quadratic) (814207/1000) (814208/1000) := by
  apply valid_band (by norm_num)
  · change gain _ * s2Distance S2.quadratic < π/2
    unfold gain
    linarith only [s2Curve.2,Real.pi_gt_d20]
  · change π/2 ≤ gain _ * s2Distance S2.quadratic
    unfold gain
    linarith only [s2Curve.1,Real.pi_lt_d20]

theorem sizeVirgo :
    thresholdBand (skyAction virgo) ⊥ (9218865/100) (9218866/100) := by
  have ha := mul_lt_mul_of_pos_left virgo_strength.1 response_positive
  have hb := mul_lt_mul_of_pos_left virgo_strength.2 response_positive
  apply valid_band (by norm_num)
  · rw [Submodule.bot_coe,Metric.infDist_singleton,dist_zero_right,sky_intensity,gain]
    linarith only [hb,response_bounds.2,Real.pi_gt_d20]
  · rw [Submodule.bot_coe,Metric.infDist_singleton,dist_zero_right,sky_intensity,gain]
    linarith only [ha,response_bounds.1,Real.pi_lt_d20]

/-- At the same size of 106 micrometres, the two alternatives involving
S2 permit a perfect decision with an arbitrary constant background. In that
background class even Virgo's nonzero constant prediction is unidentifiable. -/
theorem contrast :
    errorFree 106 rawS2 (nuisance Drift.offset) ∧
    ¬ errorFree 106 rawS2 (nuisance Drift.drift) ∧
    (∀ d : ℝ, 0 ≤ d → ¬ errorFree d (skyAction virgo) constantSky) ∧
    (∀ p, achievable 0 virgo constantSky p ↔ p ≤ 1/2) := by
  exact ⟨sizeFlat.2 _ (by norm_num),sizeLine.1 _ (by norm_num) (by norm_num),
    fun _ hd => no_size_for_static virgo hd,virgo_detection.2.2⟩

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
