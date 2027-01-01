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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionSI

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Phase bounds for the tabulated Earth contribution
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real


/-- `earth` is given by `input template unitAction`. -/
def earth := input template unitAction
/-- `offsetSpace` is given by `constants template unitAction`. -/
def offsetSpace := constants template unitAction

theorem earth_free :
    509725868464310834/10^49 < ‖earth‖ ∧ ‖earth‖ < 509725868464310836/10^49 := by
  rw [earth,signal_norm unit_pos.le]
  constructor
  · have h := mul_le_mul_of_nonneg_left scale_bounds.1 unit_pos.le
    unfold lowScale at h
    push_cast at h
    linarith only [h,unit_bounds.1]
  · have h := mul_le_mul_of_nonneg_left scale_bounds.2 unit_pos.le
    unfold highScale at h
    push_cast at h
    linarith only [h,unit_bounds.2]

theorem earth_fitted :
    28949608624/10^44 < Metric.infDist earth (offsetSpace : Set _) ∧
    Metric.infDist earth (offsetSpace : Set _) < 28949608661/10^44 := by
  obtain ⟨a,b⟩ := unknown unit_pos.le
  unfold lowScale units16 at a
  unfold fitUpper at b
  push_cast at a b
  change _ < action unitAction ∧ action unitAction < _
  exact ⟨by linarith only [a,unit_bounds.1],by linarith only [b,unit_bounds.2]⟩

theorem earth_angles : separation earth ⊥ = ‖earth‖ ∧
    separation earth offsetSpace = Metric.infDist earth (offsetSpace : Set _) := by
  constructor
  · rw [separation,Submodule.bot_coe,Metric.infDist_singleton,dist_zero_right,clip]
    exact min_eq_left (by linarith only [earth_free.2,Real.pi_gt_d2])
  · rw [separation,clip]
    exact min_eq_left (by linarith only [earth_fitted.2,Real.pi_gt_d2])

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
