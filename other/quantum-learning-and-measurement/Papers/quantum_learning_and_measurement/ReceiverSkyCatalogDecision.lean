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

public import Papers.quantum_learning_and_measurement.ReceiverSkyConstantInput

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A calibrated and an uncalibrated comparison of two predicted mass distributions
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver

/-- Equal prior success when the rest of the predicted field is known,
the common component has been subtracted and the remaining offset lies in N. -/
def achievable (A B : ℂ) (N : Submodule ℝ (Tape Times)) (p : ℝ) : Prop :=
  ∃ (u : Times → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool),
      ∀ x ∈ N, p ≤ averageSuccess (tideReading hu M) (skyAction B - skyAction A) x

/-- `calibrated` is given by `(1+Real.sin (min (response * ‖B-A‖) (π/2)))/2`. -/
def calibrated (A B : ℂ) :=
  (1+Real.sin (min (response * ‖B-A‖) (π/2)))/2

theorem catalog_odds (A B : ℂ) (p : ℝ) :
    (achievable A B ⊥ p ↔ p ≤ calibrated A B) ∧
    (achievable A B constantSky p ↔ p ≤ 1/2) := by
  have hn : skyAction (B-A) ∈ constantSky := sky_member _
  unfold achievable
  rw [← map_sub,probability,probability]
  unfold odds separation
  rw [Submodule.bot_coe,Metric.infDist_singleton,dist_zero_right,sky_intensity,
      Metric.infDist_zero_of_mem hn]
  have hz : clip 0 = 0 := min_eq_left (by positivity)
  rw [hz,Real.sin_zero,add_zero]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem distinguishable (A B : ℂ) :
    (∃ p, 1/2 < p ∧ achievable A B ⊥ p) ↔ A ≠ B := by
  constructor
  · rintro ⟨p,hp,h⟩ rfl
    have hv := (catalog_odds A A p).1.mp h
    rw [calibrated,sub_self,norm_zero,mul_zero,min_eq_left (by positivity),Real.sin_zero,
        add_zero] at hv
    exact hp.not_ge hv
  · intro hab
    have hn : 0 < ‖B-A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hab))
    have hu : min (response * ‖B-A‖) (π/2) < π :=
      (min_le_right _ _).trans_lt (by linarith only [Real.pi_pos])
    have hs := Real.sin_pos_of_pos_of_lt_pi
      (lt_min (mul_pos response_positive hn) (by positivity)) hu
    exact ⟨calibrated A B,by unfold calibrated; linarith only [hs],
      (catalog_odds A B _).1.mpr le_rfl⟩

/-- Known contributions cancel from the two-hypothesis decision. -/
theorem shared_sky (A B C : ℂ) (N : Submodule ℝ (Tape Times)) (p : ℝ) :
    achievable (C+A) (C+B) N p ↔ achievable A B N p := by
  unfold achievable
  rw [← map_sub,← map_sub,add_sub_add_left_eq_sub]

theorem indistinguishable {α : Type} [Fintype α] (R : Sensor (Tape Times) α) {A B : ℂ}
    (h : A = B) (x : Tape Times) :
    R.law (x + skyAction A) = R.law (x + skyAction B) := by rw [h]

theorem advantage_estimate (A B : ℂ) (h : response * ‖B - A‖ ≤ π / 2) :
    let d := response * ‖B-A‖
    d/2 - d^3/4 ≤ calibrated A B - 1/2 ∧ calibrated A B - 1/2 ≤ d/2 := by
  intro d
  have hp : 0 ≤ d := mul_nonneg response_positive.le (norm_nonneg _)
  have hx := tangent hp h
  have hc := mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x:=d)) hp
  rw [calibrated,min_eq_left h]
  change d/2 - d^3/4 ≤ (1+Real.sin d)/2 - 1/2 ∧ (1+Real.sin d)/2 - 1/2 ≤ d/2
  exact ⟨by linarith only [hx,hc],by linarith only [Real.sin_le hp]⟩

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
