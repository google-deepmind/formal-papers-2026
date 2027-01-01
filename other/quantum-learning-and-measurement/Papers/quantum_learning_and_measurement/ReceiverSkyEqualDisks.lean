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

public import Papers.quantum_learning_and_measurement.ReceiverSkyTwoLimits

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The complete static two-disk comparison at all separations
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver Metric

theorem static_range (A B : ℂ) :
    rangeOf (skyAction A) (skyAction B) ⊥ = response * ‖B-A‖ := by
  rw [rangeOf,Submodule.bot_coe,infDist_singleton,dist_zero_right,← map_sub,sky_intensity]

theorem static_span (A B : ℂ) {r q : ℝ} (hr : q / 2 * ‖B - A‖ = r) :
    spansErrors (uncertainSky A r) (uncertainSky B r) (skyAction A) (skyAction B) q := by
  intro f hf
  have h : ‖f • (B-A)‖ ≤ r := by
    rw [norm_smul,Real.norm_eq_abs,← hr]
    exact mul_le_mul_of_nonneg_right hf (norm_nonneg _)
  constructor
  · refine ⟨A+f • (B-A),?_,by rw [map_add,map_smul,map_sub]⟩
    rwa [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
  · refine ⟨B-f • (B-A),?_,by rw [map_sub,map_smul,map_sub]⟩
    rwa [mem_closedBall,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]

theorem static_support (A B : ℂ) {r q : ℝ} (hr : q / 2 * ‖B - A‖ = r) :
    supported (uncertainSky A r) (uncertainSky B r) (skyAction A) (skyAction B) ⊥ q := by
  obtain ⟨L,hl,he⟩ := phase_max (skyAction B-skyAction A) ⊥
  have bound (z : ℂ) (x : Tape Times) (hx : x ∈ uncertainSky z r) :
      |L.eval (x-skyAction z)| ≤ q/2*rangeOf (skyAction A) (skyAction B) ⊥ := by
    obtain ⟨w,hw,rfl⟩ := hx
    refine (L.bound _).trans ?_
    rw [← map_sub,sky_intensity,static_range,mul_left_comm,hr]
    rw [mem_closedBall,dist_eq_norm] at hw
    exact mul_le_mul_of_nonneg_left hw response_positive.le
  exact ⟨L,hl,he,bound A,bound B⟩

theorem static_receivers (A B : ℂ) {r q : ℝ} (hq : 0 ≤ q) (ho : q ≤ 1)
    (hr : q / 2 * ‖B - A‖ = r) (p : ℝ) :
    ((∃ R, familyGuarantee (uncertainSky A r) (uncertainSky B r) ⊥ R p) ↔
      p ≤ win (clip (response * (‖B-A‖-2*r)))) ∧
    ((∃ (u : Times → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool),
        familyGuarantee (uncertainSky A r) (uncertainSky B r) ⊥ (tideReading hu M) p) ↔
      p ≤ win ((1-q)*clip (response*‖B-A‖))) := by
  have h := two_receivers hq ho (static_span A B hr) (static_support A B hr) p
  rwa [static_range,show (1-q)*(response*‖B-A‖) = response*(‖B-A‖-2*r)
    by rw [← hr];ring] at h

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
