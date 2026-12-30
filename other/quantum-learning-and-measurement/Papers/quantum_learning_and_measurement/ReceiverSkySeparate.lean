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

public import Papers.quantum_learning_and_measurement.ReceiverSkyOpenSet

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An endpoint vector or the directional contact region can distinguish phases
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open MeasureTheory

variable {P Q W : Uniform.Run} {c : ℝ}
    (hc : 0 < c) (hc' : c ≤ 2) (hm : 12 * W.ξ ^ 2 < W.magnitude)
    (hd : ∀ z : ℂ, ‖P.endpoint z - Q.endpoint z - c • pull (shear W.E W.T) z‖ ≤
        6 * W.ξ ^ 2 * c * ‖z‖)

include hc hd in
theorem endpoint_lower (z : ℂ) :
    (W.magnitude-6*W.ξ^2)*c*‖z‖ ≤ ‖P.endpoint z-Q.endpoint z‖ := by
  have ha := (abs_le.mp ((abs_norm_sub_norm_le _ _).trans (hd z))).1
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc,pull_norm] at ha
  unfold Uniform.Run.magnitude
  linarith only [ha]

include hc hm hd in
theorem phase_moves_endpoint {z : ℂ} (hz : z ≠ 0) : P.endpoint z ≠ Q.endpoint z := by
  have hm' : 0 < W.magnitude-6*W.ξ^2 := by linarith only [hm,sq_nonneg W.ξ]
  exact sub_ne_zero.mp (norm_pos_iff.mp
    ((mul_pos (mul_pos hm' hc) (norm_pos_iff.mpr hz)).trans_le (endpoint_lower hc hd z)))

include hc hc' hm hd in
theorem strict_contact (he : Q.ξ = W.ξ) :
    ‖P.endpoint (W.axis:ℂ)‖ < ‖Q.endpoint (W.axis:ℂ)‖ := by
  have hy := Q.close (W.axis:ℂ)
  rw [he,Circle.norm_coe,mul_one] at hy
  have hu := hd (W.axis:ℂ)
  rw [compress W,smul_smul,mul_neg,neg_smul,sub_neg_eq_add,Circle.norm_coe,mul_one] at hu
  exact shorter hc hc' (lt_of_le_of_lt (by positivity) hm)
    W.mag_bound.2 W.quarter hm (Circle.norm_coe _) hy hu

include hc hc' hm hd in
theorem labelled_difference (he : Q.ξ = W.ξ) {r : ℝ} (hr : 0 < r) :
    0 < volume (P.meets r \ Q.meets r) :=
  positive_difference hr (strict_contact hc hc' hm hd he)

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
