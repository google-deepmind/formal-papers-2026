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

public import Papers.quantum_learning_and_measurement.ReceiverSkyLipschitz

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A direction on which distinct tidal phases give strictly different lengths
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

/-- The perturbation of the endpoint is a contraction along the direction z.
The residual vanishes linearly with the chord c, even for nearly equal phases. -/
lemma shorter {x y z : ℂ} {c ξ m : ℝ} (hc : 0 < c) (hu : c ≤ 2)
    (hm : 0 < m) (hr : m ≤ ξ / 2) (hξ : ξ ≤ 1 / 4) (hg : 12 * ξ ^ 2 < m)
    (hz : ‖z‖ = 1) (hy : ‖y - z‖ ≤ ξ)
    (hd : ‖x - y + (c * m) • z‖ ≤ 6 * ξ ^ 2 * c) :
    ‖x‖ < ‖y‖ := by
  have mn : 0 ≤ ξ := by linarith
  have hp : 0 ≤ 1-c*m := by nlinarith
  have hl : 1-ξ ≤ ‖y‖ := by
    have e := (abs_le.mp ((abs_norm_sub_norm_le y z).trans hy)).1
    linarith
  have hr' : 6*ξ^2*c < c*m/2 := by nlinarith only [mul_lt_mul_of_pos_right hg hc]
  calc
    ‖x‖ = ‖(1-c*m) • y + (c*m) • (y-z) + (x-y+(c*m) • z)‖ := by
      congr 1
      module
    _ ≤ (‖(1-c*m) • y‖ + ‖(c*m) • (y-z)‖) + ‖x-y+(c*m) • z‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ (1-c*m)*‖y‖ + c*m*ξ + 6*ξ^2*c := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hp,
        abs_of_pos (mul_pos hc hm)]
      gcongr
    _ < ‖y‖ := by
      have ha : 1/2 ≤ ‖y‖-ξ := by linarith
      linarith only [hr',mul_le_mul_of_nonneg_left ha (mul_pos hc hm).le]

lemma compress (w : Uniform.Run) :
    pull (shear w.E w.T) (w.axis:ℂ) = (-w.magnitude) • (w.axis:ℂ) := by
  have he : conj (w.axis:ℂ) * (w.axis:ℂ) = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Circle.norm_coe,
      one_pow,Complex.ofReal_one]
  rw [pull,Complex.real_smul,Complex.ofReal_neg,← w.compression_axis]
  conv_lhs => rw [← mul_one (shear w.E w.T * _),← he]
  ring

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
