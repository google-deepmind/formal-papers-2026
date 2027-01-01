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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionCircleLottery

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The opposing pair bounds the worst-case probability over the whole orbit
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real

open QuantumLearning.Receiver.Grain

/-- `secureCircle` is given by `∀ (a : ℝ), ∀ x ∈ constantSky, b ≤ averageSuccess R (circular a) x
- 1/2`. -/
def secureCircle (R : Sensor (Tape Times) Bool) (b : ℝ) :=
  ∀ (a : ℝ), ∀ x ∈ constantSky, b ≤ averageSuccess R (circular a) x - 1/2

theorem opposite_phases {R : Sensor (Tape Times) Bool} (hr : Lab R) {b : ℝ}
    (h : secureCircle R b) :
    2*b ≤ Real.sin (separation (circular 0) constantSky)^2 := by
  apply sign_upper (all_centered hr)
  intro x hx
  have h1 := h 0 x hx
  have h2 := h (0+π) x hx
  rw [antipodal] at h2
  have hi := random_identity R (circular 0) x
  unfold randomSign at hi
  linarith only [h1,h2,hi]

theorem ceiling_circle {R : Sensor (Tape Times) Bool} (hr : Lab R) {b : ℝ}
    (h : secureCircle R b) : b < 5195/10^72 := by
  have hn := (angle_range (circular 0) constantSky).1
  have hp := (angle_range (circular 0) constantSky).2
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hn (by linarith only [hp,Real.pi_pos])
  have hb := pow_le_pow_left₀ hs ((Real.sin_le hn).trans opposition_bound) 2
  linarith only [hb,opposite_phases hr h]

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
