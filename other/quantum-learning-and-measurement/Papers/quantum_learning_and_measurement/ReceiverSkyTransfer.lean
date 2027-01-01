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
# A bound for two runs with the same tidal ceiling and duration
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

theorem transfer_bound (P Q W : Uniform.Run) (c : ℝ) (hc : 0 ≤ c)
    (hp : P.T = W.T) (hq : Q.T = W.T) (ap : P.A = W.A) (aq : Q.A = W.A)
    (hd : ∀ t, P.E t - Q.E t = c • W.E t) (z : ℂ) :
    ‖P.endpoint z-Q.endpoint z-c • pull (shear W.E W.T) z‖ ≤ 6*W.ξ^2*c*‖z‖ := by
  obtain ⟨hx,h0,hv⟩ := P.motion z
  obtain ⟨hy,k0,hu⟩ := Q.motion z
  have he := P.ok
  have hf := Q.ok
  rw [hp] at hx
  rw [hq] at hy
  rw [hp,ap] at he
  rw [hq,aq] at hf
  rw [Uniform.Run.endpoint,Uniform.Run.endpoint,hp,hq]
  exact displacement_residual he hf W.ok W.half hc hd hx h0 hv hy k0 hu W.last_time

theorem strong_bound (W : Uniform.Run) (h : W.ξ ≤ 3037 / 10 ^ 37)
    (g : 203 / 10 ^ 37 ≤ W.magnitude) : 12*W.ξ^2 < W.magnitude :=
  lt_of_lt_of_le ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ W.nonneg h 2)
    (by norm_num : (0:ℝ) ≤ 12)).trans_lt (by norm_num)) g

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
