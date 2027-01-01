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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionSignDuhamel

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An arbitrary binary readout on the three pure states
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem no_reading (M : Instrument H F Bool) (x : H) :
    ‖M.op false x‖ ≤ ‖x‖ := by
  have ht := M.total x
  rw [Fintype.sum_bool] at ht
  exact le_of_sq_le_sq (by linarith only [ht,sq_nonneg ‖M.op true x‖]) (norm_nonneg _)

theorem yes_probability (M : Instrument H F Bool) {x : H} (hx : ‖x‖ = 1) :
    outcome M x true = 1-‖M.op false x‖^2 := by
  have h := M.total x
  rw [Fintype.sum_bool,hx,one_pow] at h
  unfold outcome
  linarith only [h]

theorem numbers {a b c t : ℝ} (hap : 0 ≤ a) (ha : a ≤ 1)
    (hl : 0 ≤ t) (hu : t ≤ π / 2) (h : 2 * a ≤ 2 * (1 - Real.cos t) + (b + c)) :
    a^2-(b^2+c^2)/2 ≤ Real.sin t ^ 2 := by
  by_cases hr : a ≤ (b+c)/2
  · linarith only [pow_le_pow_left₀ hap hr 2,sq_nonneg (b-c),sq_nonneg (Real.sin t)]
  have hcos : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos],hu⟩
  have he : Real.cos t ≤ 1 - a + (b+c)/2 := by linarith
  have hh := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (lt_of_not_ge hr).le)
  linarith only [pow_le_pow_left₀ hcos he 2,hh,sq_nonneg (b-c),Real.sin_sq_add_cos_sq t]

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
