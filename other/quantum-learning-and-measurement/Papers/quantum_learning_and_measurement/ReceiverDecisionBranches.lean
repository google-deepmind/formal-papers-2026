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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionRecording

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Controlled operations on orthogonal outcome spaces
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology

open scoped InnerProductSpace

variable {Y J H F : Type*} [Fintype Y] [Fintype J]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- `controlled` in controlled operations on orthogonal outcome spaces. -/
def controlled (M : Y → H →ₗ[ℂ] F) : Register Y H →ₗ[ℂ] Register Y F where
  toFun u := WithLp.toLp 2 (fun y => M y (u y))
  map_add' v u := by
    apply PiLp.ext
    intro y
    exact map_add (M y) (v y) (u y)
  map_smul' c u := by
    apply PiLp.ext
    intro y
    exact map_smul (M y) c (u y)

theorem control_symmetric (M : Y → H →ₗ[ℂ] H) (h : ∀ y, (M y).IsSymmetric) :
    (controlled M).IsSymmetric := by
  intro u v
  rw [PiLp.inner_apply,PiLp.inner_apply]
  exact Finset.sum_congr rfl (fun y _ => h y (u y) (v y))

/-- `chooseControl` in controlled operations on orthogonal outcome spaces. -/
def chooseControl (M : Y → H →ₗᵢ[ℂ] F) : Register Y H →ₗᵢ[ℂ] Register Y F where
  toLinearMap := controlled (fun y => (M y).toLinearMap)
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun y _ => congrArg (fun a : ℝ => a^2) ((M y).norm_map (v y))

theorem branch_bound {M N : Y → H →ₗ[ℂ] F} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y, ∀ u : H, ‖M y u - N y u‖ ≤ c*‖u‖) (v : Register Y H) :
    ‖controlled M v - controlled N v‖ ≤ c * ‖v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h y (v y)) 2

end QuantumLearning.Receiver.Decision.Confined


end

end Papers.quantum_learning_and_measurement
