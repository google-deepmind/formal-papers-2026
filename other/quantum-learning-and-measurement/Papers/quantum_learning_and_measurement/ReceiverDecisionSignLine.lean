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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionThreshold

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A chord bound for two opposite perturbations at any intermediate time
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real


open InnerProductGeometry
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem opposite_chord {u : ℝ → H} {A : ℝ} (ha : 0 ≤ A) (hb : A ≤ π / 2)
    (hu : ∀ r, ‖u r‖ = 1) (hc : ∀ r s, ‖u r - u s‖ ≤ |r - s| * A) :
    ‖u 1-u (-1)‖ ≤ 2*Real.sin A := by
  rcases ha.eq_or_lt with he|hp
  · rw [← he,Real.sin_zero,mul_zero]
    simpa only [← he,mul_zero] using hc 1 (-1)
  let g := fun t : ℝ => u (t/A)
  have hh : UnitResponse g := by
    refine ⟨fun t => hu _,fun r s => ?_⟩
    refine (hc _ _).trans_eq ?_
    rw [← sub_div,abs_div,abs_of_pos hp,div_mul_cancel₀ _ hp.ne',Real.norm_eq_abs]
  have h := angle_bound hh A (-A)
  simp only [g,neg_div,div_self hp.ne',sub_neg_eq_add,Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg ha ha)] at h
  have hx := angle_nonneg (u 1) (u (-1))
  rw [← half_chord (hu _) (hu _)]
  exact mul_le_mul_of_nonneg_left (Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos] : -(π/2) ≤ angle (u 1) (u (-1))/2) hb
    (by linarith only [h])) (by norm_num)

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
