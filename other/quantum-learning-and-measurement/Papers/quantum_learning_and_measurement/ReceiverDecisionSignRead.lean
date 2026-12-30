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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionSignBinary

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Quadratic detection contrast when the sign is unknown
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem proximity (M : Instrument H F Bool) (p m o : H) :
    2*‖M.op false o‖ ≤ ‖bend p m o‖ + (‖M.op false p‖+‖M.op false m‖) := by
  have he : M.op false o + M.op false o =
      -M.op false (bend p m o) + (M.op false p + M.op false m) := by
    simp only [bend,map_add,map_sub]; abel
  have hn : ‖M.op false o + M.op false o‖ = 2*‖M.op false o‖ := by
    rw [← two_smul ℝ,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [← hn,he]
  apply (norm_add_le _ _).trans
  rw [norm_neg]
  exact add_le_add (no_reading M _) (norm_add_le _ _)

theorem signed_test (M : Instrument H F Bool) {p m o : H} {t : ℝ}
    (hp : ‖p‖ = 1) (hm : ‖m‖ = 1) (ho : ‖o‖ = 1)
    (hl : 0 ≤ t) (hu : t ≤ π / 2) (h : ‖bend p m o‖ ≤ 2 * (1 - Real.cos t)) :
    (outcome M p true + outcome M m true)/2 - outcome M o true ≤ Real.sin t ^ 2 := by
  have hx := numbers (norm_nonneg _) ((no_reading M o).trans_eq ho) hl hu
    ((proximity M p m o).trans (add_le_add_left h _))
  rw [yes_probability _ hp,yes_probability _ hm,yes_probability _ ho]
  linarith only [hx]

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
