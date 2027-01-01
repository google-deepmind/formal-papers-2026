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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionSignOptimal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The cost of an unknown overall sign for the tabulated field
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real


theorem quadratic_excess {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E) (N : Submodule ℝ E) :
    signOdds e N - 1/2 = 2*(odds e N - 1/2)^2 := by
  unfold signOdds odds
  ring

theorem sign_known_background :
    12991023049084794/10^79 < signOdds earth ⊥ - 1/2 ∧
      signOdds earth ⊥ - 1/2 < 12991023049084796/10^79 := by
  rw [quadratic_excess]
  obtain ⟨a,b⟩ := known_excess
  have h := lt_trans (by norm_num : (0:ℝ) < 25486293423215541/10^48) a
  constructor
  · linarith only [pow_lt_pow_left₀ a (by norm_num) (by decide : (2:ℕ) ≠ 0)]
  · linarith only [pow_lt_pow_left₀ b h.le (by decide : (2:ℕ) ≠ 0)]

theorem sign_constant_background :
    4190399196/10^77 < signOdds earth offsetSpace - 1/2 ∧
      signOdds earth offsetSpace - 1/2 < 4190399209/10^77 := by
  rw [quadratic_excess]
  obtain ⟨a,b⟩ := fitted_excess
  have h := lt_trans (by norm_num : (0:ℝ) < 14474804311/10^44) a
  constructor
  · linarith only [pow_lt_pow_left₀ a (by norm_num) (by decide : (2:ℕ) ≠ 0)]
  · linarith only [pow_lt_pow_left₀ b h.le (by decide : (2:ℕ) ≠ 0)]

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
