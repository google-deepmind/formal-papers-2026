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

public import Papers.quantum_learning_and_measurement.ResetBridgeTangentRoot

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The continuation probability and limiting coefficient at the reported precision
-/

noncomputable section
namespace QuantumLearning.GatePair.Three

open Set Filter Topology

theorem refined_root :
    1.508861888170353809 < root ∧ root < 1.508861888170353810 := by
  have hl : polynomial 1.508861888170353809 < polynomial root := by
    rw [equation]
    norm_num [polynomial]
  have hu : polynomial root < polynomial 1.508861888170353810 := by
    rw [equation]
    norm_num [polynomial]
  exact ⟨(polynomial_mono.lt_iff_lt (by norm_num [Set.mem_Ici]) root_big.le).mp hl,
    (polynomial_mono.lt_iff_lt root_big.le (by norm_num [Set.mem_Ici])).mp hu⟩

theorem probability_decimal :
    0.43923912936568 < probability ∧ probability < 0.43923912936569 := by
  have hp : 0 < optimum := zero_lt_one.trans optimum_range.1
  rw [probability, lt_div_iff₀ hp, div_lt_iff₀ hp, optimum]
  constructor
  · linarith only [pow_le_pow_left₀ root_pos.le refined_root.2.le 2]
  · linarith only [pow_le_pow_left₀ (by norm_num) refined_root.1.le 2]

theorem coefficient_decimal :
    2.30782425720407 < coefficient ∧ coefficient < 2.30782425720408 := by
  have hr := root_pos
  have hp : 0 < root*(root^2+3*root+4) := by positivity
  have hl := refined_root.1.le
  have hu := refined_root.2.le
  have h : 0.30782425720407 < gradient ∧ gradient < 0.30782425720408 := by
    rw [gradient, lt_div_iff₀ hp, div_lt_iff₀ hp]
    constructor
    · linarith only [hl, hu, pow_le_pow_left₀ hr.le hu 2, pow_le_pow_left₀ hr.le hu 3]
    · linarith only [hl, hu, pow_le_pow_left₀ (by norm_num) hl 2, pow_le_pow_left₀ (by norm_num) hl
        3]
  unfold coefficient
  constructor <;> linarith only [h.1, h.2]

end QuantumLearning.GatePair.Three


end

end Papers.quantum_learning_and_measurement
