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

public import Papers.quantum_learning_and_measurement.PaperAuditRotationThreshold

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two asymptotic probabilities in the abstract

The tester and the replacement channels may be chosen separately for
each list size. The sequential answers need not have independent errors.
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Rotations

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Kronecker

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open QuantumLearning.GateTetra

variable {X : ℕ → Label → Mat Space} {s : ℕ → ℝ}

lemma div_large : Tendsto (fun m : ℕ => m/10000) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (10000*k)] with m h
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 10000)).2 (by omega)

theorem all_lengths (h : ∀ m, channelFault (X m) (s m)) (hs : ∀ m, 0.99999 ≤ s m) :
    Tendsto (fun m => pass (X m) (built effect : Panel m) (m/10000)) atTop (𝓝 1) ∧
      ∀ E : ∀ m, Panel m, (∀ m, admissibleOn memory (E m)) →
        Tendsto (fun m => pass (X m) (E m) (m/10000)) atTop (𝓝 0) := by
  constructor
  · have ht : Tendsto (fun m : ℕ => 1 - (0.56:ℝ)^(m/10000)) atTop (𝓝 1) := by
      simpa only [sub_zero,Function.comp_apply] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0:ℝ) ≤ 0.56) (by norm_num)).comp div_large)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
      (fun m => (sub_le_sub_left (pow_le_pow_of_le_one
        (by norm_num : (0:ℝ) ≤ 0.56) (by norm_num) (Nat.le_succ (m/10000))) 1).trans
        (first_test (h m) (hs m) m))
      (fun m => pass_le (h m) (joint_list _) (fun j => ((h m).2.2 j).1) (m/10000))
  · intro E he
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 0.93) (by norm_num)).comp
          div_large)
      (fun m => pass_nonneg (h m) (he m).1 (m/10000))
      (fun m => second_test (h m) (hs m) (he m))

end QuantumLearning.PaperAudit.Rotations

end

end Papers.quantum_learning_and_measurement
