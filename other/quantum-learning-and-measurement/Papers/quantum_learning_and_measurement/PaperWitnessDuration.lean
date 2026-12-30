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

public import Papers.quantum_learning_and_measurement.ResetBridgePerformance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! A positive limiting contrast for the repeated qubit experiment.
Use the same schedule for the decision optimum and its asymptotic profile. -/

open Filter Topology

noncomputable section
namespace QuantumLearning.PaperWitness.Duration

open GatePair

theorem positive : 0 < Tree.curve 1 := by
  rw [Tree.curve,Real.sqrt_pos,sub_pos,Real.exp_lt_one_iff]
  norm_num

theorem joint_limit :
    Tendsto (fun m : ℕ => Real.sqrt (Real.log m) *
      (Setup.repeated 1 m).performance true false true) atTop (𝓝 2) ∧
    Tendsto (fun m => (Setup.repeated 1 m).performance true true false)
      atTop (𝓝 (Tree.curve 1)) := by
  simpa only [mul_one] using
    Setup.simultaneous (show 0 ≤ (1:ℝ) by norm_num) true true true false

theorem positive_optimum :
    ∃ m ≥ 2, let S := Setup.repeated 1 m;
      Tree.exactCalls m S.tree ∧ 0 < S.tree.value true false Tree.prior ∧
      IsGreatest {v | S.general true false Tree.prior v} (S.tree.value true false Tree.prior) ∧
      IsGreatest {v | S.qubits true false Tree.prior v} (S.tree.value true false Tree.prior) := by
  have hp := joint_limit.2.eventually (lt_mem_nhds positive)
  obtain ⟨m,hm,he,hv⟩ := ((eventually_ge_atTop 2).and ((Setup.repeated_exact 1).and hp)).exists
  rw [Setup.performance_eq] at hv
  exact ⟨m,hm,he,hv,(Setup.repeated 1 m).optimal true false Tree.prior⟩

theorem profile :
    ∀ v, Tree.curve 1 < v → ∀ᶠ m in atTop,
      (Setup.repeated 1 m).performance true true false < v := by
  apply Setup.profile (Setup.repeated 1) true true true false (by norm_num) (Setup.repeated_exact 1)
  intro y hy
  rw [mul_one] at hy
  exact joint_limit.1.eventually (gt_mem_nhds hy)


end QuantumLearning.PaperWitness.Duration
end

end Papers.quantum_learning_and_measurement
