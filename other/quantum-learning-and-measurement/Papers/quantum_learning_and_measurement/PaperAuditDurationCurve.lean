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
public import Papers.quantum_learning_and_measurement.ResetBridgeTariff

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two limiting contrasts for a repeated qubit phase
-/

open Filter Topology
noncomputable section
namespace QuantumLearning.PaperAudit.Durations

open QuantumLearning.GatePair

variable {z ε : ℝ}

theorem curve_limit : Tendsto Tree.curve atTop (𝓝 1) := by
  have h : Tendsto (fun z : ℝ => Real.exp (-(z ^ 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0))
  unfold Tree.curve
  simpa only [sub_zero, Real.sqrt_one] using
    ((tendsto_const_nhds (x := (1 : ℝ))).sub h).sqrt

theorem declared_limit (hz : 0 ≤ z) (q b : Bool) :
    Tendsto (fun m => (Setup.repeated z m).performance q b true) atTop (𝓝 0) := by
  have ht := (Setup.simultaneous hz true q false b).1.div_atTop Tree.sqrt_log_unbounded
  refine ht.congr' ?_
  filter_upwards [Tree.sqrt_log_unbounded.eventually (eventually_gt_atTop 0)] with m hm
  exact mul_div_cancel_left₀ _ (ne_of_gt hm)

end QuantumLearning.PaperAudit.Durations

end

end Papers.quantum_learning_and_measurement
