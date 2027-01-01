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

public import Papers.quantum_learning_and_measurement.ReceiverProtocol
public import Papers.quantum_learning_and_measurement.ReceiverAllCuts

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Upper bounds for the complete template with and without a compulsory cut
-/

noncomputable section
namespace QuantumLearning.Receiver

theorem budgets : Endpoints distances allowance cutCeiling := by
  intro k hl hu
  rw [distances_size] at hu
  exact all_boundaries k hl hu

variable {f : Direction → ℝ → ℝ} {s : ℝ}

theorem all_protected {limit : ℕ} (h : Protocol limit template f s) (hc : Selective f 1) :
    1 ≤ (s - f (residual protectedFit) 0 ^ 2) * protectedCeiling := by
  refine h.bound budgets ?_ (fun _ => full_bound) protected_cover hc
  exact Nat.cast_le.mpr protected_order.le

theorem protected_cut (h : Protocol 199 template f s) (hc : Selective f 1) :
    1 ≤ (s - f (residual protectedFit) 0 ^ 2) * cutCeiling := by
  refine h.bound budgets le_rfl ?_ protected_cover hc
  intro hn
  rw [distances_size] at hn
  omega

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
