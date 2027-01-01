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

public import Papers.quantum_learning_and_measurement.GateTetraDigits

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! Rational certificates for the two tilted probabilities. Each step
rounds outwards after a square or a fifth power. -/

noncomputable section
namespace QuantumLearning.PaperAudit.Rotations

private lemma power_step {x b : ℝ} {n : ℕ} (hx : 0 ≤ x) (h : x ^ n ≤ b)
    (k : ℕ) (c : ℝ) (hc : b ^ k ≤ c) : x^(n*k) ≤ c := by
  rw [pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg hx _) h k).trans hc

theorem lower_discount :
    (1 - (0.99999:ℝ)*0.00015494*(1 - 13/20))^10000 ≤ (13/20)*0.895 := by
  let x := 1 - (0.99999:ℝ)*0.00015494*(1 - 13/20)
  have hx : 0 ≤ x := by norm_num [x]
  have h2 : x^2 ≤ 0.999891547 := by norm_num [x]
  have h4 := power_step hx h2 2 0.999783106 (by norm_num)
  have h8 := power_step hx h4 2 0.999566260 (by norm_num)
  have h16 := power_step hx h8 2 0.999132709 (by norm_num)
  have h80 := power_step hx h16 5 0.995671061 (by norm_num)
  have h400 := power_step hx h80 5 0.978541893 (by norm_num)
  have h2000 := power_step hx h400 5 0.897216221 (by norm_num)
  exact power_step hx h2000 5 ((13/20)*0.895) (by norm_num)

theorem upper_discount : (1 + (0.00001:ℝ)*9)^10000 ≤ 10*0.246 := by
  let x := 1 + (0.00001:ℝ)*9
  have hx : 0 ≤ x := by norm_num [x]
  have h2 : x^2 ≤ 1.000180009 := by norm_num [x]
  have h4 := power_step hx h2 2 1.000360051 (by norm_num)
  have h8 := power_step hx h4 2 1.000720232 (by norm_num)
  have h16 := power_step hx h8 2 1.001440983 (by norm_num)
  have h80 := power_step hx h16 5 1.007225710 (by norm_num)
  have h400 := power_step hx h80 5 1.036654446 (by norm_num)
  have h2000 := power_step hx h400 5 1.197209277 (by norm_num)
  exact power_step hx h2000 5 (10*0.246) (by norm_num)

theorem million_discount :
    (0.895:ℝ)^100 < 1/65000 ∧ (0.246:ℝ)^100 / 10 < 2/10^62 := by
  norm_num

end QuantumLearning.PaperAudit.Rotations

end

end Papers.quantum_learning_and_measurement
