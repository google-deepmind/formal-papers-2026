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

public import Papers.quantum_learning_and_measurement.StopBridgeShortfalls

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

namespace Budget
variable {x c : ℝ} {t₀ b₀ B₀ : ℕ}


lemma quarters (m : ℕ) : ((m/4:ℕ):ℝ) ≤ (m:ℝ)/4 := by
  rw [le_div_iff₀ (by norm_num)]
  exact_mod_cast Nat.div_mul_le_self m 4

lemma time_initial (m : ℕ) : timeGap m (start m) ≤ 0 := by
  simp only [timeGap,start]
  linarith [quarters m]

lemma cost_initial (h : Large m) : costGap m (start m) ≤ 0 := by
  simp only [costGap,start]
  linarith [h.room]

lemma timeRisk_initial (h : Large m) : timeRisk m (start m) ≤ 8 * Real.log m / m := by
  rw [timeRisk,monitor,excess_zero (time_initial _),zero_add]
  change ((m/4:ℕ):ℝ) * _ / _ ≤ _
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (quarters m) (mul_nonneg (by norm_num) h.log_pos.le))
    (sq_nonneg _)).trans_eq ?_
  have hm := h.real_pos
  field_simp
  ring

lemma timeRisk_scaled (h : Large m) : timeRisk m (start m) ≤ 32 / Real.log m := by
  refine (timeRisk_initial h).trans ?_
  rw [div_le_div_iff₀ h.real_pos h.log_pos]
  linarith [h.log_sq]

lemma costRisk_initial (h : Large m) : costRisk m (start m) ≤ 32 / Real.log m := by
  rw [costRisk,monitor,excess_zero (cost_initial h),zero_add]
  change ((m/4:ℕ):ℝ) * _ / _ ≤ _
  have hp := h.allowance_pos
  have hl := h.log_pos
  have hh := h.lower
  rw [logScale] at hh
  field_simp
  linarith [mul_le_mul_of_nonneg_right (quarters m) hl.le]

lemma allowance_log (h : Large m) : Real.log (allowance m) ≤ 2 * Real.log m := by
  have hh := Real.log_le_log h.allowance_pos
    (h.allowance_sq.trans (show (m:ℝ)^2/64 ≤ (m:ℝ)^2 by linarith [sq_nonneg (m:ℝ)]))
  rw [Real.log_pow] at hh
  simpa using hh

lemma phi_start_upper (h : Large m) : phi (allowance m) ≤ allowance m * (Real.log m / 2) := by
  rw [phi]
  linarith [mul_le_mul_of_nonneg_left (allowance_log h) h.allowance_pos.le]

lemma expected_scale (h : Large m) :
    phi m + phi (allowance m) * (timeRisk m (start m) + costRisk m (start m)) ≤
      64 * (allowance m:ℝ) := by
  have hh := mul_le_mul (phi_start_upper h)
    (add_le_add (timeRisk_scaled h) (costRisk_initial h))
    (add_nonneg (timeRisk_nonneg _ _) (costRisk_nonneg _ _))
    (mul_nonneg h.allowance_pos.le (div_nonneg h.log_pos.le (by norm_num)))
  have he : (allowance m:ℝ) * (Real.log m / 2) * (32 / Real.log m + 32 / Real.log m) =
      32 * (allowance m:ℝ) := by
    have hl := h.log_pos
    field_simp
    ring
  rw [he] at hh
  have hk := h.lower
  rw [logScale] at hk
  conv_lhs => lhs; unfold phi
  linarith

end Budget
end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
