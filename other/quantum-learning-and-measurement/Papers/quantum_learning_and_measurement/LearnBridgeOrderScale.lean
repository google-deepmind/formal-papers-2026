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

public import Papers.quantum_learning_and_measurement.LearnBridgeRateLimit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Choosing the truncation order for the inverse modulus
-/

open Filter
open scoped Topology
noncomputable section
namespace QuantumLearning.Control

variable {x B C δ : ℝ} {N : ℕ}

/-- `orderScale` is given by `Real.sqrt (x / Real.log x)`. -/
def orderScale (x : ℝ) := Real.sqrt (x / Real.log x)
/-- `decayScale` is given by `Real.sqrt (x * Real.log x)`. -/
def decayScale (x : ℝ) := Real.sqrt (x * Real.log x)
/-- `tailScale` is given by `Real.sqrt (Real.sqrt x)`. -/
def tailScale (x : ℝ) := Real.sqrt (Real.sqrt x)

theorem orderScale_pos (hx : 1 < x) : 0 < orderScale x :=
  Real.sqrt_pos.mpr (div_pos (zero_lt_one.trans hx) (Real.log_pos hx))

theorem decayScale_pos (hx : 1 < x) : 0 < decayScale x :=
  Real.sqrt_pos.mpr (mul_pos (zero_lt_one.trans hx) (Real.log_pos hx))

theorem order_mul_log (hx : 1 < x) : orderScale x * Real.log x = decayScale x := by
  have h := (zero_lt_one.trans hx).le
  have hl := Real.log_pos hx
  rw [orderScale, decayScale, Real.sqrt_div h, Real.sqrt_mul h]
  field_simp
  rw [Real.sq_sqrt hl.le]

theorem order_mul_decay (hx : 1 < x) : orderScale x * decayScale x = x := by
  rw [← order_mul_log hx, ← mul_assoc, ← sq, orderScale,
    Real.sq_sqrt (div_pos (zero_lt_one.trans hx) (Real.log_pos hx)).le,
    div_mul_cancel₀ _ (Real.log_pos hx).ne']

theorem tail_log (hx : 0 ≤ x) : Real.log (tailScale x) = Real.log x / 4 := by
  rw [tailScale, Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hx]
  ring

theorem decay_lower (hx : 0 ≤ x) (hl : 1 ≤ Real.log x) :
    Real.sqrt x ≤ decayScale x := by
  unfold decayScale
  exact Real.sqrt_le_sqrt (le_mul_of_one_le_right hx hl)

theorem order_lower (hx : 1 < x) (hs : 512 ≤ Real.sqrt x) :
    16 ≤ orderScale x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (zero_lt_one.trans hx))
  rw [Real.log_sqrt (zero_lt_one.trans hx).le] at h
  have hp := Real.log_pos hx
  rw [orderScale, Real.le_sqrt (by norm_num) (div_pos (zero_lt_one.trans hx) hp).le,
    le_div_iff₀ hp]
  nlinarith only [h, Real.sq_sqrt (zero_lt_one.trans hx).le,
    mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg x)]

theorem L_tendsto : Tendsto L (𝓝[>] 0) atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (1-b),
    self_mem_nhdsWithin] with δ h hδ
  rw [L_eq hδ]
  linarith


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
