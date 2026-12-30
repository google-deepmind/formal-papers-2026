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

public import Papers.quantum_learning_and_measurement.LearnBridgeOrderScale

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Bounding each term at the balancing order
-/

open Filter
open scoped Topology
noncomputable section
namespace QuantumLearning.Control

variable {x B C δ : ℝ} {N : ℕ}

theorem finite_part (hδ : 0 < δ) (hC : 0 < C) (he : L δ = x)
    (hx : 1 < x) (hs : 512 ≤ decayScale x) (hy : 16 ≤ orderScale x)
    (hl : 8 * Real.log C ≤ Real.log x)
    (hN : 1 ≤ N) (hlo : (N : ℝ) ≤ orderScale x) :
    C^N * x^2 * δ^(1/(N : ℝ)) ≤ Real.exp (-decayScale x / 8) := by
  have hx' := zero_lt_one.trans hx
  have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hN₀ := zero_lt_one.trans_le hN'
  have hlog := Real.log_pos hx
  have h₁ : (N : ℝ) * Real.log C ≤ decayScale x / 8 := by
    nlinarith only [order_mul_log hx, mul_le_mul_of_nonneg_left hl hN₀.le,
      mul_le_mul_of_nonneg_right hlo hlog.le]
  have h₂ : 2 * Real.log x ≤ decayScale x / 8 := by
    linarith only [order_mul_log hx, mul_le_mul_of_nonneg_right hy hlog.le]
  have h₃ : 1/(N : ℝ) * Real.log δ ≤ 1 - decayScale x := by
    rw [L_eq hδ] at he
    rw [one_div, inv_mul_le_iff₀ hN₀]
    linarith only [he, hN', order_mul_decay hx,
      mul_le_mul_of_nonneg_right hlo (decayScale_pos hx).le]
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_rpow hδ, Nat.cast_ofNat]
  linarith only [hs,h₁,h₂,h₃]

theorem tail_part (hB : 0 ≤ B) (hx : 1 < x) (hl : 1 ≤ Real.log x)
    (hs : 512 ≤ Real.sqrt x) (ht : 16 * B ≤ tailScale x)
    (hhi : orderScale x ≤ (N : ℝ) + 1) :
    (∑' j : ℕ, majorant 2 B (j+(N+1))) ≤ Real.exp (-decayScale x / 8) := by
  have hx' := zero_lt_one.trans hx
  have h₁ := decay_lower hx'.le hl
  have ht' : 1 ≤ tailScale x := by
    rw [tailScale, Real.le_sqrt zero_le_one (Real.sqrt_nonneg _)]
    linarith only [hs]
  have h₀ := zero_lt_one.trans_le ht'
  have h₂ : tailScale x * B ≤ decayScale x / 16 := by
    have he : tailScale x ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg _)
    linarith only [he, h₁, mul_le_mul_of_nonneg_left ht h₀.le]
  have h₃ : decayScale x / 4 ≤ ((N : ℝ)+1) * Real.log (tailScale x) := by
    rw [tail_log hx'.le]
    linarith only [order_mul_log hx, mul_le_mul_of_nonneg_right hhi (Real.log_pos hx).le]
  refine (factorial_tail zero_le_two hB ht' _).trans ?_
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_exp,
    Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_pow, Nat.cast_add, Nat.cast_one]
  linarith only [hs,h₁,h₂,h₃, Real.log_le_sub_one_of_pos zero_lt_two]

theorem sum_parts (hs : 512 ≤ decayScale x) :
    Real.exp (-decayScale x / 8) + Real.exp (-decayScale x / 8) ≤
      Real.exp (-(1/16) * decayScale x) := by
  rw [← two_mul, ← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_exp, Real.log_mul (by positivity) (by positivity), Real.log_exp]
  linarith only [hs, Real.log_le_sub_one_of_pos zero_lt_two]


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
