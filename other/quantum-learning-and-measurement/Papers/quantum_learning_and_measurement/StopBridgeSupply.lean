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

public import Papers.quantum_learning_and_measurement.StopBridgeReserve

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Finset Filter Topology
noncomputable section
namespace QuantumLearning.ResetInventory
open StopTail


variable {m : ℕ} {s : Schedule}

theorem reserve_lower (m : ℕ) (s : Schedule) (j : ℕ) :
    (1 + 1 / Real.log m) * attempts m * s.q j ≤ (reserve m s j : ℝ) :=
  Nat.le_ceil _

theorem reserve_upper (hl : 0 < Real.log m) (s : Schedule) (j : ℕ) (hj : j < s.R) :
    (reserve m s j : ℝ) ≤ (1 + 1 / Real.log m) * attempts m * s.q j + 1 :=
  (Nat.ceil_lt_add_one (mul_nonneg (by positivity) (s.law.nonneg j hj))).le

theorem Estimates.rounding (h : Estimates m s) (hl : 10 ≤ Real.log m) :
    (s.R : ℝ) * (length m : ℝ)^2 ≤ (m : ℝ) / 10 := by
  have hp : 0 < Real.log m := by linarith
  have hh : 40 * Real.log m ^ 2 ≤ Real.log m ^ 12 := by
    have he := pow_le_pow_left₀ (by norm_num) hl 10
    rw [show 12 = 10 + 2 from rfl,pow_add]
    exact mul_le_mul_of_nonneg_right ((by norm_num : (40 : ℝ) ≤ 10^10).trans he) (sq_nonneg _)
  calc
    _ ≤ 4 * Real.log m ^ 2 * (length m : ℝ)^2 :=
      mul_le_mul_of_nonneg_right h.count (sq_nonneg _)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (length m : ℝ)),
        length_sq hp]

theorem Estimates.reserved_bound (h : Estimates m s) (hl : 10 ≤ Real.log m)
    (w : ℕ → ℝ) (hw : ∀ j < s.R, 0 ≤ w j ∧ w j ≤ (length m : ℝ) ^ 2) :
    (∑ j ∈ range s.R, (reserve m s j : ℝ) * w j) ≤
      (1 + 1 / Real.log m) * attempts m * (∑ j ∈ range s.R, w j * s.q j) + (m : ℝ) / 10 := by
  calc
    _ ≤ ∑ j ∈ range s.R, ((1 + 1 / Real.log m) * attempts m * (w j * s.q j) +
        (length m : ℝ)^2) := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨hp,hu⟩ := hw j (mem_range.mp hj)
      have hr := reserve_upper (by linarith : 0 < Real.log m) s j (mem_range.mp hj)
      refine (mul_le_mul_of_nonneg_right hr hp).trans ?_
      rw [add_mul,one_mul,mul_assoc,mul_comm (s.q j)]
      exact add_le_add_right hu _
    _ ≤ _ := by
      rw [sum_add_distrib, ← Finset.mul_sum, sum_const,card_range,nsmul_eq_mul]
      exact add_le_add_right (h.rounding hl) _

theorem Estimates.width_bounds (h : Estimates m s) (j : ℕ) (hj : j < s.R) :
    0 ≤ (s.grid.b (j + 1) : ℝ) ∧ (s.grid.b (j + 1) : ℝ)^2 ≤ (length m : ℝ)^2 := by
  refine ⟨by positivity, pow_le_pow_left₀ (by positivity) ?_ _⟩
  exact_mod_cast (s.endpoint_le hj).trans_eq h.last

theorem Estimates.space (h : Estimates m s) (hl : 10 ≤ Real.log m) :
    3 * occupied m s ≤ 2 * m := by
  have hp : 0 < Real.log m := by linarith
  have hh := h.reserved_bound hl (fun j => s.grid.b (j + 1)) (fun j hj => by
    obtain ⟨ha,hb⟩ := h.width_bounds j hj
    have hz := s.grid.step j hj
    have h1 : (1 : ℝ) ≤ s.grid.b (j + 1) := by exact_mod_cast Nat.zero_lt_of_lt hz
    exact ⟨ha, (show (s.grid.b (j+1):ℝ) ≤ (s.grid.b (j+1):ℝ)^2 by nlinarith).trans hb⟩)
  have hh' : (occupied m s : ℝ) ≤ (1 + 1 / Real.log m) * attempts m * s.grid.mean s.q +
      (m : ℝ) / 10 := by
    unfold occupied
    push_cast
    exact hh
  have hb : 1 + 1 / Real.log m ≤ 11 / 10 := by
    have ht := one_div_le_one_div_of_le (by norm_num) hl
    linarith
  have hu := mul_le_mul_of_nonneg_left s.average (show 0 ≤ (1 + 1 / Real.log m) * attempts m
    by positivity)
  have ht := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (attempts m) : 0 ≤ (attempts m : ℝ))
  have hm : 3 * (occupied m s : ℝ) ≤ 2 * m := by linarith [attempts_upper m]
  exact_mod_cast hm

theorem Estimates.filler (h : Estimates m s) (hl : 10 ≤ Real.log m) :
    occupied m s + spare m s = m ∧ m ≤ 3 * spare m s := by
  have hh := h.space hl
  unfold spare
  omega

theorem Sequence.filler (S : Sequence) :
    ∀ᶠ m in atTop, occupied m (S.schedule m) + spare m (S.schedule m) = m ∧
      m ≤ 3 * spare m (S.schedule m) := by
  filter_upwards [S.estimates, log_limit.eventually (eventually_ge_atTop 10)] with m h hl
  exact h.filler hl

end QuantumLearning.ResetInventory
end

end Papers.quantum_learning_and_measurement
