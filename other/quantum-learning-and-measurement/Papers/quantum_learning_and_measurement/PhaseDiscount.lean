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

public import Papers.quantum_learning_and_measurement.PhasePower

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Visibility after dilution

The budget n and the candidate coherences are arbitrary. This file
bounds the real attenuation needed in the phase discrimination estimate.
-/

noncomputable section
namespace QuantumLearning.Phase

/-- The coherent midpoint retains a positive fraction after n−1 powers. -/
theorem visibility (n : ℕ) (hn : 1 ≤ n) (s r : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hr : 0 ≤ r) (h : (n : ℝ) * (1 - r) ≤ s) : Real.exp (-s) ≤ r^(n-1) := by
  by_cases hn' : n = 1
  · simp [hn', Real.exp_le_one_iff.mpr (show -s ≤ 0 by linarith)]
  have hm : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hb : 0 < ((n-1:ℕ):ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_one]
    linarith
  have hb' : 1 ≤ r*(1+s/((n-1:ℕ):ℝ)) := by
    rw [mul_add, mul_one, ← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ hb,
        Nat.cast_sub hn, Nat.cast_one]
    rcases le_total r 1 with hu|hu
    · linarith only [h, mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hs')]
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
        (mul_nonneg hr hs)
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have a := one_le_pow₀ hb' (n := n-1)
  rw [mul_pow] at a
  exact a.trans (mul_le_mul_of_nonneg_left
    (Real.one_add_div_pow_le_exp (by linarith)) (pow_nonneg hr _))

private theorem small_exp (y : ℝ) (h : 0 ≤ y) (h' : y ≤ 1 / 2) :
    Real.exp y ≤ 1 + 2*y := by
  have q := Real.exp_bound' h (by linarith) (n := 2) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at q
  nlinarith

private theorem large_exp : Real.exp (4/5) ≤ 56/25 := by
  have q := Real.exp_bound' (x := 4/5) (by norm_num) (by norm_num)
    (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at q
  linarith

/-- An elementary uniform constant in the power estimate. -/
theorem discount (y s t : ℝ) (hy : 0 ≤ y) (hs : s ≤ y) (hs' : s ≤ 4 / 5)
    (ht : t = min (11 / 32 + y) (4 / 5)) :
    1/3 ≤ Real.exp (-s) * (t*(1-t^2/10)) := by
  rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
  rcases le_total (11/32+y) (4/5) with hl|hl
  · rw [ht, min_eq_left hl]
    have h1 := (Real.exp_le_exp.mpr hs).trans (small_exp y hy (by linarith))
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 2) hy
    have h3 := mul_le_mul_of_nonneg_left hl hy
    have h4 : y^2 ≤ y/2 := by nlinarith
    linarith only [hy, h1, h2, h3, h4, sq_nonneg y]
  · rw [ht, min_eq_right hl]
    linarith only [(Real.exp_le_exp.mpr hs').trans large_exp]

end QuantumLearning.Phase
end

end Papers.quantum_learning_and_measurement
