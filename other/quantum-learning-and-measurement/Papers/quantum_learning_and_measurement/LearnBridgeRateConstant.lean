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

public import Papers.quantum_learning_and_measurement.LearnBridgeGrowth

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Absorbing the unresolved volume and both logarithmic losses
-/

noncomputable section
namespace QuantumLearning.Control

variable {n k : ℕ} {a T D δ : ℝ}

theorem root_dominates (hn : 1 ≤ n) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    δ ≤ δ^(1/(n : ℝ)) := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  apply le_trans (Real.rpow_one _).symm.le
  apply Real.rpow_le_rpow_of_exponent_ge hδ hδ'
  exact (one_div_le_one_div_of_le zero_lt_one hn').trans_eq (div_one _)

theorem tail_bound (ha : 0 ≤ a) (hT : 0 ≤ T)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hn : 1 ≤ n) (hk : 1 / (2 : ℝ) ^ k ≤ δ) :
    (n.choose 2 : ℝ) * (2*a^n) * T^n / 2^k ≤
      growth a T ^ n * 2 * L δ ^ 2 * δ^(1/(n : ℝ)) := by
  have hg : 0 ≤ growth a T := by unfold growth; positivity
  have hs : 1 ≤ L δ ^ 2 := one_le_pow₀ (L_one hδ hδ')
  have he : 2 * (a*T) ≤ growth a T := by
    unfold growth
    have he : 1 ≤ 2 * Real.exp 1 := by linarith only [Real.one_le_exp zero_le_one]
    exact mul_le_mul (le_mul_of_one_le_right zero_le_two he) (by linarith)
      (by positivity) (by positivity)
  calc
    _ = (n.choose 2 : ℝ) * (a*T)^n * 2 * (1 / 2^k) := by rw [mul_pow a T]; ring
    _ ≤ 2^n * (a*T)^n * 2 * δ^(1/(n : ℝ)) := by
      have hc := choose_two_bound n
      have ht := hk.trans (root_dominates hn hδ hδ')
      gcongr
    _ ≤ growth a T ^ n * 2 * δ^(1/(n : ℝ)) := by rw [← mul_pow]; gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hs)
      (by positivity)

theorem price_pos (ha : 0 ≤ a) (hT : 0 ≤ T) (D : ℝ) : 0 < price a T D := by
  unfold price growth
  positivity

theorem combined (ha : 0 ≤ a) (hT : 0 ≤ T) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hn : 1 ≤ n) (hk : 0 < k) (hk' : (k : ℝ) ≤ width D * L δ)
    (ht : 1 / (2 : ℝ) ^ k ≤ δ) :
    (1 + 2 * (n.choose 2 : ℝ) * k) *
      (localConstant n * a^(n-1) * k * δ^(1/(n : ℝ))) * T^(n-1) +
      (n.choose 2 : ℝ) * (2*a^n) * T^n / 2^k ≤
      price a T D ^ n * L δ ^ 2 * δ^(1/(n : ℝ)) := by
  refine (add_le_add (front_bound ha hT hk hk' hδ.le n) (tail_bound ha hT hδ hδ' hn ht)).trans ?_
  unfold price
  rw [mul_pow, ← add_mul, ← add_mul, ← mul_add]
  have hg : 0 ≤ growth a T := by unfold growth; positivity
  have hu : 1 ≤ 36 * Real.exp 1 * width D ^ 2 + 2 := by
    linarith only [show 0 ≤ 36 * Real.exp 1 * width D ^ 2 by positivity]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_self_pow₀ hu (by omega : n ≠ 0)) (pow_nonneg hg n)) (sq_nonneg _)) (by positivity)


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
