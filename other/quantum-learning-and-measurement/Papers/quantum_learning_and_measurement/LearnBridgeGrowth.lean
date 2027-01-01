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

public import Papers.quantum_learning_and_measurement.LearnBridgeCutoff
public import Papers.quantum_learning_and_measurement.LearnBridgeRectangleScale
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Constants uniform in the order of the moment
-/

noncomputable section
namespace QuantumLearning.Control

variable {n k : ℕ} {a T D δ : ℝ}

/-- `growth` is given by `2 * (2 * Real.exp 1) * (1 + a*T)`. -/
def growth (a T : ℝ) := 2 * (2 * Real.exp 1) * (1 + a*T)

/-- `price` is given by `growth a T * (36 * Real.exp 1 * width D ^ 2 + 2)`. -/
def price (a T D : ℝ) := growth a T * (36 * Real.exp 1 * width D ^ 2 + 2)

theorem choose_two_bound (n : ℕ) : (n.choose 2 : ℝ) ≤ 2^n := by
  exact_mod_cast Nat.choose_le_two_pow n 2

theorem exponent_bound (n : ℕ) :
    (2 * Real.exp 1)^((n : ℝ)/2) ≤ (2 * Real.exp 1)^n := by
  have he : 1 ≤ 2 * Real.exp 1 := by linarith only [Real.one_le_exp zero_le_one]
  exact (Real.rpow_le_rpow_of_exponent_le he
    (show (n : ℝ)/2 ≤ n by linarith only [Nat.cast_nonneg (α := ℝ) n])).trans_eq
      (Real.rpow_natCast _ _)

theorem front_bound (ha : 0 ≤ a) (hT : 0 ≤ T) (hk : 0 < k)
    (hk' : (k : ℝ) ≤ width D * L δ) (hδ : 0 ≤ δ) (n : ℕ) :
    (1 + 2 * (n.choose 2 : ℝ) * k) *
      (localConstant n * a^(n-1) * k * δ^(1/(n : ℝ))) * T^(n-1) ≤
      growth a T ^ n * (36 * Real.exp 1 * width D ^ 2) * L δ ^ 2 * δ^(1/(n : ℝ)) := by
  have hk₁ : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hb : 1 ≤ (2 : ℝ)^n := one_le_pow₀ one_le_two
  have hc : 1 + 2 * (n.choose 2 : ℝ) * k ≤ 3 * 2^n * k := by
    have h₁ := mul_le_mul_of_nonneg_right (choose_two_bound n) (Nat.cast_nonneg (α := ℝ) k)
    nlinarith only [h₁, one_le_mul_of_one_le_of_one_le hb hk₁]
  have ht : (a*T)^(n-1) ≤ (1+a*T)^n :=
    (pow_le_pow_left₀ (by positivity) (by linarith : a*T ≤ 1+a*T) _).trans
      (pow_le_pow_right₀ (by linarith only [mul_nonneg ha hT]) (by omega))
  unfold localConstant
  calc
    _ ≤ 3 * 2^n * k * (12 * Real.exp 1 * (2 * Real.exp 1)^n *
        a^(n-1) * k * δ^(1/(n : ℝ))) * T^(n-1) := by
      have he := exponent_bound n
      gcongr
    _ = 36 * Real.exp 1 * 2^n * (2 * Real.exp 1)^n *
        (a*T)^(n-1) * (k : ℝ)^2 * δ^(1/(n : ℝ)) := by rw [mul_pow a T]; ring
    _ ≤ 36 * Real.exp 1 * 2^n * (2 * Real.exp 1)^n *
        (1+a*T)^n * (width D * L δ)^2 * δ^(1/(n : ℝ)) := by gcongr
    _ = _ := by unfold growth; simp only [mul_pow]; ring


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
