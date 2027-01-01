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

public import Papers.quantum_learning_and_measurement.LearnBridgeScalars

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Balancing the directional variance, block length and number of tests
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

/-- `tilt` is given by `δ * Real.sqrt t / (32 * d)`. -/
def tilt (d t δ : ℝ) := δ * Real.sqrt t / (32 * d)

/-- `budget` is given by `64 * (A + 8) * d ^ 3 / (δ ^ 2 * t * Real.sqrt t)`. -/
def budget (d t δ A : ℝ) := 64 * (A + 8) * d ^ 3 / (δ ^ 2 * t * Real.sqrt t)

variable {t d δ A n p η : ℝ}

theorem tilt_range (hd : 0 < d) (htd : t ≤ d ^ 2) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    0 ≤ tilt d t δ ∧ |tilt d t δ| ≤ 1 / 4 := by
  have hp : 0 ≤ tilt d t δ := by unfold tilt; positivity
  have hs : Real.sqrt t ≤ d := (Real.sqrt_le_iff).mpr ⟨hd.le, htd⟩
  rw [abs_of_nonneg hp]
  refine ⟨hp, ?_⟩
  rw [tilt, div_le_iff₀ (by positivity)]
  nlinarith [Real.sqrt_nonneg t]

theorem variance_factor (hd : 0 < d) (ht : 0 < t) (htd : t ≤ d ^ 2)
    (hp : 0 ≤ p) :
    Real.sqrt t + t * p ≤ d * Real.sqrt t * (p + d⁻¹) := by
  have hs : Real.sqrt t ≤ d := Real.sqrt_le_iff.mpr ⟨hd.le, htd⟩
  have he : t ≤ d * Real.sqrt t := by
    nlinarith [Real.sq_sqrt ht.le, Real.sqrt_nonneg t]
  rw [mul_add, mul_comm d, mul_assoc (Real.sqrt t) d d⁻¹, mul_inv_cancel₀ hd.ne', mul_one]
  rw [add_comm, mul_comm (Real.sqrt t)]
  exact add_le_add_left (mul_le_mul_of_nonneg_right he hp) _

theorem balance (hd : 0 < d) (ht : 0 < t) (htd : t ≤ d ^ 2)
    (hp : 0 ≤ p) (hn : 0 ≤ n) (hδ : 0 ≤ δ) :
    n * (16 * tilt d t δ ^ 2 * (Real.sqrt t + t * p)) -
    tilt d t δ * (n * t * (δ * (p + d⁻¹))) ≤
      -(δ ^ 2 * t * Real.sqrt t * n / (64 * d ^ 2)) := by
  have hs : 0 ≤ tilt d t δ := by unfold tilt; positivity
  calc
    _ ≤ n * (16 * tilt d t δ ^ 2 * (d * Real.sqrt t * (p + d⁻¹))) -
        tilt d t δ * (n * t * (δ * (p + d⁻¹))) := by
      have := variance_factor hd ht htd hp
      gcongr
    _ = -(tilt d t δ * n * t * δ * (p + d⁻¹) / 2) := by
      unfold tilt
      field_simp
      rw [Real.sq_sqrt ht.le]
      ring
    _ ≤ -(tilt d t δ * n * t * δ * (0 + d⁻¹) / 2) := by gcongr
    _ = _ := by unfold tilt; field_simp; ring

theorem budget_tail (hd : 0 < d) (ht : 0 < t) (htd : t ≤ d ^ 2)
    (hp : 0 ≤ p) (hn : 0 ≤ n) (hδ : 0 < δ) (hb : budget d t δ A ≤ n) :
    n * (16 * tilt d t δ ^ 2 * (Real.sqrt t + t * p)) -
    tilt d t δ * (n * t * (δ * (p + d⁻¹))) ≤ -((A + 8) * d) := by
  apply (balance hd ht htd hp hn hδ.le).trans
  rw [neg_le_neg_iff, le_div_iff₀ (by positivity)]
  rw [budget, div_le_iff₀ (by positivity)] at hb
  linarith only [hb]

theorem entropy_cost (d : ℕ) :
    (9 : ℝ) ^ (2 * d) ≤ Real.exp (8 * (d:ℝ)) := by
  have h₂ : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h₄ : 9 ≤ Real.exp 4 := by
    have he : (2 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := by gcongr
    rw [← Real.exp_natCast_mul] at he
    norm_num at he
    linarith
  have hp := pow_le_pow_left₀ (show (0:ℝ) ≤ 9 by norm_num) h₄ (2*d)
  rw [← Real.exp_natCast_mul] at hp
  push_cast at hp
  convert hp using 2
  ring

theorem uniform_tail {d : ℕ} (hd : 0 < d) (ha : 0 ≤ A) :
    (9 : ℝ) ^ (2*d) * (2 * Real.exp (-((A+8) * d))) ≤ 2 * Real.exp (-A) := by
  apply (mul_le_mul_of_nonneg_right (entropy_cost d) (by positivity :
      0 ≤ 2 * Real.exp (-((A+8) * d)))).trans
  rw [mul_left_comm, ← Real.exp_add]
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  gcongr
  nlinarith

/-- `confidence` is given by `2 / η`. -/
def confidence (η : ℝ) := 2 / η

theorem confidence_tail (hη : 0 < η) :
    2 * Real.exp (-confidence η) ≤ η := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm]
  have h := Real.add_one_le_exp (confidence η)
  have hh : confidence η ≤ Real.exp (confidence η) := by linarith
  exact (div_le_iff₀ hη).mp hh


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
