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

public import Papers.quantum_learning_and_measurement.LearnBridgeOperatorProduct

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Normalized local test error and the physical rectangle volume
-/

open Finset Metric
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control

variable {a b z : ℂ} {k n : ℕ} {B : ℝ} {p : ℕ → ℂ}
open ProductTest
variable {a h δ : ℝ}

/-- `localConstant` is given by `12 * Real.exp 1 * (2 * Real.exp 1)^((n : ℝ)/2)`. -/
def localConstant (n : ℕ) := 12 * Real.exp 1 * (2 * Real.exp 1)^((n : ℝ)/2)

theorem localConstant_pos (n : ℕ) : 0 < localConstant n := by
  unfold localConstant
  positivity

theorem root_cancel (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    (x^n)^(1/(n : ℝ)) = x := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [← Real.rpow_natCast_mul hx, mul_one_div_cancel hn', Real.rpow_one]

theorem rectangle_scale (ha : 0 < a) (hh : 0 < h) (hδ : 0 ≤ δ) (hn : 1 ≤ n) :
    h^n * (2 * (a^n*2 * rate n ((3 * δ * Real.exp 1 * (k : ℝ)^n / h^n) / (a^n*2)))) ≤
      localConstant n * a^(n-1) * k * δ^(1/(n : ℝ)) * h^(n-1) := by
  let x := (k : ℝ) / (h*a)
  have hx : 0 ≤ x := by unfold x; positivity
  have hc : (3 * δ * Real.exp 1 * (k : ℝ)^n / h^n) / (a^n*2) ≤
      3 * Real.exp 1 * δ * x^n := by
    unfold x
    rw [div_pow, mul_pow]
    field_simp
    linarith only [show 0 ≤ δ * (k : ℝ)^n by positivity]
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have he : (3 * Real.exp 1)^(1/(n : ℝ)) ≤ 3 * Real.exp 1 := by
    exact (Real.rpow_le_rpow_of_exponent_le
      (by linarith only [Real.one_le_exp zero_le_one] : 1 ≤ 3 * Real.exp 1)
      (one_div_le_one_div_of_le zero_lt_one hn')).trans_eq
      (by rw [div_one, Real.rpow_one])
  have hb := Real.rpow_le_rpow (by positivity) hc (by positivity : 0 ≤ 1/(n : ℝ))
  rw [Real.mul_rpow (by positivity) (by positivity), root_cancel hn hx,
    Real.mul_rpow (by positivity) hδ] at hb
  unfold rate
  calc
    _ ≤ h^n * (2 * (a^n*2 * ((2 * Real.exp 1)^((n : ℝ)/2) *
        ((3 * Real.exp 1)^(1/(n : ℝ)) * δ^(1/(n : ℝ)) * x)))) := by gcongr
    _ ≤ h^n * (2 * (a^n*2 * ((2 * Real.exp 1)^((n : ℝ)/2) *
        (3 * Real.exp 1 * δ^(1/(n : ℝ)) * x)))) := by gcongr
    _ = _ := by
      unfold x localConstant
      have hn₁ : a^n = a^(n-1) * a := by rw [← pow_succ, Nat.sub_add_cancel hn]
      have hn₂ : h^n = h^(n-1) * h := by rw [← pow_succ, Nat.sub_add_cancel hn]
      rw [hn₁, hn₂]
      field_simp
      ring


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
