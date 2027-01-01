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

public import Papers.quantum_learning_and_measurement.StopBridgeCounts

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Finset Filter Topology
noncomputable section
namespace QuantumLearning.ResetInventory
open StopTail


namespace Mass
variable {k n : ℕ} {r : Fin k → ℝ}

theorem tilted_upper {u : ℝ} (hu : 0 ≤ u) (h : u ≤ 1) :
    (1 + u/2) * (Real.exp (u/8) - 1) - (u/8)*(1+u) ≤ -(u^2/32) := by
  have ht : u/8 < 1 := by linarith
  have he := Real.exp_bound_div_one_sub_of_interval (by positivity) ht
  have ha : (1 + u/2) * (Real.exp (u/8) - 1) ≤ (u/8) * (1 + 3*u/4) := by
    have hb := sub_le_sub he (le_refl (1 : ℝ))
    refine (mul_le_mul_of_nonneg_left hb (show 0 ≤ 1+u/2 by positivity)).trans ?_
    have hc : 1 / (1-u/8) - 1 = (u/8)/(1-u/8) := by
      rw [div_sub_one (sub_ne_zero.mpr ht.ne'), sub_sub_cancel]
    rw [hc,← mul_div_assoc]
    apply (div_le_iff₀ (by linarith : 0 < 1-u/8)).mpr
    nlinarith only [sq_nonneg u,mul_le_mul_of_nonneg_left h (sq_nonneg u)]
  linarith only [ha]

theorem high (h : Mass r) (j : Fin k) {q u : ℝ} (hq : 0 ≤ q)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hr : r j ≤ (1 + u / 2) * q)
    {A : Word n k → Prop}
    (ha : ∀ ω, A ω → (1 + u) * n * q ≤ (count ω j : ℝ)) :
    chance r A ≤ Real.exp (-((n : ℝ)*q*u^2/32)) := by
  have hp : 0 ≤ Real.exp (u/8) - 1 := sub_nonneg.mpr
    (Real.one_le_exp_iff.mpr (by positivity))
  have he := mul_le_mul_of_nonneg_right hr hp
  refine (h.count_tail j (u/8) ((u/8)*((1+u)*n*q)) A
    (fun ω hw => mul_le_mul_of_nonneg_left (ha ω hw) (by positivity))).trans ?_
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_left (tilted_upper hu hu')
    (show 0 ≤ (n : ℝ)*q by positivity)
  linarith only [hh,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n)]

theorem low (h : Mass r) (j : Fin k) {u : ℝ} (hu : 0 ≤ u) {A : Word n k → Prop}
    (ha : ∀ ω, A ω → (count ω j : ℝ) ≤ (1 - u) * n * r j) :
    chance r A ≤ Real.exp (-((n : ℝ)*r j*u^2/4)) := by
  have he : Real.exp (-(u/2)) ≤ 1 / (1+u/2) := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _)
  have ht : Real.exp (-(u/2)) - 1 + (u/2)*(1-u) ≤ -(u^2/4) := by
    have hb : 1/(1+u/2) ≤ 1 - u/2 + u^2/4 := by
      apply (div_le_iff₀ (by positivity : 0 < 1+u/2)).mpr
      nlinarith only [show 0 ≤ u^3 by positivity]
    linarith only [he,hb]
  have hr := h.positive j
  refine (h.count_tail j (-(u/2)) ((-(u/2))*((1-u)*n*r j)) A
    (fun ω hw => mul_le_mul_of_nonpos_left (ha ω hw) (by linarith))).trans ?_
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ (n : ℝ)*r j by positivity)]

end Mass
end QuantumLearning.ResetInventory
end

end Papers.quantum_learning_and_measurement
