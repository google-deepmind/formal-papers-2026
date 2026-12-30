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

public import Papers.quantum_learning_and_measurement.ReceiverFiveBest

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The directional information cost of a randomized continuation
-/

noncomputable section
namespace QuantumLearning.Receiver

variable {f g : ℝ → ℝ} {q r s t p v y : ℝ}

theorem Certified.random
    (hf : Certified q f s) (hg : Certified r g t)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Certified (p*q+(1-p)*r) (Receiver.mix p f g) (p*s+(1-p)*t) := by
  obtain ⟨vs,a,ha,ba⟩ := hf
  obtain ⟨vt,b,hb,bb⟩ := hg
  have hv := mix_var hp hp' (f 0) (g 0) s t
  have hp₁ : 0 ≤ 1-p := sub_nonneg.mpr hp'
  have hx : (p*a)^2 ≤ p*(s-f 0^2)*(p*q) := by
    rw [mul_pow,mul_mul_mul_comm,← sq]
    exact mul_le_mul_of_nonneg_left ba (sq_nonneg _)
  have hy : ((1-p)*b)^2 ≤ (1-p)*(t-g 0^2)*((1-p)*r) := by
    rw [mul_pow,mul_mul_mul_comm,← sq]
    exact mul_le_mul_of_nonneg_left bb (sq_nonneg _)
  refine ⟨(add_nonneg (mul_nonneg hp vs) (mul_nonneg hp₁ vt)).trans hv, _,
    (ha.const_mul p).fun_add (hb.const_mul (1-p)), ?_⟩
  exact (combine (mul_nonneg hp vs) (mul_nonneg hp₁ vt)
    (mul_nonneg hp hq) (mul_nonneg hp₁ hr) hx hy).trans
    (mul_le_mul_of_nonneg_right hv (by positivity))

theorem Certified.observe (hf : Certified q f s) (hg : Certified r g t)
    (hq : 0 ≤ q) (hr : 0 ≤ r) :
    Certified ((q+r)/2+(v*y)^2) (signMean v y f g) ((s+t)/2) := by
  obtain ⟨vs,a,ha,ba⟩ := hf
  obtain ⟨vt,b,hb,bb⟩ := hg
  have hx : (s+t)/2-(signMean v y f g 0)^2 =
      ((s-f 0^2)+(t-g 0^2))/2 + ((f 0-g 0)/2)^2 := by
    simp only [signMean,mul_zero,Real.sin_zero]; ring
  have hfresh : ((a+b)/2)^2 ≤ ((s-f 0^2)+(t-g 0^2))/2 * ((q+r)/2) := by
    linarith only [combine vs vt hq hr ba bb]
  have hx₀ : 0 ≤ ((s-f 0^2)+(t-g 0^2))/2 := by positivity
  refine ⟨by rw [hx]; exact add_nonneg hx₀ (sq_nonneg _), _, sign_response ha hb, ?_⟩
  rw [hx]
  exact combine hx₀ (sq_nonneg _) (by positivity) (sq_nonneg _) hfresh (le_of_eq (mul_pow _ _ _))

theorem strict_random_left {u : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (h : q < u) (h' : r ≤ u) :
    p*q+(1-p)*r < u := by
  linarith only [mul_lt_mul_of_pos_left h hp,
    mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr hp')]

theorem strict_random_right {u : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (h : q ≤ u) (h' : r < u) :
    p*q+(1-p)*r < u := by
  linarith only [mul_le_mul_of_nonneg_left h hp,
    mul_lt_mul_of_pos_left h' (sub_pos.mpr hp')]

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
