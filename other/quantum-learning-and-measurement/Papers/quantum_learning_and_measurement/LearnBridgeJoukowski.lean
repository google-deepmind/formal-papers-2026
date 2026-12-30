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

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Bounds on the reciprocal roots of the Joukowski map
-/

open Finset Metric
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control

variable {a b z : ℂ} {k n : ℕ} {B : ℝ} {p : ℕ → ℂ}

theorem reciprocal_roots (z : ℂ) :
    ∃ a b : ℂ, a * b = 1 ∧ a + b = 2 * z ∧ ‖a‖ ≤ 1 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (z^2-1) (show 0 < 2 by decide)
  let a := z+s
  let b := z-s
  have h : a*b = 1 := by
    unfold a b
    rw [← sq_sub_sq, hs]
    ring
  have h' : a+b = 2*z := by unfold a b; ring
  by_cases ha : ‖a‖ ≤ 1
  · exact ⟨a,b,h,h',ha⟩
  refine ⟨b,a,mul_comm _ _ |>.trans h,add_comm _ _ |>.trans h',?_⟩
  have hm : ‖a‖ * ‖b‖ = 1 := by rw [← norm_mul, h, norm_one]
  nlinarith only [hm, mul_le_mul_of_nonneg_right (le_of_not_ge ha) (norm_nonneg b)]

theorem reciprocal_bound (hab : a * b = 1) (hz : a + b = 2 * z) :
    ‖b‖ ≤ Real.exp ‖z‖ := by
  have hm : ‖a‖ * ‖b‖ = 1 := by rw [← norm_mul, hab, norm_one]
  have ht : ‖b‖ ≤ 2 * ‖z‖ + ‖a‖ := by
    have hh := norm_sub_le (a+b) a
    rw [add_sub_cancel_left, hz, norm_mul, Complex.norm_ofNat] at hh
    exact hh
  have hs := Real.self_le_sinh_iff.mpr (norm_nonneg z)
  rw [Real.sinh_eq] at hs
  by_contra! h
  have h' : Real.exp (-‖z‖) < ‖a‖ := by linarith
  have hc := mul_lt_mul_of_pos_left h (Real.exp_pos (-‖z‖))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hc
  exact (hc.trans_le (mul_le_mul_of_nonneg_right h'.le (norm_nonneg _))).ne hm.symm

theorem circle_sum (ha : ‖a‖ = 1) :
    a * conj a = 1 ∧ a + conj a = 2 * (a.re : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha, Complex.add_conj]
  simp


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
