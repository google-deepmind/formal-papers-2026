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

public import Papers.quantum_learning_and_measurement.LearnBridgeDisk
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Cauchy extraction with the degree raised to the requested order
-/

open Finset Metric
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control

variable {a b z : ℂ} {k n : ℕ} {B : ℝ} {p : ℕ → ℂ}

theorem seriesPoly_deriv (p : ℕ → ℂ) (hn : n ≤ k) :
    iteratedDeriv n (seriesPoly p k) 0 = p n * n.factorial := by
  unfold seriesPoly
  rw [iteratedDeriv_fun_sum (f := fun j z => p j * z ^ j) (by intros; fun_prop)]
  rw [sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_of_le hn))]
  · rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, ite_eq_left rfl]
  · intro i _ hi
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, ite_eq_right (Ne.symm hi),
      Nat.cast_zero, mul_zero]

theorem coefficient_bound (hk : 0 < k) (hn : n ≤ k)
    (h : ∀ x : ℝ, |x| ≤ 1 → ‖seriesPoly p k x‖ ≤ B) :
    ‖p n‖ ≤ B * Real.exp 1 * (k : ℝ)^n := by
  have hd : Differentiable ℂ (seriesPoly p k) := by unfold seriesPoly; fun_prop
  have hh := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (c := 0) n (by positivity : 0 < 1 / (k : ℝ)) hd.diffContOnCl
    (C := B * Real.exp 1) (fun _ hz => disk_bound h (by simpa using le_of_eq (mem_sphere.mp hz)))
  rw [seriesPoly_deriv p hn, norm_mul, Complex.norm_natCast, one_div, inv_pow,
    div_inv_eq_mul] at hh
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (Nat.factorial_pos n) :
    0 < (n.factorial : ℝ))
  exact hh.trans_eq (by ring)


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
