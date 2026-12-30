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

public import Papers.quantum_learning_and_measurement.LearnBridgeVolterra

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Factorial estimates for ordered integrals on an arbitrary cell
-/

open MeasureTheory Set
noncomputable section
namespace QuantumLearning.Control.Volterra

open Series

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {F G : ℝ → A} {l r t a : ℝ} {m n : ℕ}

theorem bound_antiderivative (a : ℝ) (hlr : l ≤ r) (n : ℕ) :
    (∫ s in Ico l r, a * bound (a*(s-l)) n) = bound (a*(r-l)) (n+1) := by
  have eqb (s : ℝ) : a * bound (a*(s-l)) n = (a^(n+1) / n.factorial) * (s-l)^n := by
    rw [bound, mul_pow, pow_succ]
    ring
  simp_rw [eqb]
  rw [integral_const_mul, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hlr, intervalIntegral.integral_comp_sub_right (fun s => s^n),
    integral_pow, sub_self, zero_pow (by omega : n+1 ≠ 0), sub_zero,
    bound, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow,
    div_eq_mul_inv (_^_ * _^_), mul_inv_rev]
  ring

theorem Generator.estimate (h : Generator F a) (ho : ‖(1 : A)‖ ≤ 1)
    (hlr : l ≤ r) (n : ℕ) : ‖iter F l n r‖ ≤ bound (a*(r-l)) n := by
  induction n generalizing r with
  | zero => simpa [iter,bound] using ho
  | succ n ih =>
    rw [iter, ← bound_antiderivative a hlr]
    have hc : Continuous (fun s => a * bound (a*(s-l)) n) := by unfold bound; fun_prop
    refine norm_integral_le_of_norm_le (hc.integrableOn_Icc.mono_set Ico_subset_Icc_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
    exact (norm_mul_le _ _).trans (mul_le_mul (h.limited s) (ih hs.1)
      (norm_nonneg _) h.nonneg)

theorem Generator.controlled (h : Generator F a) (ho : ‖(1 : A)‖ ≤ 1)
    (hlr : l ≤ r) : Controlled (terms F l r) (a*(r-l)) := h.estimate ho hlr


end QuantumLearning.Control.Volterra
end

end Papers.quantum_learning_and_measurement
