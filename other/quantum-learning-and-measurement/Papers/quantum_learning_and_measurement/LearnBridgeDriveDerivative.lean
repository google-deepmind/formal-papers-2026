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

public import Papers.quantum_learning_and_measurement.LearnBridgeLinePairs
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Differentiability of the pulse evolution in the signed amplitude
-/

open MeasureTheory Set Filter
open scoped ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Control.Volterra

open Series Probe
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {F Y Z R : ℝ → Op H} {a b r t x y : ℝ}



omit [CompleteSpace H] in
theorem scaled_iter (F : ℝ → Op H) (x t : ℝ) (n : ℕ) :
    iter (pulse F x) 0 n t = x^n • iter F 0 n t := by
  induction n generalizing t with
  | zero => simp [iter]
  | succ n ih =>
    simp only [iter,pulse,ih,smul_mul_assoc,mul_smul_comm,smul_smul,integral_smul,pow_succ]

theorem Generator.amplitude_series (h : Generator F a) (ht : 0 ≤ t) (x : ℝ) :
    HasSum (fun n : ℕ => x^n • iter F 0 n t) (sol F x t) := by
  simpa only [scaled_iter,sol] using evolve_sum (h.pulsed x) ht

omit [CompleteSpace H] in
theorem Generator.derivative_majorant (h : Generator F a) (ht : 0 ≤ t)
    (hy : y ∈ Ioo (-(|x| + 1)) (|x| + 1)) (n : ℕ) :
    ‖((n:ℝ) * y^(n-1)) • iter F 0 n t‖ ≤ bound (2*(|x|+1)*(a*t)) n := by
  have ha := h.nonneg
  have hn : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hp : |y| ≤ |x|+1 := (abs_lt.mpr hy).le
  have hk := (pow_le_pow_left₀ (abs_nonneg _) hp (n-1)).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_left (abs_nonneg _)) (Nat.sub_le n 1))
  rw [norm_smul,Real.norm_eq_abs,abs_mul,Nat.abs_cast,abs_pow]
  refine (mul_le_mul (mul_le_mul hn hk (by positivity) (by positivity))
    (h.uniform (Set.right_mem_Icc.mpr ht) n) (norm_nonneg _) (by positivity)).trans_eq ?_
  simp only [bound,mul_pow,mul_div_assoc']

theorem Generator.differentiable (h : Generator F a) (ht : 0 ≤ t) (x : ℝ) :
    DifferentiableAt ℝ (fun y => sol F y t) x := by
  let g (n : ℕ) (y : ℝ) := y^n • iter F 0 n t
  let g' (n : ℕ) (y : ℝ) := ((n:ℝ) * y^(n-1)) • iter F 0 n t
  have hx : x ∈ Ioo (-(|x|+1)) (|x|+1) := abs_lt.mp (lt_add_one _)
  have hh := hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g')
    (bound_sum (2*(|x|+1)*(a*t))).summable isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => (hasDerivAt_pow n y).smul_const (iter F 0 n t)) (fun n _ hy =>
        h.derivative_majorant ht hy n)
    hx (h.amplitude_series ht x).summable hx
  have he (y : ℝ) : (∑' n, g n y) = sol F y t := (h.amplitude_series ht y).tsum_eq
  simp_rw [he] at hh
  exact hh.differentiableAt


end QuantumLearning.Control.Volterra
end

end Papers.quantum_learning_and_measurement
