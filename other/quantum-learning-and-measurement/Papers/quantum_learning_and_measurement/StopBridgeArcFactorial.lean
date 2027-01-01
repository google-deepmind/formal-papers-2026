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

public import Papers.quantum_learning_and_measurement.StopBridgeNoiseComplete
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

open Transcript
variable {F : Mat D → Y → ℂ} {T : Y → ℝ} {ε η p q : ℝ}


namespace Arc
variable {u v s α k : ℝ}
open Polynomial
variable {P : Polynomial ℂ}
variable {i j : ℕ} {ρ : ℝ}

theorem factorial_left (i : ℕ) :
    ∏ j ∈ range i, |(i:ℝ)-j| = i.factorial := by
  rw [Nat.factorial_eq_prod_range_add_one,Nat.cast_prod,
    ← prod_range_reflect (fun j => ((j+1:ℕ):ℝ))]
  refine prod_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [show i - 1 - j + 1 = i-j by omega,Nat.cast_sub (by omega),
    abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hj'.le))]

theorem factorial_product (hi : i ≤ n) :
    ∏ j ∈ (range (n+1)).erase i, |(i:ℝ)-j| =
      (i.factorial:ℝ) * (n-i).factorial := by
  induction n, hi using Nat.le_induction with
  | base => rw [range_add_one,erase_insert (notMem_range_self),factorial_left,
      Nat.sub_self,Nat.factorial_zero,Nat.cast_one,mul_one]
  | succ n hn ih =>
    rw [range_add_one,erase_insert_of_ne (show n+1 ≠ i by omega),
      prod_insert (by simp),ih,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
        (by exact_mod_cast (show i ≤ n+1 by omega))),
      show n + 1 - i = n - i + 1 by omega,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,
      Nat.cast_add,Nat.cast_sub hn]
    push_cast
    ring

theorem inverse_factorial (n : ℕ) :
    ∑ i ∈ range (n+1), 1 / ((i.factorial:ℝ) * (n-i).factorial) =
      2^n / (n.factorial:ℝ) := by
  have he : (2:ℝ)^n = ∑ i ∈ range (n+1), (n.choose i:ℝ) := by
    exact_mod_cast (Nat.sum_range_choose n).symm
  rw [he,Finset.sum_div]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.cast_choose ℝ (Nat.le_of_lt_succ (mem_range.mp hi))]
  have h0 : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

theorem exponential_factor (ha : 0 < α) (n : ℕ) :
    (π*n/α)^n * (2^n / (n.factorial:ℝ)) ≤ (2*π*exp 1/α)^n := by
  have h := Real.pow_div_factorial_le_exp (n:ℝ) (by positivity) n
  rw [show exp n = exp 1 ^ n by rw [← exp_natCast_mul,mul_one]] at h
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ (2*π/α)^n by positivity)
  rw [show 2*π*exp 1/α = (2*π/α)*exp 1 by ring,mul_pow (2*π/α)]
  refine le_trans (le_of_eq ?_) hh
  simp only [div_pow,mul_pow]
  ring

end Arc
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
