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

public import Papers.quantum_learning_and_measurement.StopBridgeArcSites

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

theorem divisor_bound (a : ℝ) (ha : 0 < α) (hp : α ≤ π) (hn : 0 < n)
    (hi : i ≤ n) (hj : j ≤ n) (hne : i ≠ j) :
    ‖(Lagrange.basisDivisor (site a α n i) (site a α n j)).eval 1‖ ≤
      (π*n/α) / |(i:ℝ)-j| := by
  have h : 0 < |(i:ℝ)-j| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
  have hd := spacing a ha hp hn hi hj
  have hd' := (mul_pos (by positivity) h).trans_le hd
  have hu := norm_sub_le (1:ℂ) (site a α n j)
  rw [norm_one,site,circle_norm] at hu
  rw [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,eval_C,norm_mul,norm_inv,
    ← div_eq_inv_mul]
  refine (div_le_div_of_nonneg_right hu hd'.le).trans ?_
  rw [div_le_iff₀ hd']
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hd (by positivity))
  field_simp
  norm_num

theorem basis_bound (a : ℝ) (ha : 0 < α) (hp : α ≤ π) (hn : 0 < n)
    (hi : i ∈ range (n + 1)) :
    ‖(Lagrange.basis (range (n+1)) (site a α n) i).eval 1‖ ≤
      (π*n/α)^n * (1 / ((i.factorial:ℝ) * (n-i).factorial)) := by
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Lagrange.basis,eval_prod,norm_prod]
  refine le_trans (b:=∏ j ∈ (range (n+1)).erase i, (π*n/α) / |(i:ℝ)-j|) ?_ ?_
  · refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => ?_
    obtain ⟨hji,hj⟩ := mem_erase.mp hj
    exact divisor_bound a ha hp hn hi' (Nat.le_of_lt_succ (mem_range.mp hj)) hji.symm
  · rw [prod_div_distrib,prod_const,card_erase_of_mem hi,card_range,
      Nat.add_sub_cancel,factorial_product hi',mul_one_div]

end Arc
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
