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

public import Papers.quantum_learning_and_measurement.StopBridgeArcDivisors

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

theorem interpolate (hd : P.natDegree ≤ n) (ha : 0 < α) (hp : α ≤ π) (hn : 0 < n)
    (hr : 0 ≤ ρ) (h : ∀ i ∈ range (n + 1), ‖P.eval (site a α n i)‖ ≤ ρ) :
    ‖P.eval 1‖ ≤ ρ * (π*n/α)^n * (2^n / (n.factorial:ℝ)) := by
  have hdeg : P.degree < (#(range (n+1)):WithBot ℕ) := by
    refine degree_le_natDegree.trans_lt ?_
    rw [card_range]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hd)
  have he := Lagrange.eq_interpolate (separated a ha hp hn) hdeg
  have hh := congrArg (eval 1) he
  rw [Lagrange.interpolate_apply,eval_finsetSum] at hh
  rw [hh,← inverse_factorial,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [eval_mul,eval_C,norm_mul,mul_assoc ρ]
  exact mul_le_mul (h i hi) (basis_bound a ha hp hn hi) (norm_nonneg _) hr

theorem arc_bound (hd : AtMost f n) (ha : 0 < α) (hp : α ≤ π) (hr : 0 ≤ ρ)
    (h : ∀ t ∈ Set.Icc a (a + α), ‖f (circle t)‖ ≤ ρ) :
    ‖f 1‖ ≤ ρ * (2*π*exp 1/α)^n := by
  obtain ⟨P,hP,rfl⟩ := hd
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hh := h a ⟨le_rfl,le_add_of_nonneg_right ha.le⟩
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hP)] at hh ⊢
    simpa only [eval_C,pow_zero,mul_one] using hh
  refine le_trans (interpolate (a:=a) hP ha hp hn hr ?_) ?_
  · exact fun i hi => h _ (theta_mem ha hn (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (exponential_factor ha n) hr

theorem interpolate_one (hd : AtMost f n) (hf : f 1 = 1)
    (he : 0 ≤ ε) (he' : ε < 1) (hr : 0 ≤ ρ)
    (h : ∀ z, ‖z‖ = 1 → 2 * ε ≤ ‖z - 1‖ → ‖f z‖ ≤ ρ) :
    1 ≤ ρ * (2*π*exp 1/width ε)^n := by
  have ht : ∀ t ∈ Set.Icc (left ε) (left ε + width ε), ‖f (circle t)‖ ≤ ρ := by
    rw [← width_eq,add_sub_cancel]
    exact fun t h' => h _ (circle_norm _) (qualifies_chord he he'.le h')
  simpa only [hf,norm_one] using arc_bound hd (width_pos he') (width_le he) hr ht

end Arc
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
