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

public import Papers.quantum_learning_and_measurement.StopBridgeArcPenalty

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

theorem poly_inside (P : Polynomial ℂ) : inside (fun z => P.eval z) :=
  fun z _ => P.differentiable.analyticAt z

theorem poly_degree (P : Polynomial ℂ) (hn : P.eval 1 ≠ 0)
    (ha : 0 ≤ a) (hb : b ≤ 2 * π) (hab : a < b) (hp : b - a ≤ π) :
    penalty a b (fun z => P.eval z) ≤ (b-a) * scale (b-a) * P.natDegree := by
  by_cases h0 : P.natDegree = 0
  · simp only [h0,Nat.cast_zero,mul_zero]
    rw [eq_C_of_natDegree_eq_zero h0]
    simp only [eval_C,(constant hab.le _).le]
  have hd : P.degree ≠ 0 := by
    intro hd
    exact h0 (by simp [Polynomial.natDegree,hd])
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root P hd
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr hz
  have he : (fun w => P.eval w) = fun w => (w-z)*Q.eval w := by
    simp [hQ]
  simp only [hQ,eval_mul,eval_sub,eval_X,eval_C] at hn
  have hq := right_ne_zero_of_mul hn
  have hd' : P.natDegree = 1 + Q.natDegree := by
    rw [hQ,natDegree_mul (X_sub_C_ne_zero _) (show Q ≠ 0 by
      intro h
      simp [h] at hq),natDegree_X_sub_C]
  have hh := poly_degree Q hq ha hb hab hp
  rw [he,penalty_mul ha hb (fun w _ => by fun_prop) (poly_inside Q) hn,hd',
    Nat.cast_add,Nat.cast_one,mul_add,mul_one]
  exact add_le_add (root ha hb hab hp (left_ne_zero_of_mul hn)) hh
termination_by P.natDegree
decreasing_by omega

theorem polynomial (hn : P.eval 1 ≠ 0) (hd : P.natDegree ≤ n)
    (ha : 0 ≤ a) (hb : b ≤ 2 * π) (hab : a < b) (hp : b - a ≤ π) :
    penalty a b (fun z => P.eval z) ≤ (b-a) * scale (b-a) * n := by
  refine (poly_degree P hn ha hb hab hp).trans ?_
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hd)
    (mul_nonneg (sub_nonneg.mpr hab.le) (scale_pos (sub_pos.mpr hab) hp).le)

end Arc
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
