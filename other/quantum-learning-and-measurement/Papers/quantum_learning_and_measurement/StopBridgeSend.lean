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

public import Papers.quantum_learning_and_measurement.StopBridgeCutsYoung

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


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}
variable {J K : Mat (D × D)} {ρ σ : Mat (D × E)}

/-- `send` is given by `Matrix.of fun i j => ∑ k, ∑ l, J (i.1,k) (j.1,l) * ρ (k,i.2) (l,j.2)`. -/
def send (J : Mat (D × D)) (ρ : Mat (D × E)) : Mat (D × E) :=
  Matrix.of fun i j => ∑ k, ∑ l, J (i.1,k) (j.1,l) * ρ (k,i.2) (l,j.2)

omit [DecidableEq D] [DecidableEq E] [Fintype E] in
theorem send_sub (J K : Mat (D × D)) (ρ : Mat (D × E)) :
    send (J-K) ρ = send J ρ - send K ρ := by
  ext i j
  simp [send,sub_mul,sum_sub_distrib]

omit [DecidableEq D] [DecidableEq E] [Fintype E] in
theorem send_difference (J : Mat (D × D)) (ρ σ : Mat (D × E)) :
    send J (ρ-σ) = send J ρ - send J σ := by
  ext i j
  simp [send,mul_sub,sum_sub_distrib]

omit [DecidableEq D] [DecidableEq E] [Fintype E] in
theorem send_sum (J : X → Mat (D × D)) (ρ : Mat (D × E)) :
    send (∑ x, J x) ρ = ∑ x, send (J x) ρ := by
  ext i j
  simp only [send,Matrix.of_apply,Matrix.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm (f:=fun x k => ∑ l, J x (i.1,k) (j.1,l) * ρ (k,i.2) (l,j.2))]
  exact sum_congr rfl fun _ _ => sum_comm

omit [DecidableEq D] in
theorem send_choi (V : Mat D) (ρ : Mat (D × E)) :
    send (choiOp V) ρ = extended E V * ρ * (extended E V)ᴴ := by
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  simp only [send, choiOp, vecMulVec, choiKet, Pi.star_apply, RCLike.star_def, of_apply,
    extended, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Fintype.sum_prod_type, sum_ite_eq, mem_univ, ↓reduceIte,
    conjTranspose_apply, star_ite, star_zero, sum_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq D] in
theorem send_pure (V : Mat D) (a : Col (D × E)) :
    send (choiOp V) (project a) = project (extended E V * a) := by
  rw [send_choi,project,project,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [DecidableEq E] in
theorem send_trace (h : Channel J) (ρ : Mat (D × E)) : (send J ρ).trace = ρ.trace := by
  have ht (k l : D) : ∑ i, J (i,k) (i,l) = (1:Mat D) k l := by
    change traceOut J k l = _
    rw [h.2]
  simp only [Matrix.trace,Matrix.diag_apply,send,Matrix.of_apply,Fintype.sum_prod_type]
  rw [sum_comm,sum_comm (f:=fun k a => ρ (k,a) (k,a))]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  simp [← Finset.sum_mul,ht,Matrix.one_apply]

end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
