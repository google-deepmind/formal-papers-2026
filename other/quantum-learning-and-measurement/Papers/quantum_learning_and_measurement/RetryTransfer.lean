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

public import Papers.quantum_learning_and_measurement.RetryDamage

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # From the two-qutrit circuit to the pooled laboratory

The laboratory stores transposed vectors and permits a larger memory.
Stacking the replacement Kraus operators gives one permitted isometry.
Resolving its environment implements the Kraus sum with the same
continuation for each index.
-/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate

open scoped Kronecker

open Pooled
variable {n : ℕ} {J : Type} [Fintype J]

/-- `ket` is given by `Matrix.of fun i _ => ψ z i`. -/
def ket (ψ : State n Port) (z : Answers n) : Ket :=
  Matrix.of fun i _ => ψ z i

lemma ket_operate (ψ : State n Port) (z : Answers n) (K : Op) :
    ket (ψ * Kᵀ) z = K * ket ψ z := by
  ext i j
  simp [ket,Matrix.mul_apply,mul_comm]

lemma ket_tick (ψ : State n Port) (z : Answers n) (i : Fin n) :
    ket (applyGate i ψ) z = tick (z i) * ket ψ z := by
  ext ⟨a,b⟩ j
  simp [ket,tick,applyGate,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]

lemma ket_read (ψ : State n Port) (z g : Answers n) (f : Answers n → ℝ) :
    ∑ a, f a * observed ψ g a z = weight (ket ψ z) * f g := by
  simp [observed,weight_sum,ket,Complex.normSq_eq_norm_sq,mul_comm]

lemma transposed {K : J → Op} (h : valid K) :
    Instrument (U:=fun _ : J => Port) (fun j => (K j)ᵀ) := by
  have he := congrArg Matrix.transpose h
  simp only [Instrument,Matrix.transpose_sum,transpose_mul,transpose_one,
    transpose_conjTranspose,conjTranspose_transpose] at he ⊢
  exact he

/-- `stack` is given by `Matrix.of fun i j => K j.1 j.2 i`. -/
def stack (K : J → Op) : Matrix Port (J × Port) ℂ :=
  Matrix.of fun i j => K j.1 j.2 i

lemma stack_iso {K : J → Op} (h : valid K) : stack K * (stack K)ᴴ = 1 := by
  have he := transposed h
  unfold Instrument at he
  ext i k
  rw [← he]
  simp only [Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type,conjTranspose_apply,
    stack,of_apply,transpose_apply]

variable [DecidableEq J]

/-- `take` is given by `Matrix.of fun u i => if u = (j,i) then 1 else 0`. -/
def take (j : J) : Matrix (J × Port) Port ℂ :=
  Matrix.of fun u i => if u = (j,i) then 1 else 0

lemma take_valid : Instrument (U:=fun _ : J => Port) (take (J:=J)) := by
  unfold Instrument
  ext ⟨i,p⟩ ⟨j,r⟩
  rw [Matrix.sum_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ _),Matrix.mul_apply,
    Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
  · simp [take,Matrix.one_apply]
  · intro a _ ha
    simp [take,Ne.symm ha]
  intro a _ ha
  simp [Matrix.mul_apply,take,Ne.symm ha]

lemma take_apply (ψ : State n (J × Port)) (z : Answers n) (i : J) (k : Port) :
    (ψ * take i) z k = ψ z (i,k) := by
  rw [Matrix.mul_apply]
  simp [take]

lemma substituted (ψ : State n Port) (z : Answers n) (i : Fin n)
    (K : Label → J → Op) (j : J) :
    ket (replace i ψ (fun g => stack (K g)) * take j) z =
      K (z i) j * ket ψ z := by
  ext k u
  rw [ket,of_apply,take_apply]
  simp [replace,stack,Matrix.mul_apply,ket,mul_comm]

end QuantumLearning.GateTetra.Retry

end

end Papers.quantum_learning_and_measurement
