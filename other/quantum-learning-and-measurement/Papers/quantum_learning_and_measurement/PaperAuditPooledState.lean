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

public import Papers.quantum_learning_and_measurement.PaperAuditPooledMillion

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A qutrit query on an arbitrary shared memory
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker
variable {n : ℕ} {M L J : Type} [Fintype M] [Fintype L] [Fintype J]

/-- Each row contains unnormalized amplitudes of the laboratory, including
any environment. Rows are indexed by the true list, not by a register to
which the laboratory has access. -/
abbrev State (n : ℕ) (M : Type) := Matrix (Answers n) M ℂ

/-- `gram` is given by `ψ * ψᴴ`. -/
def gram (ψ : State n M) : Mat (Answers n) := ψ * ψᴴ
lemma positive (ψ : State n M) : (gram ψ).PosSemidef :=
  posSemidef_self_mul_conjTranspose _

/-- `rows` is given by `Matrix.of fun p m => ψ p.1 (p.2,m)`. -/
def rows (ψ : State n (D × M)) : Matrix (Answers n × D) M ℂ :=
  Matrix.of fun p m => ψ p.1 (p.2,m)

/-- `block` is given by `rows ψ * (rows ψ)ᴴ`. -/
def block (ψ : State n (D × M)) := rows ψ * (rows ψ)ᴴ

lemma block_positive (ψ : State n (D × M)) : (block ψ).PosSemidef :=
  posSemidef_self_mul_conjTranspose _

lemma gram_reduce (ψ : State n (D × M)) : reduce (block ψ) = gram ψ := by
  ext x y
  simp only [reduce,gram,block,Matrix.mul_apply,conjTranspose_apply,
    rows,of_apply,Fintype.sum_prod_type]

/-- `applyGate` is given by `Matrix.of fun x y => ∑ k, gate (x i) y.1 k * ψ x (k,y.2)`. -/
def applyGate (i : Fin n) (ψ : State n (D × M)) : State n (D × M) :=
  Matrix.of fun x y => ∑ k, gate (x i) y.1 k * ψ x (k,y.2)

omit [Fintype M] in
lemma rows_apply (i : Fin n) (ψ : State n (D × M)) :
    rows (applyGate i ψ) = select (address i) * rows ψ := by
  ext ⟨x,d⟩ m
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · simp [rows,select,applyGate,address]
  intro y _ hy
  simp [select,Ne.symm hy]

lemma physical_call (i : Fin n) (ψ : State n (D × M)) :
    gram (applyGate i ψ) = delivered (address i) (block ψ) := by
  rw [← gram_reduce,block,rows_apply,conjTranspose_mul,delivered,block]
  simp only [Matrix.mul_assoc]

end QuantumLearning.GateTetra.Pooled
end

end Papers.quantum_learning_and_measurement
