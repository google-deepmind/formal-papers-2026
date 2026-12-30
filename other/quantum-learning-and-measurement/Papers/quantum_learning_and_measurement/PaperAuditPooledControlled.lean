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

public import Papers.quantum_learning_and_measurement.PaperAuditPooledRead

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Charged Gram matrices for a call on a chosen wire
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

variable {G : Type} [Fintype G] [DecidableEq G]

/-- `select` is given by `Matrix.of fun i j => if i.1 = j.1 then gate (g i.1) i.2 j.2 else 0`. -/
def select (g : G → Label) : Mat (G × D) :=
  Matrix.of fun i j => if i.1 = j.1 then gate (g i.1) i.2 j.2 else 0

/-- `carryWire` is given by `M ⊗ₖ (1:Mat D)`. -/
def carryWire (M : Mat G) := M ⊗ₖ (1:Mat D)

lemma propagate (M : Mat G) (g : G → Label) (x y : G) (i j : D) :
    (carryWire M * select g) (x,i) (y,j) = M x y * gate (g y) i j := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single_of_mem y (Finset.mem_univ _)]
  · simp [carryWire,select,Matrix.one_apply]
  intro m _ hm
  simp [select,hm]

lemma pull_entry (M : Mat G) (g : G → Label) (x y : G) (i j : D) :
    ((select g)ᴴ * carryWire M * select g) (x,i) (y,j) =
      M x y * ((gate (g x))ᴴ * gate (g y)) i j := by
  rw [Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · rw [Matrix.mul_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [conjTranspose_apply,propagate,conjTranspose_apply]
    simp only [select,of_apply,ite_true]
    ring
  intro m _ hm
  simp [select,hm]

lemma isometry (g : G → Label) : (select g)ᴴ * select g = 1 := by
  have he : carryWire (1:Mat G) = 1 := one_kronecker_one
  ext ⟨x,i⟩ ⟨y,j⟩
  have hx := pull_entry 1 g x y i j
  rw [he,Matrix.mul_one] at hx
  rw [hx]
  by_cases h : x = y
  · subst y; simp [gate_valid,Matrix.one_apply]
  simp [h]

end QuantumLearning.GateTetra.Pooled
end

end Papers.quantum_learning_and_measurement
