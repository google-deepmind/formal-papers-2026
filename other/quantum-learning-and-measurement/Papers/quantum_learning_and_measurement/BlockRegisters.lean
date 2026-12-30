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

public import Papers.quantum_learning_and_measurement.BlockTensor

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Concrete tensor registers

The label set I indexes specimens. The joint space has basis I → D.
We construct the commuting star homomorphisms and identify the product of
local matrices with its entrywise tensor expression.

For a proper subset of remaining sites we keep all labels in the ambient
index type. Consumed coordinates have constant entry 1. This bookkeeping
lets us feed a single positive matrix through an entire adaptive network.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

namespace Registers

variable {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

/-- `tensor` is given by `Matrix.of fun a b => ∏ i ∈ s, x i (a i) (b i)`. -/
def tensor (s : Finset I) (x : I → Mat D) : Mat (I → D) :=
  Matrix.of fun a b => ∏ i ∈ s, x i (a i) (b i)

omit [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] in
theorem tensor_apply (s : Finset I) (x : I → Mat D) (a b : I → D) :
    tensor s x a b = ∏ i ∈ s, x i (a i) (b i) := rfl

omit [DecidableEq D] in
theorem tensor_mul (x y : I → Mat D) :
    tensor univ x * tensor univ y = tensor univ (fun i => x i * y i) := by
  ext a b
  simp only [Matrix.mul_apply, tensor_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : I => D) fun i j =>
    x i (a i) j * y i j (b i)).symm

omit [DecidableEq I] [Fintype D] in
theorem tensor_one : tensor univ (fun _ : I => (1 : Mat D)) = 1 := by
  ext a b
  by_cases h : a = b
  · subst b
    simp [tensor_apply]
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    rw [tensor_apply, Matrix.one_apply_ne h]
    exact prod_eq_zero (mem_univ k) (Matrix.one_apply_ne hk)

omit [Fintype D] in
theorem single_entry (i : I) (M : Mat D) (a b : I → D) :
    tensor univ (Wires.sparse i M) a b =
      M (a i) (b i) * ∏ j ∈ univ.erase i, (1 : Mat D) (a j) (b j) := by
  rw [tensor_apply, ← mul_prod_erase _ _ (mem_univ i)]
  simp only [Wires.sparse, ↓reduceIte]
  congr 1
  exact prod_congr rfl fun j hj => by rw [ite_eq_right (mem_erase.mp hj).1]

omit [Fintype D] in
theorem wire_one (i : I) :
    tensor univ (Wires.sparse i (1 : Mat D)) = 1 := by
  have h : Wires.sparse i (1 : Mat D) = fun _ => 1 := by
    funext k
    simp [Wires.sparse]
  rw [h, tensor_one]

omit [Fintype D] in
theorem wire_scale (i : I) (c : ℂ) (M : Mat D) :
    tensor univ (Wires.sparse i (c • M)) = c • tensor univ (Wires.sparse i M) := by
  ext
  rw [single_entry, Matrix.smul_apply, Matrix.smul_apply, single_entry, smul_mul_assoc]

/-- `wire` in concrete tensor registers. -/
def wire (i : I) : Mat D →⋆ₐ[ℂ] Mat (I → D) where
  toFun M := tensor univ (Wires.sparse i M)
  map_zero' := by ext; simp only [single_entry, Matrix.zero_apply, zero_mul]
  map_one' := wire_one _
  map_add' M N := by ext; simp only [single_entry, Matrix.add_apply, add_mul]
  map_mul' M N := by
    rw [tensor_mul]
    congr 1
    funext j
    unfold Wires.sparse
    split <;> simp
  commutes' c := by rw [Algebra.algebraMap_eq_smul_one, wire_scale, wire_one,
                         Algebra.algebraMap_eq_smul_one]
  map_star' M := by
    ext a b
    simp only [single_entry, star_eq_conjTranspose, conjTranspose_apply, star_mul,
      star_prod]
    simp [Matrix.one_apply, eq_comm, mul_comm]

theorem separated {i j : I} (h : i ≠ j) (M N : Mat D) :
    Commute (wire i M) (wire j N) := by
  unfold Commute SemiconjBy
  change tensor _ _ * tensor _ _ = tensor _ _ * tensor _ _
  rw [tensor_mul, tensor_mul]
  congr 1
  funext k
  unfold Wires.sparse
  split_ifs <;> first | simp | grind

/-- `wires` has type `Wires I D (Mat (I → D))` in concrete tensor registers. -/
def wires (I D : Type*) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] :
    Wires I D (Mat (I → D)) where
  put := wire
  disjoint := separated

theorem embedded (s : Finset I) (x : I → Mat D) :
    (wires I D).pack s x = tensor univ (fun i => if i ∈ s then x i else 1) := by
  induction s using Finset.induction with
  | empty => simp [tensor_one]
  | @insert i s hi ih =>
    rw [Wires.pack_insert _ hi, ih]
    change tensor _ _ * tensor _ _ = _
    rw [tensor_mul]
    congr 1
    funext j
    by_cases h : j = i
    · subst j
      simp [Wires.sparse, hi]
    · simp [Wires.sparse, h]

theorem packed (x : I → Mat D) : (wires I D).pack univ x = tensor univ x := by
  simp only [embedded, mem_univ, ↓reduceIte]

end Registers


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
