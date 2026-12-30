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

public import Papers.quantum_learning_and_measurement.BlockChoiExperiment

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Executing Bell inputs while retaining an arbitrary previous register

One specimen can be completed in the presence of arbitrary old quantum
data. The unused data remains available for a joint measurement.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open Last
open scoped Kronecker

universe u

variable {B T A C R : Type u} [Fintype B] [DecidableEq B]
  [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A]
  [Fintype C] [DecidableEq C] [Fintype R] [DecidableEq R]

/-- `stocked` is given by `Matrix.of fun i j => bell T (i.1.1, i.2.1) (j.1.1, j.2.1) * Y i.2.2
j.2.2`. -/
def stocked (T : Type u) [Fintype T] [DecidableEq T] (Y : Mat R) :
    Mat ((T × PUnit.{u+1}) × T × R) :=
  Matrix.of fun i j => bell T (i.1.1, i.2.1) (j.1.1, j.2.1) * Y i.2.2 j.2.2

/-- `rotateTurn` in executing Bell inputs while retaining an arbitrary previous register. -/
def rotateTurn (T A C R : Type u) : C × (T × R) × A ≃ ((T × A) × C) × R where
  toFun x := (((x.2.1.1, x.2.2), x.1), x.2.1.2)
  invFun y := (y.1.2, (y.1.1.1, y.2), y.1.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- `rotateLast` in executing Bell inputs while retaining an arbitrary previous register. -/
def rotateLast (T A B R : Type u) : B × (T × R) × A ≃ (B × T × A) × R where
  toFun x := ((x.1, x.2.1.1, x.2.2), x.2.1.2)
  invFun y := (y.1.1, (y.1.2.1, y.2), y.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem stocked_supply (Y : Mat R) (i j : (T × PUnit.{u + 1}) × A × (T × R) × A) :
    supplied A (stocked T Y) i j =
      bell (T × A) ((i.1.1, i.2.1), i.2.2.1.1, i.2.2.2)
        ((j.1.1, j.2.1), j.2.2.1.1, j.2.2.2) * Y i.2.2.1.2 j.2.2.1.2 := by
  rw [supplied_entry, stocked, of_apply, ← paired_bell T A, paired_entry, mul_right_comm]

theorem stocked_turn (Y : Mat R) :
    route (Equiv.prodCongr (Equiv.refl _) (rotateTurn T A C R))
      (earlierAction C (supplied A (stocked T Y))) = stocked ((T × A) × C) Y := by
  ext i j
  rw [route, reindex_apply, submatrix_apply, earlier_entry, stocked_supply,
    stocked, of_apply, ← paired_bell (T × A) C, paired_entry, mul_right_comm]
  rfl

omit [DecidableEq B] in
theorem stocked_last (X : Mat (B × T × A)) (Y : Mat R) :
    route (Equiv.prodCongr (Equiv.refl _) (rotateLast T A B R))
      (finalAction (Equiv.refl (T × A)) X (supplied A (stocked T Y))) =
      onRight PUnit.{u+1} (normalized X ⊗ₖ Y) := by
  ext i j
  rw [route, reindex_apply, submatrix_apply, final_entry, onRight, kroneckerMap_apply,
    kroneckerMap_apply, ← bell_output]
  have hu : (1 : Mat PUnit.{u+1}) i.1 j.1 = 1 :=
    by rw [Matrix.one_apply, ite_eq_left (Subsingleton.elim _ _)]
  rw [hu, one_mul, channel, of_apply, mul_assoc]
  simp_rw [stocked_supply, Finset.sum_mul, mul_assoc]
  rfl


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
