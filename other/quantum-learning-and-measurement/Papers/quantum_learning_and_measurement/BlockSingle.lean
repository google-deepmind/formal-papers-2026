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

public import Papers.quantum_learning_and_measurement.BlockFeed

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The Bell experiment through one active specimen

There are no spectator specimens. A trivial register remains for the empty
list. A fresh input followed by the next ordinary turn and a local
permutation restores the same stored Bell invariant on a larger space.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v

namespace Last

variable {B P M N A T C R : Type u}
  [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype C] [DecidableEq C] [Nonempty C] [Fintype R] [DecidableEq R]
  {Ω : Type v} {p : Mat (B × P) → Ω → ℝ} {c : Ω → ℕ} {E : Finset Ω} {r k : ℕ}
  {root : Stage P PUnit.{u + 1}} {openNow : Pending P M} {ρ : Mat (B × P) → Mat (M × R)}

/-- `stored` is given by `Matrix.of fun i j => bell T (i.1.1, i.2) (j.1.1, j.2)`. -/
def stored (T : Type u) [Fintype T] [DecidableEq T] :
    Mat ((T × PUnit.{u+1}) × T) :=
  Matrix.of fun i j => bell T (i.1.1, i.2) (j.1.1, j.2)

omit [Nonempty A] [Nonempty T] in
theorem supplied_stored (i j : (T × PUnit.{u + 1}) × A × T × A) :
    supplied A (stored T) i j =
      bell (T × A) ((i.1.1, i.2.1), i.2.2) ((j.1.1, j.2.1), j.2.2) := by
  rw [supplied_entry, stored, of_apply]
  exact (paired_entry (bell T) ((i.1.1, i.2.1), i.2.2) ((j.1.1, j.2.1), j.2.2)
    |>.symm.trans (congrArg (fun Z => Z ((i.1.1, i.2.1), i.2.2)
      ((j.1.1, j.2.1), j.2.2)) (paired_bell T A)))

omit [Nonempty C] [Nonempty A] [Nonempty T] in
theorem stored_turn :
    route (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm C (T × A)))
      (earlierAction C (supplied A (stored T))) = stored ((T × A) × C) := by
  ext i j
  rw [route, reindex_apply, submatrix_apply, earlier_entry, supplied_stored,
    stored, of_apply, ← paired_bell (T × A) C, paired_entry]
  rfl

omit [Nonempty T] [Nonempty A] [DecidableEq B] in
theorem stored_last (X : Mat (B × T × A)) :
    finalAction (Equiv.refl (T × A)) X (supplied A (stored T)) =
      onRight PUnit.{u+1} (normalized X) := by
  ext i j
  rw [final_entry, ← bell_output, onRight, kroneckerMap_apply]
  have hu : (1 : Mat PUnit.{u+1}) i.1 j.1 = 1 :=
    by rw [Matrix.one_apply, ite_eq_left (Subsingleton.elim _ _)]
  rw [hu, one_mul, channel, of_apply]
  simp_rw [supplied_stored]
  rfl

omit [DecidableEq T] [Nonempty T] in
theorem single_trace (E X : Mat T) :
    Matrix.trace (onRight PUnit.{u+1} E * onRight PUnit.{u+1} X) = Matrix.trace (E * X) := by
  rw [onRight, onRight, ← mul_kronecker_mul, one_mul, trace_kronecker, trace_one]
  simp

end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
