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

public import Papers.quantum_learning_and_measurement.LearnBridgeStack

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An additional completed specimen in a temporal-order block

Generating Bell pairs uses only local isometries. No instrument reads,
measures or discards the retained register.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open Last
open scoped Kronecker

universe u v

variable {B T A C P R : Type u} [Fintype B] [DecidableEq B]
  [Fintype T] [DecidableEq T] [Nonempty T] [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype C] [DecidableEq C] [Nonempty C] [Fintype R] [DecidableEq R]
  [Fintype P] [DecidableEq P]
  {Ω : Type v} {p : Mat (B × P) → Ω → ℝ} {c : Ω → ℕ}
  {E : Finset Ω} {r k : ℕ} {root : Stage P PUnit.{u + 1}}

omit [Fintype R] [DecidableEq R] in
theorem stocked_begin (Y : Mat R) :
    route (Equiv.prodCongr (Equiv.refl _) (Equiv.punitProd R).symm)
      (route (startRegister PUnit.{u+1} R) (onRight PUnit.{u+1} Y)) =
      stocked PUnit.{u+1} Y := by
  ext i j
  rw [route, reindex_apply, submatrix_apply, route, reindex_apply, submatrix_apply,
    onRight, kroneckerMap_apply, stocked, of_apply]
  have hu : ∀ a b : PUnit.{u+1}, (1 : Mat PUnit.{u+1}) a b = 1 :=
    fun a b => by rw [Matrix.one_apply, ite_eq_left (Subsingleton.elim _ _)]
  rw [hu, bell_entry]
  simp only [Subsingleton.elim i.1.1 i.2.1, Subsingleton.elim j.1.1 j.2.1, ite_true,
    invCard, Fintype.card_punit, Nat.cast_one, inv_one]
  rfl

omit [Nonempty T] in
theorem stock_step (Y : Mat (B × P) → Mat R) {rest : Stage P ((T × A) × C)}
    (next : PortTree root r p c (.push rest .empty) k E
      (fun X => stocked ((T × A) × C) (Y X))) :
    PortTree root r p c (.push (.more A C rest) .empty) k E
      (fun X => stocked T (Y X)) := by
  apply PortTree.supply (A := A)
  apply PortTree.earlier
  apply PortTree.local_route (rotateTurn T A C R)
  simpa only [stocked_turn] using next

theorem stock_sequence (Y : Mat (B × P) → Mat R) (pre : Earlier T) (rest : Stage P T)
    (next : PortTree root r p c (.push rest .empty) k E (fun X => stocked T (Y X))) :
    PortTree root r p c (.push (pre.prepend rest) .empty) k E
      (fun X => stocked PUnit.{u+1} (Y X)) := by
  induction pre with
  | nil => exact next
  | turn prev A C ih =>
    rw [Earlier.prepend]
    exact ih _ (stock_step Y next)

theorem stock_one (Y : Mat (B × T × A) → Mat R) (pre : Earlier T)
    {p : Mat (B × T × A) → Ω → ℝ} (hk : k < r)
    (next : PortTree (pre.start A) r p c .empty (k + 1) E
      (fun X => onRight PUnit.{u + 1} (normalized X ⊗ₖ Y X))) :
    PortTree (pre.start A) r p c .empty k E
      (fun X => onRight PUnit.{u+1} (Y X)) := by
  apply PortTree.fresh (by simpa only [Pending.count, add_zero] using hk)
  apply PortTree.local_route (Equiv.punitProd.{u,u} R).symm
  simp_rw [stocked_begin]
  apply stock_sequence Y pre (.last A (Equiv.refl _))
  apply PortTree.supply (A := A)
  apply PortTree.last
  apply PortTree.local_route (rotateLast T A B R)
  simpa only [stocked_last] using next


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
