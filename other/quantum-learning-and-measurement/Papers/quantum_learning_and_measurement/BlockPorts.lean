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

public import Papers.quantum_learning_and_measurement.BlockRouting

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Private memories and remaining ports

A stage identifies the next input and the rest of one specimen's turns.
The private state of the open specimens is indexed by a heterogeneous
product. Reordering this product is only a permutation of whole specimens.
Adjacent switches at arbitrary depths allow any next specimen to be selected.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v

namespace Last

variable {B P M N A T C R : Type u}
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype P] [DecidableEq P] [Nonempty P]
  [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype C] [DecidableEq C] [Nonempty C] [Fintype R] [DecidableEq R]

/-- T is the specimen's current private register. P is its eventual input
to the last operation, with the earlier registers already included. -/
inductive Stage (P : Type u) : Type u → Type (u + 1)
  | last {T : Type u} (A : Type u) [Fintype A] [DecidableEq A] [Nonempty A] (pack : T × A ≃ P) :
      Stage P T
  | more {T : Type u} (A C : Type u) [Fintype A] [DecidableEq A] [Nonempty A]
      [Fintype C] [DecidableEq C] [Nonempty C] (next : Stage P ((T × A) × C)) :
      Stage P T

/-- `Stage.turns` in private memories and remaining ports. -/
def Stage.turns : {T : Type u} → Stage P T → ℕ
  | _, @Stage.last _ _ _ _ _ _ _ => 1
  | _, @Stage.more _ _ _ _ _ _ _ _ _ _ next => next.turns + 1

/-- `Earlier.length` in private memories and remaining ports. -/
def Earlier.length : {T : Type u} → [Fintype T] → [DecidableEq T] → [Nonempty T] →
    Earlier T → ℕ
  | _, _, _, _, .nil => 0
  | _, _, _, _, @Earlier.turn _ _ _ _ pre _ _ _ _ _ _ _ _ => pre.length + 1

/-- Read the ordinary port sequence from first to last. -/
def Earlier.prepend : {T : Type u} → [Fintype T] → [DecidableEq T] → [Nonempty T] →
    Earlier T → Stage P T → Stage P PUnit.{u+1}
  | _, _, _, _, .nil, rest => rest
  | _, _, _, _, @Earlier.turn _ _ _ _ pre A C _ _ _ _ _ _, rest =>
    pre.prepend (.more A C rest)

/-- `Earlier.start` is given by `pre.prepend (.last A (Equiv.refl _))`. -/
def Earlier.start (pre : Earlier T) (A : Type u) [Fintype A] [DecidableEq A] [Nonempty A] :
    Stage (T × A) PUnit.{u+1} := pre.prepend (.last A (Equiv.refl _))

omit [Fintype P] [DecidableEq P] [Nonempty P] in
theorem Earlier.prepend_turns (pre : Earlier T) (rest : Stage P T) :
    (pre.prepend rest).turns = pre.length + rest.turns := by
  induction pre with
  | nil => simp [Earlier.length, Earlier.prepend]
  | turn prev A C ih =>
    rw [Earlier.prepend, ih, Earlier.length, Stage.turns]
    omega

theorem Earlier.start_turns (pre : Earlier T) (A : Type u) [Fintype A] [DecidableEq A]
    [Nonempty A] : (pre.start A).turns = pre.length + 1 := by
  rw [Earlier.start, pre.prepend_turns, Stage.turns]

/-- All open specimens. Only their individual private registers are in M. -/
inductive Pending (P : Type u) : Type u → Type (u + 1)
  | empty : Pending P PUnit.{u+1}
  | push {T M : Type u} (first : Stage P T) (rest : Pending P M) : Pending P (T × M)

/-- `Pending.count` in private memories and remaining ports. -/
def Pending.count : {M : Type u} → Pending P M → ℕ
  | _, .empty => 0
  | _, .push _ rest => rest.count + 1

/-- `Pending.turns` in private memories and remaining ports. -/
def Pending.turns : {M : Type u} → Pending P M → ℕ
  | _, .empty => 0
  | _, .push first rest => first.turns + rest.turns

/-- `swapHead` in private memories and remaining ports. -/
def swapHead (T U M : Type u) : (T × U × M) ≃ (U × T × M) where
  toFun z := (z.2.1, z.1, z.2.2)
  invFun z := (z.2.1, z.1, z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- An adjacent switch after an arbitrary number of untouched specimens. -/
inductive Switch {P : Type u} : {M N : Type u} → Pending P M → Pending P N → (M ≃ N) → Prop
  | front {T U M : Type u} (a : Stage P T) (b : Stage P U) (rest : Pending P M) :
      Switch (.push a (.push b rest)) (.push b (.push a rest))
        (swapHead T U M)
  | deeper {T M N : Type u} (a : Stage P T) {x : Pending P M} {y : Pending P N}
      {e : M ≃ N} (h : Switch x y e) :
      Switch (.push a x) (.push a y) (Equiv.prodCongr (Equiv.refl T) e)

omit [Fintype P] [DecidableEq P] [Nonempty P] [Fintype M] [DecidableEq M]
    [Fintype N] [DecidableEq N] in
theorem Switch.sizes {x : Pending P M} {y : Pending P N} {e : M ≃ N} (h : Switch x y e) :
    x.count = y.count ∧ x.turns = y.turns := by
  induction h with
  | front a b rest => simp [Pending.count, Pending.turns, Nat.add_left_comm]
  | deeper a h ih => simp [Pending.count, Pending.turns, ih.1, ih.2]

end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
