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

public import Papers.quantum_learning_and_measurement.BlockPair

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Physical realization of the hard family for any finite number of turns

Earlier turns store their inputs and hand out half of a fresh maximally
entangled pair. The last operation is the channel on the whole stored
register and the final input. On independent Bell inputs this realizes
exactly the normalized Choi matrix X/D.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u

namespace Last

variable {T A B R : Type u} [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype R] [DecidableEq R]

/-- The index T accumulates all earlier inputs and outputs. The unit type
indicates no earlier turns. -/
inductive Earlier : (T : Type u) → [Fintype T] → [DecidableEq T] → [Nonempty T] → Type (u + 1)
  | nil : Earlier PUnit.{u+1}
  | turn {T : Type u} [Fintype T] [DecidableEq T] [Nonempty T]
      (prev : Earlier T) (A B : Type u)
      [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B] :
      Earlier ((T × A) × B)

namespace Earlier

/-- At an ordinary earlier turn the register contains the old device memory
T, the incoming A, and an arbitrary reference R. Retain A, retain the first
new B, and give the second new B to the reference side. -/
def deliver (B : Type u) [Fintype B] [DecidableEq B] (_ : Earlier T)
    (ρ : Mat ((T × A) × R)) : Mat (((T × A) × B) × (R × B)) := paired B ρ

omit [Nonempty A] in
theorem deliver_tp (pre : Earlier T) (ρ : Mat ((T × A) × R)) :
    Matrix.trace (pre.deliver B ρ) = Matrix.trace ρ := by
  rw [deliver, paired, trace_mul_cycle, addPair_iso, one_mul]

/-- Independent Bell inputs. The outer pairing in each step is the actual
device isometry. The inner pairing introduces the next test input. -/
def state : {T : Type u} → [Fintype T] → [DecidableEq T] → [Nonempty T] →
    Earlier T → Mat (T × T)
  | _, _, _, _, .nil => 1
  | _, _, _, _, @Earlier.turn _ _ _ _ prev A B _ _ _ _ _ _ => prev.deliver B (paired A prev.state)

theorem bell_state (pre : Earlier T) : pre.state = bell T := by
  induction pre with
  | nil =>
    rw [state]
    ext ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
    simp [bell_entry, invCard]
  | turn prev A B ih =>
    rw [state, deliver, ih, paired_bell, paired_bell]

/-- Product of the sizes of all the ports in the prefix. -/
def dimension : {T : Type u} → [Fintype T] → [DecidableEq T] → [Nonempty T] →
    Earlier T → ℕ
  | _, _, _, _, .nil => 1
  | _, _, _, _, @Earlier.turn _ _ _ _ prev A B _ _ _ _ _ _ => prev.dimension * Fintype.card A *
      Fintype.card B

theorem card (pre : Earlier T) : Fintype.card T = pre.dimension := by
  induction pre with
  | nil => simp [dimension]
  | turn prev A B ih => rw [dimension, Fintype.card_prod, Fintype.card_prod, ih]

/-- Include the last input and last output. -/
theorem full_card (pre : Earlier T) (A B : Type u) [Fintype A] [Fintype B] :
    Fintype.card (B × T × A) = pre.dimension * Fintype.card A * Fintype.card B := by
  rw [Fintype.card_prod, Fintype.card_prod, pre.card, mul_comm]

/-- `test` is given by `channel X (paired A pre.state)`. -/
def test (pre : Earlier T) (X : Mat (B × T × A)) : Mat (B × T × A) :=
  channel X (paired A pre.state)

omit [Nonempty A] [Nonempty B] [DecidableEq B] in
theorem output (pre : Earlier T) (X : Mat (B × T × A)) :
    pre.test X = normalized X := by
  rw [test, pre.bell_state, paired_bell, bell_output]

omit [DecidableEq B] in
theorem output_state (pre : Earlier T) {X : Mat (B × T × A)} (hx : Device X) :
    0 ≤ pre.test X ∧ Matrix.trace (pre.test X) = 1 := by
  classical
  rw [test, pre.bell_state, paired_bell]
  exact ⟨channel_positive hx.1 (bell_positive _), (channel_tp X hx _).trans (bell_trace _)⟩

end Earlier
end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
