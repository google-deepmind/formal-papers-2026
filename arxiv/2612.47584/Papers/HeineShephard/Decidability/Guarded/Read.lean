/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

/- Additional source paper attribution (adapted work):
   Vesa Halava and Ville Salo, The Post Correspondence Problem with Four Pairs.
   https://arxiv.org/abs/2612.09469v2 (10 December 2026).
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   New Lean proofs from the mathematical argument. See README.md for adaptations.
-/

public import Papers.HeineShephard.Decidability.Guarded.Program
public import Papers.HeineShephard.Decidability.Guarded.Shape
public import Papers.HeineShephard.Decidability.Guarded.Traversal

/-!
# Reading the compiled appendant

At a block boundary the queue consists of the waiting blocks with
an initial offset determined by the cyclic instruction. A traversal
appends its output behind every waiting block.
-/

@[expose] public section

namespace Papers.HeineShephard.Machines.Guarded

open Undecidability

namespace Program

variable {p : ℕ} (C : CyclicTag p) (h : Fin p) (w : List Bool)

/-- Initial tag queue, after the opening group in a correspondence. -/
def start : List TagLetter := (output C h w ++ [TagLetter.b]).drop (2 * (24 * p - 1))

/-- The state at a block boundary. -/
def queue (i : Fin p) (X : List Block) : List TagLetter :=
  (blocks (24 * p) (output C h w) X).drop (offset i)

/-- The tag relation for the compiled program. -/
abbrev step := TagStep (24 * p) (tagOutput (output C h w))

theorem length_output (hp : 2 ≤ p) :
    (output C h w ++ [TagLetter.b]).length = 24 * p * rows C h w := by
  rw [output, (layout C h w hp).restore, Layout.serial_length]

theorem begin_run (hp : 2 ≤ p) :
    Relation.TransGen (step C h w) (start C h w)
      (queue C h w ⟨0, by omega⟩ (initial C h w)) := by
  let j : Fin (24 * p) := ⟨24 * p - 2, by omega⟩
  have H := layout C h w hp
  have ht := H.track j
  rw [tape, ite_eq_left (show j.val = 24 * p - 2 from rfl)] at ht
  exact startup H.wide H.tall (length_output C h w hp) ht

theorem read (hp : 2 ≤ p) (i : Fin p) {x : Block} (hx : x.1 ≠ .halt) (X : List Block) :
    Relation.TransGen (step C h w) (queue C h w i (x :: X))
      (queue C h w (advance i x) (X ++ emitted C h w i x)) := by
  have H := layout C h w hp
  have hu := length_output C h w hp
  have hj := (column_bounds i hx).1
  let j : Fin (24 * p) := ⟨column i x, by omega⟩
  have ht := H.track j
  rw [tape, ite_eq_right (show j.val ≠ 24 * p - 2 from hj.ne), owner_column i hx] at ht
  have ht' : trailing x (offset i) ≤ 3 := by
    unfold trailing
    split <;> first | decide | split <;> decide
  have hm := trim_pack H.wide H.tall (instruction_size C h w hp i x) ht' (column i x)
  have he := ordinary_step (W := blocks (24 * p) (output C h w) X) (Y := emitted C h w i x)
    (i := i) H.wide H.tall hu rfl hx ht hm
  have hlo : offset i ≤ (block (24 * p) (output C h w) x).length := by
    rw [guarded_block_length H.wide hu x]
    exact (offset_lt rfl i).le.trans ((Nat.le_mul_of_pos_right _ (by have := H.tall; omega)).trans
      (Nat.le_add_right _ _))
  unfold queue blocks
  rw [List.flatMap_cons, List.drop_append_of_le_length hlo, List.flatMap_append]
  exact he

theorem drain (hp : 2 ≤ p) (i : Fin p) {X : List Block} (hX : Ordinary X) (v : Bool) :
    TagHaltsFrom (24 * p) (tagOutput (output C h w)) (queue C h w i ((.halt, v) :: X)) := by
  have H := layout C h w hp
  refine halt_drain H.wide (length_output C h w hp) rfl ?_ hX v
  intro j hj ho
  have ht := H.track ⟨j, hj⟩
  rwa [odd C h w hp _ ho] at ht

end Program

end Papers.HeineShephard.Machines.Guarded
