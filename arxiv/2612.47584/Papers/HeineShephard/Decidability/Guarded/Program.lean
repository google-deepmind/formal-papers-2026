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

public import Papers.HeineShephard.Decidability.Guarded.Packing
public import Papers.HeineShephard.Decidability.Guarded.Columns
public import Papers.HeineShephard.Decidability.Guarded.Weave

/-!
# Assigning instructions and input to the columns

The number of rows is one modulo d − 1 and exceeds all packing requirements.
The instruction columns lose one leading sample and two or three trailing
samples. In the startup column, the c of the opening guard precedes the
encoding of the input.
-/

@[expose] public section

namespace Papers.HeineShephard.Machines.Guarded

open Undecidability

namespace Program

variable {p : ℕ} (C : CyclicTag p) (h : Fin p) (w : List Bool)

/-- Reserve enough room for every appendant, including the halt signal. -/
def budget : ℕ :=
  Finset.univ.sup fun z : Fin p × Block => required (24 * p) (message C h z.1 z.2)

/-- The chosen number of rows for the given input. -/
def rows : ℕ :=
  (24 * p + 2 + budget C h + required (24 * p) (w.map Kind.bit)) * (24 * p - 1) + 1

theorem sufficient (hp : 2 ≤ p) : 24 * p + 2 + budget C h +
    required (24 * p) (w.map Kind.bit) ≤ rows C h w - 1 := by
  rw [rows, Nat.add_sub_cancel]
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem initial_size (hp : 2 ≤ p) :
    required (24 * p) (w.map Kind.bit) ≤ rows C h w - 1 :=
  (Nat.le_add_left _ _).trans (sufficient C h w hp)

theorem instruction_size (hp : 2 ≤ p) (i : Fin p) (x : Block) :
    required (24 * p) (message C h i x) ≤ rows C h w + 1 + trailing x (offset i) := by
  have hb : required (24 * p) (message C h i x) ≤ budget C h :=
    Finset.le_sup (f := fun z : Fin p × Block => required (24 * p) (message C h z.1 z.2))
      (Finset.mem_univ (i,x))
  have := sufficient C h w hp
  omega

/-- The block list produced at startup. -/
def initial : List Block := pack (24 * p) (w.map Kind.bit) (rows C h w - 1) (24 * p)

/-- The block list produced by one ordinary traversal. -/
def emitted (i : Fin p) (x : Block) : List Block :=
  pack (24 * p) (message C h i x) (rows C h w + 1 + trailing x (offset i)) (column i x)

/-- A column of the appendant, numbered from zero. -/
def tape (j : Fin (24 * p)) : List TagLetter :=
  if j.val = 24 * p - 2 then .c :: tokens (24 * p) (initial C h w)
  else
    match owner p j.val with
    | none => List.replicate (rows C h w) .b
    | some a => ((tokens (24 * p) (emitted C h w a.1 a.2)).drop 1).take (rows C h w)

/-- The appendant, with its terminal b implicit. -/
def output : List TagLetter := body (24 * p) (rows C h w) (tape C h w)

theorem odd (hp : 2 ≤ p) (j : Fin (24 * p)) (ho : j.val % 2 = 1) :
    tape C h w j = List.replicate (rows C h w) .b := by
  rw [tape, ite_eq_right (by omega)]
  cases he : owner p j.val with
  | none => rfl
  | some a =>
    obtain ⟨hn, hc⟩ := owner_some he
    have := (column_bounds a.1 hn).2
    omega

theorem layout (hp : 2 ≤ p) : Layout (24 * p) (rows C h w) (tape C h w) := by
  have hd : 48 ≤ 24 * p := by omega
  have hg := sufficient C h w hp
  refine ⟨hd, by omega, ⟨_, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [tape]
    split
    · rw [List.length_cons, initial, pack_length hd (initial_size C h w hp)]
      omega
    split
    · exact List.length_replicate
    · rename_i a ha
      rw [List.length_take, List.length_drop, emitted,
        pack_length hd (instruction_size C h w hp a.1 a.2)]
      omega
  · intro j hj
    simp [tape, hj]
  · intro j i hc hz
    rw [tape] at hc
    split at hc
    · rename_i hj
      cases i with
      | zero => exact ⟨rfl, hj⟩
      | succ i =>
        rw [List.getElem?_cons_succ, initial] at hc
        exact (pack_guard hd hc (by rwa [show i + 24 * p = i.succ + j.val + 1 by omega])).elim
    split at hc
    · simp [List.getElem?_replicate] at hc
    · rename_i a ha
      rw [List.getElem?_take, List.getElem?_drop, emitted] at hc
      split at hc
      · have he := (owner_some ha).2
        apply False.elim
        apply pack_guard hd hc
        rwa [he, show 1 + i + j.val = i + j.val + 1 by omega]
      · contradiction
  · intro j hj
    rw [odd C h w hp j (by omega)]
    simp [show rows C h w - 1 < rows C h w by omega]

theorem valid (hp : 2 ≤ p) : Valid (24 * p - 1) (output C h w) :=
  (layout C h w hp).valid

private theorem map_bits_primrec : Primrec fun w : List Bool => w.map Kind.bit :=
  Primrec.list_map Primrec.id ((Primrec.dom_finite Kind.bit).comp₂ Primrec₂.right)

theorem rows_primrec : Primrec (rows C h) := by
  have hc := (required_primrec (24 * p)).comp map_bits_primrec
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp
    (Primrec.nat_add.comp (Primrec.const _) hc) (Primrec.const _)) (Primrec.const _)

theorem tape_primrec : Primrec₂ (tape C h) := by
  apply Primrec₂.swap
  apply Primrec.fin_curry₁.mpr
  intro j
  have hr := rows_primrec C h
  by_cases hj : j.val = 24 * p - 2
  · have hm := (pack_primrec (24 * p)).comp (map_bits_primrec.pair
      ((Primrec.nat_sub.comp hr (Primrec.const 1)).pair (Primrec.const (24 * p))))
    exact (Primrec.list_cons.comp (Primrec.const TagLetter.c)
      ((tokens_primrec (24 * p)).comp hm)).of_eq fun _ => by simp [tape, hj, initial]
  cases he : owner p j.val with
  | none =>
    exact (Primrec.list_replicate.comp hr
      (Primrec.const TagLetter.b)).of_eq fun _ => by simp [tape, hj, he]
  | some a =>
    have hn := Primrec.nat_add.comp (Primrec.nat_add.comp hr (Primrec.const 1))
      (Primrec.const (trailing a.2 (offset a.1)))
    have hm := (pack_primrec (24 * p)).comp ((Primrec.const
      (message C h a.1 a.2)).pair (hn.pair (Primrec.const (column a.1 a.2))))
    exact (Primrec.list_take.comp hr (Primrec.list_drop.comp (Primrec.const 1)
      ((tokens_primrec (24 * p)).comp hm))).of_eq fun _ => by simp [tape, hj, he, emitted]

/-- With the program fixed, the entire guarded appendant is primitive
recursive in the initial cyclic word. -/
theorem output_primrec : Primrec (output C h) :=
  Machines.Primrec.list_dropLast.comp
    (Machines.Primrec.weaveTracks (rows_primrec C h) (tape_primrec C h))

end Program

end Papers.HeineShephard.Machines.Guarded
