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

public import Mathlib.Data.List.Basic
public import Mathlib.Tactic.DeriveFintype
public import Papers.HeineShephard.Decidability.Machines.Computability

/-!
# Binary tag rules and ordinary Post correspondence
-/

@[expose] public section

namespace Papers.HeineShephard.Machines

/-- Extend a letter-to-word map to source words by concatenation. -/
def spell {α β : Type*} (side : α → List β) (word : List α) : List β :=
  word.flatMap side

theorem spell_append {α β : Type*} (side : α → List β) (left right : List α) :
    spell side (left ++ right) = spell side left ++ spell side right := by
  simp [spell]

/-- A nonempty solution word for a Post correspondence instance. -/
def IsPCPSolution {α β : Type*} (u v : α → List β) (word : List α) : Prop :=
  word ≠ [] ∧ spell u word = spell v word

/-- The two symbols of the restricted binary tag system. -/
inductive TagLetter where
  | b
  | c
  deriving DecidableEq, Inhabited, Repr

instance : Fintype TagLetter :=
  Fintype.ofList [.b, .c] fun letter => by cases letter <;> simp

noncomputable instance : Primcodable TagLetter :=
  finitePrimcodable TagLetter

/-- The variable part of the appendant selected by a tag symbol. -/
def nearyBody (body : List TagLetter) : TagLetter → List TagLetter
  | .b => []
  | .c => body

/-- The complete tag appendant: `b` after `b`, and `body ++ [b]` after `c`. -/
def tagOutput (body : List TagLetter) (letter : TagLetter) : List TagLetter :=
  nearyBody body letter ++ [.b]

end Papers.HeineShephard.Machines
