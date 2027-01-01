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

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Papers.HeineShephard.Decidability.Guarded.Basic

/-!
# Block types in the guarded tag system

A token has one c, whose position can be shifted by two letters.
The corresponding block is its expansion by the tag rules.
The bit, padding and halt types use the parameters of Halava–Salo §2.2.
-/

@[expose] public section

namespace Papers.HeineShephard.Machines.Guarded

open Undecidability

/-- A data block, one of two silent pads, or the halt block. -/
inductive Kind where
  | bit (value : Bool)
  | pad (large : Bool)
  | halt
  deriving DecidableEq, Fintype, Repr, Inhabited

noncomputable instance : Primcodable Kind := finitePrimcodable Kind

/-- The extra bit selects the first or the second variant. -/
abbrev Block := Kind × Bool

/-- Number of b's in a token, before and after the letter c combined. -/
def padding (d : ℕ) : Kind → ℕ
  | .bit _ => 3 * d + 24
  | .pad false => 3 * d
  | .pad true => 4 * d
  | .halt => 3 * d + 1

/-- First variant's offset inside the second row. -/
def delta : Kind → ℕ
  | .bit false => 2
  | .bit true => 6
  | .pad false => 10
  | .pad true => 14
  | .halt => 1

/-- Position of the c in the token. -/
def lead (d : ℕ) (x : Block) : ℕ := d + delta x.1 + (if x.2 then 2 else 0)

/-- Last run of b's in the token. -/
def trail (d : ℕ) (x : Block) : ℕ := padding d x.1 - lead d x

/-- The sampled letters that generate a block. -/
def token (d : ℕ) (x : Block) : List TagLetter :=
  List.replicate (lead d x) .b ++ [.c] ++ List.replicate (trail d x) .b

/-- The block physically present in the tag queue. -/
def block (d : ℕ) (U : List TagLetter) (x : Block) : List TagLetter :=
  List.replicate (lead d x) .b ++ (U ++ [.b]) ++ List.replicate (trail d x) .b

/-- Sampled word describing a list of blocks. -/
def tokens (d : ℕ) (X : List Block) : List TagLetter := X.flatMap (token d)

/-- Physical tag queue before dropping the initial offset. -/
def blocks (d : ℕ) (U : List TagLetter) (X : List Block) : List TagLetter :=
  X.flatMap (block d U)

/-- Read the data bits and omit all other blocks. -/
def bits (X : List Block) : List Bool :=
  X.filterMap (fun x => match x.1 with | .bit b => some b | _ => none)

/-- There is no halt block in the indicated list. -/
def Ordinary (X : List Block) : Prop := ∀ x ∈ X, x.1 ≠ .halt

/-- Entry offset of instruction i in the cyclic source. -/
def offset {p : ℕ} (i : Fin p) : ℕ := 24 * p - 2 - 24 * i.val

/-- The j-th column of the appendant contains the prescribed word. -/
def Track (d s j : ℕ) (U V : List TagLetter) : Prop :=
  V.length = s ∧ ∀ i < s, (U ++ [.b])[j + d * i]? = V[i]?

/-- The samples after the internal column, before the next block. -/
def trailing (x : Block) (z : ℕ) : ℕ :=
  match x.1 with
  | .pad false => 2
  | .bit _ => if 24 ≤ z then 2 else 3
  | _ => 3

/-- Only data blocks advance the cyclic instruction. -/
def advance {p : ℕ} (i : Fin p) (x : Block) : Fin p :=
  match x.1 with
  | .bit _ => CyclicTag.shift i 1
  | _ => i

end Papers.HeineShephard.Machines.Guarded
