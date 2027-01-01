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

public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.ProdSigma
public import Papers.HeineShephard.Decidability.Guarded.Blocks

/-!
# The tracks reserved for cyclic instructions

Every instruction and ordinary variant reads a separate even column.
Column d − 2 is left for startup. Lookup uses a finite list, independent
of both the input and the length of the appendant.
-/

@[expose] public section

namespace Papers.HeineShephard.Machines.Guarded

open Undecidability

variable {p : ℕ}

/-- The column read by block x when i is the active instruction. -/
def column (i : Fin p) (x : Block) : ℕ := offset i + 24 * p - lead (24 * p) x

private theorem residue (x : Block) (hx : x.1 ≠ .halt) :
    2 ≤ delta x.1 + (if x.2 then 2 else 0) ∧
    delta x.1 + (if x.2 then 2 else 0) ≤ 16 ∧
    (delta x.1 + (if x.2 then 2 else 0)) % 2 = 0 := by
  revert hx x
  decide

private theorem same_variant {x y : Block}
    (h : delta x.1 + (if x.2 then 2 else 0) = delta y.1 + (if y.2 then 2 else 0)) :
    x = y := by
  have he : Function.Injective (fun a : Block => delta a.1 + (if a.2 then 2 else 0)) := by
    unfold Function.Injective
    decide
  exact he h

theorem column_bounds (i : Fin p) {x : Block} (hx : x.1 ≠ .halt) :
    column i x < 24 * p - 2 ∧ column i x % 2 = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := residue x hx
  unfold column offset lead
  omega

theorem column_injective {i j : Fin p} {x y : Block} (hx : x.1 ≠ .halt) (hy : y.1 ≠ .halt)
    (h : column i x = column j y) : (i, x) = (j, y) := by
  obtain ⟨h₁, h₂, _⟩ := residue x hx
  obtain ⟨h₃, h₄, _⟩ := residue y hy
  unfold column offset lead at h
  have he : i = j := Fin.ext (by omega)
  subst j
  have hxy : x = y := same_variant (by omega)
  exact congrArg (Prod.mk i) hxy

/-- The eight permitted ordinary variants. -/
def ordinaryBlocks : List Block :=
  [.bit false, .bit true, .pad false, .pad true].flatMap
    (fun a => [(a, false), (a, true)])

private theorem ordinaryBlocks_mem (x : Block) (hx : x.1 ≠ .halt) :
    x ∈ ordinaryBlocks := by
  revert hx x
  decide

/-- Identify the owner of the column, if it has one. -/
def owner (p j : ℕ) : Option (Fin p × Block) :=
  ((List.finRange p).product ordinaryBlocks).find? fun a =>
    decide (a.2.1 ≠ .halt ∧ column a.1 a.2 = j)

theorem owner_some {j : ℕ} {a : Fin p × Block} (h : owner p j = some a) :
    a.2.1 ≠ .halt ∧ column a.1 a.2 = j := by
  unfold owner at h
  have ht := List.find?_some h
  exact of_decide_eq_true ht

theorem owner_column (i : Fin p) {x : Block} (hx : x.1 ≠ .halt) :
    owner p (column i x) = some (i, x) := by
  cases h : owner p (column i x) with
  | none =>
    have hm := List.find?_eq_none.mp h (i,x)
      (List.mem_product.mpr ⟨List.mem_finRange _, ordinaryBlocks_mem x hx⟩)
    exact (hm (decide_eq_true ⟨hx, rfl⟩)).elim
  | some a =>
    obtain ⟨ha, he⟩ := owner_some h
    exact congrArg some (column_injective ha hx he)

/-- List of significant symbols to be emitted by an ordinary block. -/
def message (C : CyclicTag p) (h i : Fin p) (x : Block) : List Kind :=
  match x.1 with
  | .bit true => if i = h then [.halt] else (C.appendant i).map Kind.bit
  | _ => []

end Papers.HeineShephard.Machines.Guarded
