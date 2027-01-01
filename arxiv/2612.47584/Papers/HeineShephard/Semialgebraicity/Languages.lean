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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import PaperLib.ModelTheory.Geometric.OMinimal.Basic
public import Papers.HeineShephard.Semialgebraicity.Field

namespace Papers.HeineShephard

/-!
# Naming exactly one coefficient predicate

The signature below contains 0, 1, addition, multiplication, order, one
relation symbol for the coefficient locus, and, optionally, just one unary
function symbol. In particular `none` adds no function. In contrast to
the parameter convention for o-minimality, all the atomic graphs here
are defined over the empty parameter set.
-/

@[expose] public section Languages
noncomputable section

open FirstOrder FirstOrder.Language

section GlobalResults

theorem relation_definable {L : Language} [L.Structure ℝ]
    {m : ℕ} (R : L.Relations m) :
    (∅ : Set ℝ).Definable L {x : Fin m → ℝ | Structure.RelMap R x} := by
  rw [Set.empty_definable_iff]
  refine ⟨R.formula Term.var, ?_⟩
  ext x
  simp

namespace Predicate

/-- Constant, arithmetic and optional unary operation symbols indexed by arity. -/
inductive Op (extra : Bool) : ℕ → Type
  | zero : Op extra 0
  | one : Op extra 0
  | add : Op extra 2
  | mul : Op extra 2
  | unary (h : extra = true) : Op extra 1

/-- Relation symbols for order and membership in the m-coordinate locus. -/
inductive Rel (m : ℕ) : ℕ → Type
  | le : Rel m 2
  | locus : Rel m m

variable {ι : Type} [Fintype ι]

/-- First-order language with a locus predicate and optionally one extra unary function. -/
def language (_P : Set (ι → ℝ)) (G : Option (ℝ → ℝ)) : Language :=
  ⟨Op G.isSome, Rel (Fintype.card ι)⟩

variable (P : Set (ι → ℝ)) (G : Option (ℝ → ℝ))

instance : (language P G).Structure ℝ where
  funMap
    | .zero, _ => 0
    | .one, _ => 1
    | .add, x => x 0 + x 1
    | .mul, x => x 0 * x 1
    | .unary _, x => G.getD 0 (x 0)
  RelMap
    | .le, x => x 0 ≤ x 1
    | .locus, x => x ∘ Fintype.equivFin ι ∈ P

instance fieldDefs (A : Set ℝ) : FieldDefs (language P G) A where
  zero := (Set.DefinableFun.fun_symbol (L := language P G) .zero).of_empty
  one := (Set.DefinableFun.fun_symbol (L := language P G) .one).of_empty
  add := (Set.DefinableFun.fun_symbol (L := language P G) .add).of_empty
  mul := (Set.DefinableFun.fun_symbol (L := language P G) .mul).of_empty
  le := (relation_definable (L := language P G) .le).mono (Set.empty_subset _)

theorem predicate : (∅ : Set ℝ).Definable (language P G) P := by
  have h := (relation_definable (L := language P G) .locus).preimage_comp
    (Fintype.equivFin ι).symm
  convert h using 1
  ext x
  change x ∈ P ↔ (x ∘ (Fintype.equivFin ι).symm) ∘ Fintype.equivFin ι ∈ P
  simp [Function.comp_def]

theorem unary (g : ℝ → ℝ) : (∅ : Set ℝ).DefinableFun (language P (some g))
    (fun x : Fin 1 → ℝ => g (x 0)) :=
  Set.DefinableFun.fun_symbol (L := language P (some g)) (.unary rfl)

end Predicate

/-- The o-minimal obstruction admits arbitrary parameters. -/
theorem integers_not_definable {L : Language} [L.Structure ℝ] [L.IsOMinimal ℝ]
    {A : Set ℝ} : ¬ A.Definable₁ L (Set.range (Int.cast : ℤ → ℝ)) := by
  intro h
  obtain ⟨a, b, hab, hs⟩ := h.isFiniteUnionOfPointsAndIntervals.infinite_iff_exists_Ioo_subset.mp
    (Set.infinite_range_of_injective Int.cast_injective)
  obtain ⟨x, hx⟩ := exists_between hab
  obtain ⟨k, rfl⟩ := hs hx
  obtain ⟨y, hy, hy'⟩ := exists_between
    (lt_min hx.2 (lt_add_one (k : ℝ)))
  obtain ⟨j, rfl⟩ := hs (show y ∈ Set.Ioo a b from ⟨hx.1.trans hy, (lt_min_iff.mp hy').1⟩)
  have hkj := Int.add_one_le_iff.mpr (Int.cast_lt.mp hy)
  have hjk : (j : ℝ) < k + 1 := (lt_min_iff.mp hy').2
  exact hjk.not_ge (by exact_mod_cast hkj)

end GlobalResults

end
end Languages

end Papers.HeineShephard
