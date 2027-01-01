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

public import Papers.HeineShephard.Approximation.Metric

/-!
# Executable indexing of the finite comparisons

The row generator traverses explicit lists. The proof fields certify both
completeness and absence of duplicate terms in sums. In particular, no
arbitrary ordering of a finset is needed for execution.
-/

@[expose] public section

namespace Papers.HeineShephard.Approximation.Program

open VolumePolynomials CoeffSpace Finset

open VolumePolynomials.RationalHulls

/-- An enumeration in which every value occurs exactly once. -/
structure Listing (ι : Type) where
  /-- Entries, in generation order. -/
  items : List ι
  /-- Every index occurs. -/
  includes : ∀ i, i ∈ items
  /-- Indices occur at most once. -/
  unique : items.Nodup

namespace Listing

variable {ι : Type}

/-- Turn a covering list into an enumeration. -/
def cover [DecidableEq ι] (L : List ι) (h : ∀ i, i ∈ L) : Listing ι :=
  ⟨L.dedup, fun i => List.mem_dedup.mpr (h i), List.nodup_dedup _⟩

theorem toFinset [Fintype ι] [DecidableEq ι] (L : Listing ι) : L.items.toFinset = univ := by
  ext i
  simp [L.includes i]

theorem length [Fintype ι] (L : Listing ι) : L.items.length = Fintype.card ι := by
  classical
  rw [← List.toFinset_card_of_nodup L.unique, L.toFinset, card_univ]

theorem sum [Fintype ι] {M : Type} [AddCommMonoid M] (L : Listing ι) (f : ι → M) :
    (L.items.map f).sum = ∑ i, f i := by
  classical
  rw [← List.sum_toFinset f L.unique, L.toFinset]

theorem flatMap_length [Fintype ι] {M : Type} (L : Listing ι) (f : ι → List M)
    {k : ℕ} (h : ∀ i, (f i).length ≤ k) :
    (L.items.flatMap f).length ≤ Fintype.card ι * k := by
  rw [List.length_flatMap, L.sum]
  simpa only [sum_const, card_univ, smul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => h i)

/-- The natural order on the first n indices. -/
def fin (n : ℕ) : Listing (Fin n) :=
  ⟨List.finRange n, List.mem_finRange, List.nodup_finRange n⟩

/-- Keep exactly the entries satisfying the supplied decidable test. -/
def subtype [DecidableEq ι] (L : List ι) (P : ι → Prop)
    (test : ι → Bool) (h : ∀ x, x ∈ L ∧ test x = true ↔ P x) : Listing {x // P x} :=
  cover ((L.filter test).attachWith P (fun x hx => (h x).mp (List.mem_filter.mp hx)))
    (fun x => (List.mem_attachWith _ _).mpr (List.mem_filter.mpr ((h x).mpr x.property)))

/-- Cartesian grid of possible exponents, filtered by total degree. -/
def powers (n d : ℕ) : Listing (MultiIndex n d) :=
  subtype (selections (fun _ : Fin n => List.finRange (d + 1)))
    (fun a => ∑ i, (a i).val = d)
    (fun a => decide ((List.ofFn fun i => (a i).val).sum = d))
    (fun _ => by simp [mem_selections, List.sum_ofFn])

end Listing

end Papers.HeineShephard.Approximation.Program
