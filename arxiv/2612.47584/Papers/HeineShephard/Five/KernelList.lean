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

public import Papers.HeineShephard.Five.IntegerBasis
public import Papers.HeineShephard.Five.SummandRows
public import Papers.HeineShephard.Approximation.Enumeration

/-!
# Computing a bounded list of nonnegative kernel generators

Enumerating possible zero sets and evaluating integer determinants
suffices. The resulting list preserves the whole real span and has
length at most the number of columns of the original system.
-/

@[expose] public section

open MeasureTheory Set Module
open scoped Pointwise
namespace Papers.HeineShephard.Comparison

open VolumePolynomials PolytopeGeometry

variable {d n m s : ℕ} {S : Set (Space d)}

open Approximation.Program Matrix

namespace IntegralCone

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {H : ℕ}

/-- Enumerate the sets of coordinates fixed at zero. -/
def masks (L : Listing ι) : List (ι → Bool) :=
  L.items.sublists.map fun S i => decide (i ∈ S)

omit [Fintype ι] in
theorem mem_masks (L : Listing ι) (δ : ι → Bool) : δ ∈ masks L := by
  refine List.mem_map.mpr ⟨L.items.filter δ, List.mem_sublists.mpr (List.filter_sublist ..), ?_⟩
  ext i
  simp [L.includes i]

/-- Every column is computed by Cramer's rule, then tested against the
original equations. A Gram determinant removes dependent columns. -/
def generators (M : Matrix κ ι ℤ) (L : Listing ι) : List (ι → ℤ) :=
  extract (((masks L).map (candidate M)).filter fun v => decide (M *ᵥ v = 0))

omit [DecidableEq ι] [Fintype κ] in
private theorem real_iff (M : Matrix κ ι ℤ) (v : ι → ℤ) :
    realMatrix M *ᵥ toReal v = 0 ↔ M *ᵥ v = 0 := by
  have he : realMatrix M *ᵥ toReal v = toReal (M *ᵥ v) := by
    ext i
    simp [realMatrix, mulVec, dotProduct, toReal]
  rw [he]
  simp [funext_iff, toReal]

theorem generators_length (M : Matrix κ ι ℤ) (L : Listing ι) :
    (generators M L).length ≤ Fintype.card ι := extract_length _

theorem generator_properties {M : Matrix κ ι ℤ} (hm : ∀ i j, |M i j| ≤ H)
    {L : Listing ι} {v : ι → ℤ} (hv : v ∈ generators M L) :
    0 ≤ toReal v ∧ realMatrix M *ᵥ toReal v = 0 ∧
      ∀ i, |v i| ≤ (2 : ℤ) ^ bits (Fintype.card ι) (Fintype.card κ) H := by
  obtain ⟨hv, he⟩ := List.mem_filter.mp (mem_of_mem_extract hv)
  obtain ⟨δ, _, rfl⟩ := List.mem_map.mp hv
  refine ⟨fun i => ?_, (real_iff _ _).mpr (of_decide_eq_true he), candidate_bound hm δ⟩
  change 0 ≤ (candidate M δ i : ℝ)
  exact_mod_cast (show 0 ≤ candidate M δ i from abs_nonneg _)

theorem generators_span (M : Matrix κ ι ℤ) (L : Listing ι)
    {x : ι → ℝ} (hx : 0 ≤ x) (he : realMatrix M *ᵥ x = 0) :
    x ∈ Submodule.span ℝ (range (toReal ∘ (generators M L).get)) := by
  refine span_candidates M _ (fun δ hδ => ?_) x hx he
  refine extract_span (x := candidate M δ) ?_
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨δ, mem_masks L δ, rfl⟩,
    decide_eq_true ((real_iff _ _).mp hδ)⟩

end IntegralCone

namespace GridAlgorithm

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

/-- Enumerate pairs of indices. -/
def pairs (X : Listing ι) (Y : Listing κ) : Listing (ι × κ) :=
  Listing.cover (X.items.product Y.items) (by
    rintro ⟨i, j⟩
    exact List.mem_product.mpr ⟨X.includes i, Y.includes j⟩)

/-- Enumerate disjoint unions of indices. -/
def either (X : Listing ι) (Y : Listing κ) : Listing (ι ⊕ κ) :=
  Listing.cover (X.items.map Sum.inl ++ Y.items.map Sum.inr) (by
    rintro (i | j) <;> simp [X.includes, Y.includes])

/-- All variables of the summand system in their computational order. -/
def columns (n d : ℕ) : Listing (SummandRows.Column (Fin n) d) :=
  let X := Listing.fin n
  let V := pairs X (Listing.fin d)
  let U : Listing Unit := Listing.cover [()] (by simp)
  either (either V V) (either U (pairs X (pairs X X)))

end GridAlgorithm

end Papers.HeineShephard.Comparison

end
