/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The lower bound theorem for cubical polytopes.
   arXiv:2612.40165v1, 24 December 2026.
   https://arxiv.org/abs/2612.40165v1
   The author retains copyright in the paper.
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.arxiv_2612_40165.Cube.Labels
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Coordinate boxes on an arbitrary finite set of directions

A box fixes the signs outside a specified set of free directions. Its
labels, including the base label, are actual sign vectors. The statements
do not assume that a box is a face of a polytope.
-/

open Set

noncomputable section

namespace Cubical.ConeSeven

variable {I : Type*}

/-- Boolean sign vectors. -/
abbrev Bits (I : Type*) := I → Bool

/-- All labels obtained by varying the directions in `A`. -/
def box (s : Bits I) (A : Finset I) : Set (Bits I) :=
  {t | ∀ i ∉ A, t i = s i}

@[simp] theorem mem_box (s : Bits I) (A : Finset I) : s ∈ box s A :=
  fun _ _ => rfl

@[simp] theorem box_empty (s : Bits I) : box s ∅ = {s} := by
  ext t
  simp [box, funext_iff]

variable {s t : Bits I} {A B : Finset I}

theorem box_eq_of_mem (h : t ∈ box s A) : box t A = box s A := by
  ext u
  exact ⟨fun hu i hi => (hu i hi).trans (h i hi),
    fun hu i hi => (hu i hi).trans (h i hi).symm⟩

theorem box_subset : box t B ⊆ box s A ↔ t ∈ box s A ∧ B ⊆ A := by
  classical
  constructor
  · intro h
    refine ⟨h (mem_box _ _), ?_⟩
    intro i hi
    by_contra hia
    let u : Bits I := Function.update t i (!s i)
    have hu : u ∈ box t B := fun j hj => Function.update_of_ne (by rintro rfl; contradiction) _ _
    have h' := h hu i hia
    simp [u] at h'
  · rintro ⟨ht, hba⟩ u hu i hi
    exact (hu i (fun hb => hi (hba hb))).trans (ht i hi)

theorem free_eq_of_box_eq (h : box t B = box s A) : B = A :=
  Finset.Subset.antisymm (box_subset.mp h.subset).2 (box_subset.mp h.symm.subset).2

theorem free_card_lt_of_box_lt (h : box t B ⊂ box s A) : B.card < A.card := by
  obtain ⟨ht, hba⟩ := box_subset.mp h.1
  apply Finset.card_lt_card
  refine ⟨hba, fun hab => ?_⟩
  have he := Finset.Subset.antisymm hba hab
  subst B
  exact h.2 (box_eq_of_mem ht).symm.subset

/-- The order on the free directions is arbitrary. -/
def freeIndex (A : Finset I) : A ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe _)

open Classical in
/-- Enumerate a box by the ordinary Boolean vertices of its dimension. -/
def boxEquiv (s : Bits I) (A : Finset I) : ↥(box s A) ≃ Cube.Vertex A.card where
  toFun t i := t.val ((freeIndex A).symm i).val
  invFun u := ⟨fun i => if hi : i ∈ A then u (freeIndex A ⟨i, hi⟩) else s i,
    fun i hi => dite_eq_right hi⟩
  left_inv t := by
    apply Subtype.ext
    ext i
    by_cases hi : i ∈ A
    · simp [hi]
    · simp [hi, t.property i hi]
  right_inv u := by
    ext i
    simp [((freeIndex A).symm i).property]

@[simp] theorem boxEquiv_apply (t : ↥(box s A)) (i : A) :
    boxEquiv s A t (freeIndex A i) = t.val i.val := by
  simp [boxEquiv]

/-- Every codimension-one subbox fixes exactly one extra sign. -/
theorem subbox_side (h : box t B ⊆ box s A) (hc : B.card + 1 = A.card) :
    ∃ i : A, ∀ u ∈ box s A, u ∈ box t B ↔ u i.val = t i.val := by
  classical
  obtain ⟨ht, hba⟩ := box_subset.mp h
  have hs : (A \ B).card = 1 := by rw [Finset.card_sdiff_of_subset hba]; omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hs
  obtain ⟨hia, hib⟩ := Finset.mem_sdiff.mp (hi.symm ▸ Finset.mem_singleton_self i)
  refine ⟨⟨i, hia⟩, fun u hu => ⟨fun h' => h' i hib, ?_⟩⟩
  intro hui j hj
  by_cases hja : j ∈ A
  · have hj' : j ∈ A \ B := Finset.mem_sdiff.mpr ⟨hja, hj⟩
    rw [hi, Finset.mem_singleton] at hj'
    subst j
    exact hui
  exact (hu j hja).trans (ht j hja).symm

end Cubical.ConeSeven

end
end Papers.arxiv_2612_40165
