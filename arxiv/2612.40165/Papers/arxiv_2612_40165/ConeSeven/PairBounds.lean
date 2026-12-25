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

public import Papers.arxiv_2612_40165.ConeSeven.FirstPositive
public import Papers.arxiv_2612_40165.ConeSeven.ProjectedCube

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Counting possible free pairs

At a fixed vertex five exceptional directions lie outside the ordered
grid. One further direction can be the first member of a distant pair.
The remaining pairs are consecutive on the grid. This gives at most
`7 (r + 7)` incident squares, including all endpoint effects.
-/

open Set Cubical.ConeSeven

noncomputable section

namespace Cubical.ConeSeven.AKN.Quadratic

variable {r : ℕ} {P : Params r} {s : Word r}

/-- Directions outside the ordered grid. -/
def exceptional (r : ℕ) : Finset (Index r) := Finset.univ \ Finset.univ.map (slot r)

theorem card_exceptional (r : ℕ) : (exceptional r).card = 5 := by
  rw [exceptional, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    card_index, Finset.card_map, Finset.card_univ]
  simp only [Slot, Fintype.card_fin]
  omega

theorem slot_of_not_exceptional {a : Index r} (h : a ∉ exceptional r) :
    ∃ i : Slot r, slot r i = a := by
  have ha : a ∈ Finset.univ.map (slot r) := by
    by_contra hn
    exact h (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩)
  obtain ⟨i, _, he⟩ := Finset.mem_map.mp ha
  exact ⟨i, he⟩

/-- Decide whether this is the first positive position in the finite chain. -/
local instance (s : Word r) (i : Fin r) : Decidable (First s i) := by
  unfold First
  infer_instance

/-- At most one extra direction can begin a distant pair. -/
def special (s : Word r) : Finset (Index r) :=
  (Finset.univ.filter (First s)).image (fun i => Sum.inl i.succ)

theorem card_special (s : Word r) : (special s).card ≤ 1 := by
  apply Finset.card_image_le.trans
  rw [Finset.card_le_one]
  intro a ha b hb
  exact (Finset.mem_filter.mp ha).2.unique (Finset.mem_filter.mp hb).2

/-- Pairs of consecutive positions in the ordered grid. -/
def adjacent (r : ℕ) : Finset (Finset (Index r)) :=
  Finset.univ.image (fun i : Fin (r + 1) => {slotAt r i.val, slotAt r (i.val + 1)})

/-- Candidate pairs at a sign word, including pairs with an exceptional direction. -/
def possible (s : Word r) : Finset (Finset (Index r)) :=
  ((exceptional r ∪ special s) ×ˢ Finset.univ).image (fun p => {p.1, p.2}) ∪ adjacent r

theorem card_possible (s : Word r) : (possible s).card ≤ 7 * (r + 7) := by
  have hx : (exceptional r ∪ special s).card ≤ 6 := by
    have := Finset.card_union_le (exceptional r) (special s)
    rw [card_exceptional] at this
    have := card_special s
    omega
  have hy : (adjacent r).card ≤ r + 1 := Finset.card_image_le.trans (by simp)
  unfold possible
  apply (Finset.card_union_le _ _).trans
  apply (Nat.add_le_add (Finset.card_image_le) hy).trans
  rw [Finset.card_product, Finset.card_univ, card_index]
  have := Nat.mul_le_mul_right (r + 7) hx
  omega

theorem pair_mem {a b : Index r} (h : a ∈ exceptional r ∪ special s) :
    ({a, b} : Finset (Index r)) ∈ possible s :=
  Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
    ⟨(a, b), Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩, rfl⟩))

private theorem ordered_mem (hs : Sparse P) (i j : Slot r) (hij : i.val < j.val)
    (h : Exposes P s {slot r i, slot r j}) :
    ({slot r i, slot r j} : Finset (Index r)) ∈ possible s := by
  by_cases hadj : i.val + 1 = j.val
  · apply Finset.mem_union.mpr
    right
    refine Finset.mem_image.mpr ⟨⟨i.val, by omega⟩, Finset.mem_univ _, ?_⟩
    change ({slotAt r i.val, slotAt r (i.val + 1)} : Finset (Index r)) =
      {slotAt r i.val, slotAt r j.val}
    rw [hadj]
  let k : Fin r := ⟨i.val, by omega⟩
  have he : slot r i = .inl k.succ := slot_middle k
  have hn : slot r i ≠ slot r j := (slot r).injective.ne (Fin.ne_of_lt hij)
  obtain ⟨y, hy, hz⟩ := h.chamber (by simp [hn])
  have hi : value P s y (.inl k.succ) = 0 := by
    rw [← he, ← mem_zeroCoords, hz]
    simp
  have hj : value P s y (slot r j) = 0 := by
    rw [← mem_zeroCoords, hz]
    simp
  have hfirst := hs s k j (by dsimp [k]; omega) y hy hi hj
  apply pair_mem
  exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfirst⟩, he.symm⟩))

theorem pair_possible (hs : Sparse P) {A : Finset (Index r)}
    (hc : A.card = 2) (h : Exposes P s A) : A ∈ possible s := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
  by_cases ha : a ∈ exceptional r
  · exact pair_mem (Finset.mem_union.mpr (Or.inl ha))
  by_cases hb : b ∈ exceptional r
  · rw [Finset.pair_comm]
    exact pair_mem (Finset.mem_union.mpr (Or.inl hb))
  obtain ⟨i, rfl⟩ := slot_of_not_exceptional ha
  obtain ⟨j, rfl⟩ := slot_of_not_exceptional hb
  have hij : i ≠ j := fun e => hab (congrArg _ e)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ordered_mem hs i j hlt h
  rw [Finset.pair_comm] at h ⊢
  exact ordered_mem hs j i hgt h

theorem squares_per_vertex (H : Good P) (hs : Sparse P) (s : Word r) :
    (H.atVertex s 2).card ≤ 7 * (r + 7) := by
  apply (Finset.card_le_card _).trans (card_possible s)
  intro A hA
  obtain ⟨hc, h⟩ := (H.mem_atVertex (by decide : 2 < 7)).mp hA
  exact pair_possible hs hc h

end Cubical.ConeSeven.AKN.Quadratic

end
end Papers.arxiv_2612_40165
