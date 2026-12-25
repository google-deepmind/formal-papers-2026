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

public import Papers.arxiv_2612_40165.Equality.Tile

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Gluing the two families of cubical sides

The lower sides agree on their common coordinates. A lower and an
upper side agree by propagation from a single direction. For two upper
sides the base point uses two directions and each first neighbour uses
three. This is the only step requiring at least four coordinates.
-/

open Finset
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace Cubical

variable {V I : Type*} [DecidableEq I] [Fintype I]

omit [DecidableEq I] in
theorem outside {s : Finset I} (h : s.card < Fintype.card I) : ∃ i, i ∉ s := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show s.card < (univ : Finset I).card by rwa [card_univ])
  exact ⟨i, hi⟩

omit [DecidableEq I] in
theorem third (hk : 3 ≤ Fintype.card I) (i j : I) : ∃ l, l ≠ i ∧ l ≠ j := by
  have hc : (insert i {j} : Finset I).card ≤ 2 := card_le_two
  obtain ⟨l, hl⟩ := outside (show (insert i {j} : Finset I).card < Fintype.card I by omega)
  simpa using (show ∃ l, l ∉ (insert i {j} : Finset I) from ⟨l, hl⟩)

omit [DecidableEq I] in
theorem fourth (hk : 4 ≤ Fintype.card I) (i j l : I) : ∃ m, m ≠ i ∧ m ≠ j ∧ m ≠ l := by
  have hc : (insert i {j, l} : Finset I).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)
  obtain ⟨m, hm⟩ := outside (show (insert i {j, l} : Finset I).card < Fintype.card I by omega)
  simpa using (show ∃ m, m ∉ (insert i {j, l} : Finset I) from ⟨m, hm⟩)

/-- The labels of the lower and upper sides at a corner. -/
structure Matching {G : SimpleGraph V} (L U : (i : I) → Tile G i) : Prop where
  /-- All lower tiles agree at the base vertex. -/
  base : ∀ i j, (L i).map ∅ = (L j).map ∅
  /-- Any two lower tiles agree along their common coordinate axes. -/
  axes : ∀ i j l, l ≠ i → l ≠ j → (L i).map {l} = (L j).map {l}
  /-- The origin of each upper tile is the appropriate neighbour in the lower tiles. -/
  upperBase : ∀ i j, i ≠ j → (U i).map ∅ = (L j).map {i}
  /-- Each upper axis agrees with the corresponding two-coordinate label below. -/
  upperAxes : ∀ i j l, i ≠ j → l ≠ i → l ≠ j → (U i).map {l} = (L j).map {i,l}

namespace Matching

variable {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {L U : (i : I) → Tile G i} (h : Matching L U) (hb : Four.PairBound G)

include h hb

omit [Fintype I] in
theorem lower {s : Finset I} {i j : I} (hi : i ∉ s) (hj : j ∉ s) :
    (L i).map s = (L j).map s := by
  have hs (l : I) (hl : l ∈ s) : l ≠ i ∧ l ≠ j ∧ l ∉ (∅ : Finset I) :=
    ⟨fun e => hi (e ▸ hl), fun e => hj (e ▸ hl), notMem_empty _⟩
  simpa using Tile.agree hb (L i) (L j) ∅ (h.base i j) s hs
    (fun l hl => h.axes i j l (hs l hl).1 (hs l hl).2.1)

omit [Fintype I] in
theorem mixed {s : Finset I} {i j : I} (hi : i ∈ s) (hj : j ∉ s) :
    (U i).map s = (L j).map s := by
  have hij : i ≠ j := fun e => hj (e ▸ hi)
  have hs (l : I) (hl : l ∈ s.erase i) : l ≠ i ∧ l ≠ j ∧ l ∉ ({i} : Finset I) := by
    obtain ⟨hne, ha⟩ := mem_erase.mp hl
    exact ⟨hne, fun e => hj (e ▸ ha), by simpa using hne⟩
  have hbase : (U i).map {i} = (L j).map {i} := by
    rw [← h.upperBase i j hij]
    exact (U i).insert_self ∅
  have hstep (l : I) (hl : l ∈ s.erase i) :
      (U i).map (insert l {i}) = (L j).map (insert l {i}) := by
    rw [Finset.pair_comm, Tile.insert_self]
    exact h.upperAxes i j l hij (hs l hl).1 (hs l hl).2.1
  have he := Tile.agree hb (U i) (L j) {i} hbase (s.erase i) hs hstep
  rwa [Finset.singleton_union, insert_erase hi] at he

theorem upper (hk : 4 ≤ Fintype.card I) {s : Finset I} {i j : I}
    (hi : i ∈ s) (hj : j ∈ s) : (U i).map s = (U j).map s := by
  let A : Finset I := {i, j}
  have local_eq (t : Finset I) (hi' : i ∈ t) (hj' : j ∈ t) (ht : t.card ≤ 3) :
      (U i).map t = (U j).map t := by
    obtain ⟨l, hl⟩ := outside (show t.card < Fintype.card I by omega)
    exact (h.mixed hb hi' hl).trans (h.mixed hb hj' hl).symm
  have hbase := local_eq A (by simp [A]) (by simp [A]) (card_le_two.trans (by decide))
  have hs (l : I) (hl : l ∈ s \ A) : l ≠ i ∧ l ≠ j ∧ l ∉ A := by
    have := (mem_sdiff.mp hl).2
    exact ⟨fun e => this (by simp [A, e]), fun e => this (by simp [A, e]), this⟩
  have hstep (l : I) (_ : l ∈ s \ A) :
      (U i).map (insert l A) = (U j).map (insert l A) := by
    apply local_eq _ (by simp [A]) (by simp [A])
    exact (card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)
  have he := Tile.agree hb (U i) (U j) A hbase (s \ A) hs hstep
  have ha : A ⊆ s := Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hj⟩
  rwa [Finset.union_sdiff_of_subset ha] at he

theorem assemble (hk : 4 ≤ Fintype.card I) :
    ∃ x : Finset I → V,
      (∀ s i, i ∉ s → x s = (L i).map s) ∧ (∀ s i, i ∈ s → x s = (U i).map s) := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
  refine ⟨fun s => if a ∈ s then (U a).map s else (L a).map s, ?_, ?_⟩
  · intro s i hi
    dsimp only
    split
    · exact h.mixed hb (by assumption) hi
    · exact h.lower hb (by assumption) hi
  · intro s i hi
    dsimp only
    split
    · exact h.upper hb hk (by assumption) hi
    · exact (h.mixed hb hi (by assumption)).symm

end Matching
end Cubical

end
end Papers.arxiv_2612_40165
