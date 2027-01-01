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

public import Papers.arxiv_2612_40165.Equality.FourShape

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Agreement of labelled cubical sides

A tile records a cube on all labels except one. Its map ignores the
omitted coordinate. Agreement at a base point and each adjacent vertex
propagates over any common subcube by the two-common-neighbours bound.
-/

open Finset
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace Cubical

variable {V I : Type*} [DecidableEq I]

/-- A labelled induced cube with one coordinate suppressed. -/
structure Tile (G : SimpleGraph V) (i : I) where
  /-- The vertex with a specified label. -/
  map : Finset I → V
  /-- The suppressed coordinate does not affect the vertex. -/
  erase : ∀ s, map (s.erase i) = map s
  /-- Adding one free coordinate follows an edge. -/
  adjacent : ∀ s j, j ≠ i → j ∉ s → G.Adj (map s) (map (insert j s))
  /-- Labels differing on a free coordinate give distinct vertices. -/
  separate : ∀ s t j, j ≠ i → j ∈ s → j ∉ t → map s ≠ map t
  /-- An edge between tile vertices changes at most one free coordinate. -/
  detects : ∀ s t, G.Adj (map s) (map t) →
    ∃ j, ∀ l, l ≠ i → l ≠ j → (l ∈ s ↔ l ∈ t)

namespace Tile

variable {G : SimpleGraph V} {i j : I}

@[simp] theorem insert_self (u : Tile G i) (s : Finset I) : u.map (insert i s) = u.map s := by
  rw [← u.erase (insert i s), erase_insert_eq_erase, u.erase]

theorem same (u : Tile G i) {s t : Finset I} (h : u.map s = u.map t) (l : I) (hl : l ≠ i) :
    l ∈ s ↔ l ∈ t := by
  exact ⟨fun hs => by_contra fun ht => u.separate _ _ _ hl hs ht h,
    fun ht => by_contra fun hs => u.separate _ _ _ hl ht hs h.symm⟩

theorem down (u : Tile G i) (A s : Finset I) {l : I} (hl : l ∈ s)
    (hli : l ≠ i) (hla : l ∉ A) : G.Adj (u.map (A ∪ s.erase l)) (u.map (A ∪ s)) := by
  have he := u.adjacent (A ∪ s.erase l) l hli (by simp [hla])
  have hi : insert l (A ∪ s.erase l) = A ∪ s := by
    ext x
    by_cases h : x = l
    · subst x
      simp [hl]
    · simp [h]
  rwa [hi] at he

theorem agree [Fintype V] [DecidableRel G.Adj] (hb : Four.PairBound G)
    (u : Tile G i) (v : Tile G j) (A : Finset I) (hA : u.map A = v.map A)
    (s : Finset I) (hfree : ∀ x ∈ s, x ≠ i ∧ x ≠ j ∧ x ∉ A)
    (hstep : ∀ x ∈ s, u.map (insert x A) = v.map (insert x A)) :
    u.map (A ∪ s) = v.map (A ∪ s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.card ≤ 1
    · rcases (show s.card = 0 ∨ s.card = 1 by omega) with he | he
      · rw [card_eq_zero.mp he, Finset.union_empty]
        exact hA
      · obtain ⟨x, rfl⟩ := card_eq_one.mp he
        rw [Finset.union_comm, Finset.singleton_union]
        exact hstep x (mem_singleton_self _)
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < s.card)
    obtain ⟨hxi, hxj, hxA⟩ := hfree x hx
    obtain ⟨hyi, hyj, hyA⟩ := hfree y hy
    have hxe := ih (s.erase x) (erase_ssubset hx)
      (fun z hz => hfree z (mem_erase.mp hz).2) (fun z hz => hstep z (mem_erase.mp hz).2)
    have hye := ih (s.erase y) (erase_ssubset hy)
      (fun z hz => hfree z (mem_erase.mp hz).2) (fun z hz => hstep z (mem_erase.mp hz).2)
    have h₁ := v.down A s hx hxj hxA
    have h₂ := v.down A s hy hyj hyA
    rw [← hxe] at h₁
    rw [← hye] at h₂
    have hlo := u.down A (s.erase x) (mem_erase.mpr ⟨hxy.symm, hy⟩) hyi hyA
    have hro := u.down A (s.erase y) (mem_erase.mpr ⟨hxy, hx⟩) hxi hxA
    rw [erase_right_comm] at hro
    have hne := u.separate (A ∪ s.erase x) (A ∪ s.erase y) y hyi
      (by simp [hxy.symm, hy]) (by simp [hyA])
    by_contra hn
    have hbad := Four.pair_unique G hb hne (u.down A s hx hxi hxA)
      (u.down A s hy hyi hyA) h₁ h₂ hn hlo.symm hro.symm
    rcases hbad with he | he
    · exact u.separate _ _ x hxi (mem_union_right _ hx) (by simp [hxA]) he.symm
    · have hbase := ih ((s.erase x).erase y)
        (Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hx))
        (fun z hz => hfree z (mem_erase.mp (mem_erase.mp hz).2).2)
        (fun z hz => hstep z (mem_erase.mp (mem_erase.mp hz).2).2)
      exact v.separate _ _ x hxj (mem_union_right _ hx) (by simp [hxA]) (he.symm.trans hbase)

end Tile
end Cubical

end
end Papers.arxiv_2612_40165
