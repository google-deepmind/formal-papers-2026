/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Nat.Log

/-!
# Pure 1-indexed binary min-heap specification

This file defines the memory-level invariants for 1-indexed binary min-heaps (`heapList`,
`IsHeapOrder`, `HeapAt`) and the almost-heap invariants (`AlmostHeapUp`, `AlmostHeapDown`) used
to verify `siftUpCode`, `siftDownCode`, `heapPushCode`, and `heapPopCode` in
`Papers.arxiv_2608_30945.DAGProgram.BinaryHeap`.
-/

public section

namespace Papers.arxiv_2608_30945.DAGProgram

/-! ### Core heap list and ordering invariants -/

/-- The list of elements stored in a 1-indexed heap at `hBase` of size `sz`. -/
@[expose] def heapList (hBase sz : ℕ) (mem : ℕ → ℕ) : List ℕ :=
  (List.range sz).map fun j => mem (hBase + (j + 1))

/-- `heapList` has length `sz`. -/
theorem length_heapList (hBase sz : ℕ) (mem : ℕ → ℕ) :
    (heapList hBase sz mem).length = sz := by
  simp only [heapList, List.length_map, List.length_range]

/-- Indexing into `heapList`. -/
theorem getElem_heapList (hBase sz : ℕ) (mem : ℕ → ℕ) (j : ℕ) (hj : j < sz) :
    (heapList hBase sz mem)[j]'(by rw [length_heapList]; exact hj) = mem (hBase + (j + 1)) := by
  simp only [heapList, List.getElem_map, List.getElem_range]

/-- Membership characterization of `heapList`. -/
theorem mem_heapList_iff {hBase sz : ℕ} {mem : ℕ → ℕ} {v : ℕ} :
    v ∈ heapList hBase sz mem ↔ ∃ j, 1 ≤ j ∧ j ≤ sz ∧ mem (hBase + j) = v := by
  simp only [heapList, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j + 1, by omega, by omega, rfl⟩
  · rintro ⟨j, h1, h2, rfl⟩
    exact ⟨j - 1, by omega, by congr 1; omega⟩

/-- `heapList` depends only on memory in `[hBase + 1, hBase + sz]`. -/
theorem heapList_congr {hBase sz : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (h : ∀ j, 1 ≤ j → j ≤ sz → mem₁ (hBase + j) = mem₂ (hBase + j)) :
    heapList hBase sz mem₁ = heapList hBase sz mem₂ := by
  refine List.ext_getElem (by simp only [length_heapList]) fun j hj _ => ?_
  rw [length_heapList] at hj
  rw [getElem_heapList _ _ _ _ hj, getElem_heapList _ _ _ _ hj]
  exact h (j + 1) (by omega) (by omega)

/-- `heapList` of size `0` is empty. -/
theorem heapList_zero (hBase : ℕ) (mem : ℕ → ℕ) : heapList hBase 0 mem = [] := by
  simp only [heapList, List.range_zero, List.map_nil]

/-- Appending one element at `hBase + (sz + 1)` extends `heapList` by one entry at the end. -/
theorem heapList_succ (hBase sz : ℕ) (mem : ℕ → ℕ) :
    heapList hBase (sz + 1) mem = heapList hBase sz mem ++ [mem (hBase + (sz + 1))] := by
  simp only [heapList, List.range_succ, List.map_append, List.map_cons, List.map_nil]

/-- The 1-indexed min-heap parent-child ordering property with respect to `rank`. -/
@[expose] def IsHeapOrder (rank : ℕ → ℕ) (hBase sz : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ j, 2 ≤ j → j ≤ sz → rank (mem (hBase + j / 2)) ≤ rank (mem (hBase + j))

/-- A valid 1-indexed min-heap of vertices `< n` at `hBase` of size `sz`. -/
structure HeapAt (n : ℕ) (rank : ℕ → ℕ) (hBase sz : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Size is at most `n`. -/
  size_le : sz ≤ n
  /-- Every stored element is a vertex `< n`. -/
  lt_n : ∀ j, 1 ≤ j → j ≤ sz → mem (hBase + j) < n
  /-- Min-heap ordering with respect to `rank`. -/
  order : IsHeapOrder rank hBase sz mem

/-- `HeapAt` is preserved when memory in `[hBase + 1, hBase + sz]` is unchanged. -/
theorem HeapAt.congr {n : ℕ} {rank : ℕ → ℕ} {hBase sz : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (h : HeapAt n rank hBase sz mem₁)
    (heq : ∀ j, 1 ≤ j → j ≤ sz → mem₂ (hBase + j) = mem₁ (hBase + j)) :
    HeapAt n rank hBase sz mem₂ where
  size_le := h.size_le
  lt_n j h1 h2 := (heq j h1 h2).symm ▸ h.lt_n j h1 h2
  order j h2 hj := by
    rw [heq (j / 2) (by omega) (by omega), heq j (by omega) hj]
    exact h.order j h2 hj

/-- An empty heap is trivially valid. -/
theorem heapAt_zero (n : ℕ) (rank : ℕ → ℕ) (hBase : ℕ) (mem : ℕ → ℕ) :
    HeapAt n rank hBase 0 mem where
  size_le := Nat.zero_le n
  lt_n _ h1 h2 := by omega
  order _ h1 h2 := by omega

/-- The root (`j = 1`) of a min-heap has minimum `rank` among all elements `1 ≤ j ≤ sz`. -/
theorem heap_root_min {rank : ℕ → ℕ} {hBase sz : ℕ} {mem : ℕ → ℕ}
    (hord : IsHeapOrder rank hBase sz mem) :
    ∀ j, 1 ≤ j → j ≤ sz → rank (mem (hBase + 1)) ≤ rank (mem (hBase + j)) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro h1 hj
    by_cases h1j : j = 1
    · subst h1j; exact le_rfl
    · have h2 : 2 ≤ j := by omega
      exact (ih (j / 2) (by omega) (by omega) (by omega)).trans (hord j h2 hj)

/-- Every element in `heapList` has rank at least that of the root. -/
theorem heap_root_min_mem {rank : ℕ → ℕ} {hBase sz : ℕ} {mem : ℕ → ℕ}
    (hord : IsHeapOrder rank hBase sz mem) {v : ℕ} (hv : v ∈ heapList hBase sz mem) :
    rank (mem (hBase + 1)) ≤ rank v := by
  obtain ⟨j, h1, h2, rfl⟩ := mem_heapList_iff.mp hv
  exact heap_root_min hord j h1 h2

/-! ### Swap permutation lemma -/

/-- Effect of `List.set` on element counts. -/
private theorem count_set_add (l : List ℕ) (i v x : ℕ) (hi : i < l.length) :
    (l.set i v).count x + (if l[i] = x then 1 else 0) =
      l.count x + (if v = x then 1 else 0) := by
  induction l generalizing i with
  | nil => simp only [List.length_nil] at hi; omega
  | cons a t ih =>
    rcases i with _ | i
    · simp only [List.set_cons_zero, List.getElem_cons_zero, List.count_cons, beq_iff_eq]
      split_ifs <;> omega
    · simp only [List.set_cons_succ, List.getElem_cons_succ, List.count_cons]
      have h := ih i (by simp only [List.length_cons] at hi; omega)
      omega

/-- Swapping two distinct positions of a list yields a permutation. -/
private theorem list_set_swap_perm (l : List ℕ) {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    (hij : i ≠ j) : ((l.set i l[j]).set j l[i]).Perm l := by
  rw [List.perm_iff_count]
  intro x
  have h1 := count_set_add (l.set i l[j]) j l[i] x (by rw [List.length_set]; exact hj)
  have h2 := count_set_add l i l[j] x hi
  rw [List.getElem_set_ne hij] at h1
  omega

/-- Swapping two indices `a, b ∈ [1, sz]` in memory produces a permutation of `heapList`. -/
theorem heapList_swap_perm {hBase sz a b : ℕ} {mem : ℕ → ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ sz) (hb1 : 1 ≤ b) (hb2 : b ≤ sz) (hab : a ≠ b) :
    let mem' := Function.update (Function.update mem (hBase + a) (mem (hBase + b)))
      (hBase + b) (mem (hBase + a))
    (heapList hBase sz mem').Perm (heapList hBase sz mem) := by
  intro mem'
  have hlen : (heapList hBase sz mem).length = sz := length_heapList hBase sz mem
  have ha' : a - 1 < (heapList hBase sz mem).length := by omega
  have hb' : b - 1 < (heapList hBase sz mem).length := by omega
  have hva : (heapList hBase sz mem)[a - 1]'ha' = mem (hBase + a) := by
    rw [getElem_heapList _ _ _ _ (by omega), show a - 1 + 1 = a by omega]
  have hvb : (heapList hBase sz mem)[b - 1]'hb' = mem (hBase + b) := by
    rw [getElem_heapList _ _ _ _ (by omega), show b - 1 + 1 = b by omega]
  have heq : heapList hBase sz mem' =
      ((heapList hBase sz mem).set (a - 1) ((heapList hBase sz mem)[b - 1]'hb')).set (b - 1)
        ((heapList hBase sz mem)[a - 1]'ha') := by
    rw [hva, hvb]
    refine List.ext_getElem (by simp only [length_heapList, List.length_set]) fun j hj _ => ?_
    rw [length_heapList] at hj
    rw [getElem_heapList _ _ _ _ hj]
    by_cases hjb : j = b - 1
    · subst hjb
      rw [List.getElem_set_self, show b - 1 + 1 = b by omega]
      simp only [mem', Function.update_self]
    · rw [List.getElem_set_ne (by omega)]
      by_cases hja : j = a - 1
      · subst hja
        rw [List.getElem_set_self, show a - 1 + 1 = a by omega]
        simp only [mem', Function.update_of_ne (by omega : hBase + a ≠ hBase + b),
          Function.update_self]
      · rw [List.getElem_set_ne (by omega), getElem_heapList _ _ _ _ hj]
        simp only [mem', Function.update_of_ne (by omega : hBase + (j + 1) ≠ hBase + b),
          Function.update_of_ne (by omega : hBase + (j + 1) ≠ hBase + a)]
  rw [heq]
  exact list_set_swap_perm _ ha' hb' (by omega)

/-! ### `AlmostHeapUp` and `AlmostHeapDown` invariants -/

/-- Almost-heap invariant during `siftUp`: min-heap order holds everywhere except possibly at
`(pos / 2, pos)`, and the grandparent `pos / 2` precedes every child of `pos`. -/
structure AlmostHeapUp (n : ℕ) (rank : ℕ → ℕ) (hBase sz pos : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Size is at most `n`. -/
  size_le : sz ≤ n
  /-- Position is at least `1`. -/
  pos_lo : 1 ≤ pos
  /-- Position is at most `sz`. -/
  pos_hi : pos ≤ sz
  /-- Every stored element is `< n`. -/
  lt_n : ∀ j, 1 ≤ j → j ≤ sz → mem (hBase + j) < n
  /-- Heap order holds at every index other than `pos`. -/
  order_ne : ∀ j, 2 ≤ j → j ≤ sz → j ≠ pos →
    rank (mem (hBase + j / 2)) ≤ rank (mem (hBase + j))
  /-- Grandparent `pos / 2` precedes every child of `pos`. -/
  grandparent : 2 ≤ pos → ∀ c, c ≤ sz → c / 2 = pos →
    rank (mem (hBase + pos / 2)) ≤ rank (mem (hBase + c))

/-- When `pos = 1` or `rank[pos / 2] ≤ rank[pos]`, `AlmostHeapUp` becomes a full `HeapAt`. -/
theorem almostHeapUp_to_heapAt {n : ℕ} {rank : ℕ → ℕ} {hBase sz pos : ℕ} {mem : ℕ → ℕ}
    (h : AlmostHeapUp n rank hBase sz pos mem)
    (hfix : pos = 1 ∨ (2 ≤ pos ∧ rank (mem (hBase + pos / 2)) ≤ rank (mem (hBase + pos)))) :
    HeapAt n rank hBase sz mem where
  size_le := h.size_le
  lt_n := h.lt_n
  order j h2 hj := by
    by_cases hjp : j = pos
    · rw [hjp]
      rcases hfix with rfl | ⟨_, hle⟩
      · omega
      · exact hle
    · exact h.order_ne j h2 hj hjp

/-- One upward swap preserves `AlmostHeapUp` at `pos / 2`. -/
theorem almostHeapUp_swap {n : ℕ} {rank : ℕ → ℕ} {hBase sz pos : ℕ} {mem : ℕ → ℕ}
    (h : AlmostHeapUp n rank hBase sz pos mem) (h2 : 2 ≤ pos)
    (hlt : rank (mem (hBase + pos)) < rank (mem (hBase + pos / 2))) :
    let par := pos / 2
    let mem' := Function.update (Function.update mem (hBase + par) (mem (hBase + pos)))
      (hBase + pos) (mem (hBase + par))
    AlmostHeapUp n rank hBase sz par mem' := by
  intro par mem'
  have hpos_hi := h.pos_hi
  have hne : par ≠ pos := by omega
  have hread_par : mem' (hBase + par) = mem (hBase + pos) := by
    simp only [mem', Function.update_of_ne (by omega : hBase + par ≠ hBase + pos),
      Function.update_self]
  have hread_pos : mem' (hBase + pos) = mem (hBase + par) := by
    simp only [mem', Function.update_self]
  have hread_other : ∀ j, j ≠ par → j ≠ pos → mem' (hBase + j) = mem (hBase + j) := by
    intro j h1 h2'
    simp only [mem', Function.update_of_ne (by omega : hBase + j ≠ hBase + pos),
      Function.update_of_ne (by omega : hBase + j ≠ hBase + par)]
  refine ⟨h.size_le, by omega, by omega, ?_, ?_, ?_⟩
  · intro j hj1 hj2
    by_cases hjp : j = pos
    · rw [hjp, hread_pos]; exact h.lt_n par (by omega) (by omega)
    · by_cases hjpar : j = par
      · rw [hjpar, hread_par]; exact h.lt_n pos h.pos_lo hpos_hi
      · rw [hread_other j hjpar hjp]; exact h.lt_n j hj1 hj2
  · intro j hj2 hjsz hjne
    by_cases hjp : j = pos
    · rw [hjp, show pos / 2 = par from rfl, hread_par, hread_pos]
      exact hlt.le
    · by_cases hcp : j / 2 = pos
      · rw [hcp, hread_pos, hread_other j hjne hjp]
        exact h.grandparent h2 j hjsz hcp
      · by_cases hcpar : j / 2 = par
        · rw [hcpar, hread_par, hread_other j hjne hjp]
          have hord := h.order_ne j hj2 hjsz hjp
          rw [hcpar] at hord
          exact hlt.le.trans hord
        · rw [hread_other (j / 2) hcpar hcp, hread_other j hjne hjp]
          exact h.order_ne j hj2 hjsz hjp
  · intro hpar2 c hcsz hcpar
    rw [hread_other (par / 2) (by omega) (by omega)]
    have hpar_ord := h.order_ne par hpar2 (by omega) hne
    by_cases hcp : c = pos
    · rw [hcp, hread_pos]; exact hpar_ord
    · rw [hread_other c (by omega) hcp]
      have hord := h.order_ne c (by omega) hcsz hcp
      rw [hcpar] at hord
      exact hpar_ord.trans hord

/-- Almost-heap invariant during `siftDown`: min-heap order holds everywhere except possibly at
children of `pos`, and if `2 ≤ pos` then `pos / 2` precedes every child of `pos`. -/
structure AlmostHeapDown (n : ℕ) (rank : ℕ → ℕ) (hBase sz pos : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Size is at most `n`. -/
  size_le : sz ≤ n
  /-- Position is at least `1`. -/
  pos_lo : 1 ≤ pos
  /-- Position is at most `sz`. -/
  pos_hi : pos ≤ sz
  /-- Every stored element is `< n`. -/
  lt_n : ∀ j, 1 ≤ j → j ≤ sz → mem (hBase + j) < n
  /-- Heap order holds at every index whose parent is not `pos`. -/
  order_ne : ∀ j, 2 ≤ j → j ≤ sz → j / 2 ≠ pos →
    rank (mem (hBase + j / 2)) ≤ rank (mem (hBase + j))
  /-- Grandparent `pos / 2` precedes every child of `pos`. -/
  grandparent : 2 ≤ pos → ∀ c, c ≤ sz → c / 2 = pos →
    rank (mem (hBase + pos / 2)) ≤ rank (mem (hBase + c))

/-- When `pos` precedes all its children, `AlmostHeapDown` is a full `HeapAt`. -/
theorem almostHeapDown_to_heapAt {n : ℕ} {rank : ℕ → ℕ} {hBase sz pos : ℕ} {mem : ℕ → ℕ}
    (h : AlmostHeapDown n rank hBase sz pos mem)
    (hfix : ∀ c, c ≤ sz → c / 2 = pos → rank (mem (hBase + pos)) ≤ rank (mem (hBase + c))) :
    HeapAt n rank hBase sz mem where
  size_le := h.size_le
  lt_n := h.lt_n
  order j h2 hj := by
    by_cases hjp : j / 2 = pos
    · rw [hjp]; exact hfix j hj hjp
    · exact h.order_ne j h2 hj hjp

/-- One downward swap with the minimum child `best` preserves `AlmostHeapDown` at `best`. -/
theorem almostHeapDown_swap {n : ℕ} {rank : ℕ → ℕ} {hBase sz pos best : ℕ} {mem : ℕ → ℕ}
    (h : AlmostHeapDown n rank hBase sz pos mem)
    (hbest_par : best / 2 = pos) (hbest_hi : best ≤ sz)
    (hbest_min : ∀ c, c ≤ sz → c / 2 = pos → rank (mem (hBase + best)) ≤ rank (mem (hBase + c)))
    (hlt : rank (mem (hBase + best)) < rank (mem (hBase + pos))) :
    let mem' := Function.update (Function.update mem (hBase + pos) (mem (hBase + best)))
      (hBase + best) (mem (hBase + pos))
    AlmostHeapDown n rank hBase sz best mem' := by
  intro mem'
  have hbest_ge2 : 2 ≤ best := by have := h.pos_lo; omega
  have hread_pos : mem' (hBase + pos) = mem (hBase + best) := by
    simp only [mem', Function.update_of_ne (by omega : hBase + pos ≠ hBase + best),
      Function.update_self]
  have hread_best : mem' (hBase + best) = mem (hBase + pos) := by
    simp only [mem', Function.update_self]
  have hread_other : ∀ j, j ≠ pos → j ≠ best → mem' (hBase + j) = mem (hBase + j) := by
    intro j h1 h2'
    simp only [mem', Function.update_of_ne (by omega : hBase + j ≠ hBase + best),
      Function.update_of_ne (by omega : hBase + j ≠ hBase + pos)]
  refine ⟨h.size_le, by omega, hbest_hi, ?_, ?_, ?_⟩
  · intro j hj1 hj2
    by_cases hjb : j = best
    · rw [hjb, hread_best]; exact h.lt_n pos h.pos_lo h.pos_hi
    · by_cases hjp : j = pos
      · rw [hjp, hread_pos]; exact h.lt_n best (by omega) hbest_hi
      · rw [hread_other j hjp hjb]; exact h.lt_n j hj1 hj2
  · intro j hj2 hjsz hjne
    by_cases hjb : j = best
    · rw [hjb, hbest_par, hread_pos, hread_best]; omega
    · by_cases hjp : j = pos
      · rw [hjp, hread_pos, hread_other (pos / 2) (by omega) (by omega)]
        exact h.grandparent (hjp ▸ hj2) best hbest_hi hbest_par
      · by_cases hcpos : j / 2 = pos
        · rw [hcpos, hread_pos, hread_other j hjp hjb]
          exact hbest_min j hjsz hcpos
        · rw [hread_other (j / 2) hcpos hjne, hread_other j hjp hjb]
          exact h.order_ne j hj2 hjsz hcpos
  · intro _ c hcsz hcbest
    rw [hbest_par, hread_pos, hread_other c (by omega) (by omega)]
    have hord := h.order_ne c (by omega) hcsz (by omega)
    rw [hcbest] at hord
    exact hord

/-- `Nat.log 2 c = Nat.log 2 p + 1` whenever `1 ≤ p` and `c / 2 = p`. -/
theorem log_of_div_two_eq {p c : ℕ} (hp : 1 ≤ p) (hc : c / 2 = p) :
    Nat.log 2 c = Nat.log 2 p + 1 := by
  have h2 : 2 ≤ c := by omega
  have h := Nat.log_div_base 2 c
  rw [hc] at h
  have hpos : 1 ≤ Nat.log 2 c := Nat.le_log_of_pow_le Nat.one_lt_two (by simpa using h2)
  omega

end Papers.arxiv_2608_30945.DAGProgram

end
