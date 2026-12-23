/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Basic.Graph
public import Papers.arxiv_2608_30945.Cuts.Tightest

/-!
# Essential terminals via cuts and edge deletion (Lemmas 3.1 and 3.3)

Formalizes the graph-theoretic lemmas of Section 3 relating essential terminals to the tightest
minimum cut and to single-edge deletion:

* `lemma_3_1`: a terminal `t ∈ T` is essential for `v ∉ T` if and only if `t` belongs to the
  separator of `tightestMinCut G T v`.
* `isEssential_of_mem_minCut_S`: any terminal in the separator of some minimum cut separating `v`
  from `T` is essential for `v`.
* `lemma_3_3`: deleting an edge `(a, b)` lowers `κ_G(v)` by at most one, and if it does not lower
  `κ_G(v)`, every terminal essential for `v` in `G` stays essential in `G ∖ (a, b)`.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

variable {V : Type*}

/-! ### Lemma 3.1: Essential terminals and the tightest minimum cut -/

/-- Moving a vertex `t ∈ S(C)` into `L(C)` gives a valid cut in `removeVertex G t` separating `v`
from `T.erase t` of size `|C| - 1`. -/
private theorem cut_removeVertex_of_mem_S [DecidableEq V] {G : Digraph V} {T : Finset V} {v t : V}
    {C : Cut V} (hC : C.Separates G T v) (htS : t ∈ C.S) :
    ∃ C' : Cut V, C'.Separates (removeVertex G t) (T.erase t) v ∧ C'.size + 1 = C.size := by
  let C' : Cut V := ⟨insert t C.L, C.S.erase t, C.R⟩
  have htR : t ∉ C.R := Finset.disjoint_left.mp hC.disjoint_SR htS
  refine ⟨C', ⟨?_, ?_, ?_, ?_, hC.mem_R, ?_, ?_⟩, ?_⟩
  · refine Finset.disjoint_left.mpr fun x hxL hxS => ?_
    rw [Finset.mem_insert] at hxL
    rw [Finset.mem_erase] at hxS
    rcases hxL with rfl | hxL'
    · exact hxS.left rfl
    · exact Finset.disjoint_left.mp hC.disjoint_LS hxL' hxS.right
  · refine Finset.disjoint_left.mpr fun x hxL hxR => ?_
    rw [Finset.mem_insert] at hxL
    rcases hxL with rfl | hxL'
    · exact htR hxR
    · exact Finset.disjoint_left.mp hC.disjoint_LR hxL' hxR
  · exact Finset.disjoint_left.mpr fun x hxS hxR =>
      Finset.disjoint_left.mp hC.disjoint_SR (Finset.mem_of_mem_erase hxS) hxR
  · intro x
    by_cases hxt : x = t
    · exact Or.inl (hxt ▸ Finset.mem_insert_self t C.L)
    · rcases hC.cover x with hxL | hxS | hxR
      · exact Or.inl (Finset.mem_insert_of_mem hxL)
      · exact Or.inr (Or.inl (Finset.mem_erase.mpr ⟨hxt, hxS⟩))
      · exact Or.inr (Or.inr hxR)
  · exact Finset.disjoint_left.mpr fun x hxT hxR =>
      Finset.disjoint_left.mp hC.disjoint_T_R (Finset.mem_of_mem_erase hxT) hxR
  · intro x hxR y hyL hxy
    rw [Finset.mem_insert] at hyL
    rcases hyL with rfl | hyL'
    · exact hxy.right.right rfl
    · exact hC.no_edge x hxR y hyL' hxy.left
  · exact Finset.card_erase_add_one htS

/-- Inserting a terminal `t ∈ T` into the separator of a cut separating `v` from `T.erase t` in
`removeVertex G t` produces a cut separating `v` from `T` in `G` of size at most `|C'| + 1`. -/
private theorem cut_insert_terminal_of_removeVertex [DecidableEq V] {G : Digraph V} {T : Finset V}
    {v t : V} (hv : v ∉ T) (ht : t ∈ T) {C' : Cut V}
    (hC' : C'.Separates (removeVertex G t) (T.erase t) v) :
    ∃ C'' : Cut V, C''.Separates G T v ∧ t ∈ C''.S ∧ C''.size ≤ C'.size + 1 := by
  let C'' : Cut V := ⟨C'.L.erase t, insert t C'.S, C'.R.erase t⟩
  have hvt : v ≠ t := fun h => hv (h ▸ ht)
  refine ⟨C'', ⟨?_, ?_, ?_, ?_, Finset.mem_erase.mpr ⟨hvt, hC'.mem_R⟩, ?_, ?_⟩,
    Finset.mem_insert_self t C'.S, Finset.card_insert_le t C'.S⟩
  · refine Finset.disjoint_left.mpr fun x hxL hxS => ?_
    rw [Finset.mem_erase] at hxL
    rw [Finset.mem_insert] at hxS
    rcases hxS with rfl | hxS'
    · exact hxL.left rfl
    · exact Finset.disjoint_left.mp hC'.disjoint_LS hxL.right hxS'
  · exact Finset.disjoint_left.mpr fun x hxL hxR =>
      Finset.disjoint_left.mp hC'.disjoint_LR (Finset.mem_of_mem_erase hxL)
        (Finset.mem_of_mem_erase hxR)
  · refine Finset.disjoint_left.mpr fun x hxS hxR => ?_
    rw [Finset.mem_insert] at hxS
    rw [Finset.mem_erase] at hxR
    rcases hxS with rfl | hxS'
    · exact hxR.left rfl
    · exact Finset.disjoint_left.mp hC'.disjoint_SR hxS' hxR.right
  · intro x
    by_cases hxt : x = t
    · exact Or.inr (Or.inl (hxt ▸ Finset.mem_insert_self t C'.S))
    · rcases hC'.cover x with hxL | hxS | hxR
      · exact Or.inl (Finset.mem_erase.mpr ⟨hxt, hxL⟩)
      · exact Or.inr (Or.inl (Finset.mem_insert_of_mem hxS))
      · exact Or.inr (Or.inr (Finset.mem_erase.mpr ⟨hxt, hxR⟩))
  · refine Finset.disjoint_left.mpr fun u huT huR => ?_
    rw [Finset.mem_erase] at huR
    exact Finset.disjoint_left.mp hC'.disjoint_T_R (Finset.mem_erase.mpr ⟨huR.left, huT⟩) huR.right
  · intro x hxR y hyL hxy
    rw [Finset.mem_erase] at hxR hyL
    exact hC'.no_edge x hxR.right y hyL.right ⟨hxy, hxR.left, hyL.left⟩

/-- **Lemma 3.1** (Section 3): for a non-terminal `v ∉ T` and a terminal `t ∈ T`, `t` is essential
for `v` in `G` if and only if `t` lies in the separator of the tightest minimum cut separating `v`
from `T`. -/
theorem lemma_3_1 [Fintype V] [DecidableEq V] (G : Digraph V) (T : Finset V) {v t : V}
    (hv : v ∉ T) (ht : t ∈ T) :
    IsEssential G T t v ↔ t ∈ (tightestMinCut G T v).S := by
  constructor
  · intro hess
    have hv' : v ∉ T.erase t := fun h => hv (Finset.mem_of_mem_erase h)
    obtain ⟨C', hC'sep, hC'size⟩ := exists_minCut (removeVertex G t) (T.erase t) hv'
    obtain ⟨C'', hC''sep, htC'', hC''le⟩ := cut_insert_terminal_of_removeVertex hv ht hC'sep
    have hge : terminalConnectivity G T v ≤ C''.size := terminalConnectivity_le_cut_size hC''sep
    have hle : C''.size ≤ terminalConnectivity G T v := by
      rw [← hess.connectivity_eq, ← hC'size]
      exact hC''le
    have hC''min : C''.IsMinCut G T v := ⟨hC''sep, le_antisymm hle hge⟩
    exact (lemma_2_9 G T hv).mem_sep_terminal ht ⟨C'', hC''min, htC''⟩
  · intro htS
    have hCmin : (tightestMinCut G T v).IsMinCut G T v := tightestMinCut_isMinCut G T hv
    obtain ⟨C', hC'sep, hC'size⟩ := cut_removeVertex_of_mem_S hCmin.left htS
    have hle : terminalConnectivity (removeVertex G t) (T.erase t) v ≤ C'.size :=
      terminalConnectivity_le_cut_size hC'sep
    have hge : terminalConnectivity G T v ≤
        terminalConnectivity (removeVertex G t) (T.erase t) v + 1 :=
      terminalConnectivity_le_removeVertex_add_one G T hv ht
    have hCsize : (tightestMinCut G T v).size = terminalConnectivity G T v := hCmin.right
    exact ⟨hv, ht, by omega⟩

/-- If a terminal `t ∈ T` lies in the separator of some minimum cut separating `v` from `T`, then
`t` is essential for `v`. -/
theorem isEssential_of_mem_minCut_S [Finite V] [DecidableEq V] {G : Digraph V} {T : Finset V}
    {v t : V} (ht : t ∈ T) {C : Cut V} (hC : C.IsMinCut G T v) (htS : t ∈ C.S) :
    IsEssential G T t v := by
  have := Fintype.ofFinite V
  exact (lemma_3_1 G T hC.left.not_mem_T ht).mpr
    ((lemma_2_9 G T hC.left.not_mem_T).mem_sep_terminal ht ⟨C, hC, htS⟩)

/-! ### Lemma 3.3: Edge deletion, terminal connectivity, and essentiality -/

/-- A terminal path not using the edge `(a, b)` remains a terminal path in `deleteEdge G a b`. -/
private theorem isTerminalPath_deleteEdge_of_not_mem {G : Digraph V} {T : Finset V} {a b v t : V}
    {p : List V} (hp : IsTerminalPath G T v t p) (hab : (a, b) ∉ p.zip p.tail) :
    IsTerminalPath (deleteEdge G a b) T v t p := by
  refine ⟨hp.mem_terminals, ⟨hp.nodup, hp.head?_eq, hp.getLast?_eq, ?_⟩,
    hp.not_mem_terminals_dropLast⟩
  rw [Digraph.isChain_iff_forall_mem_zip_tail]
  intro e he
  have hadj : G.Adj e.1 e.2 := (Digraph.isChain_iff_forall_mem_zip_tail.mp hp.isChain) e he
  refine ⟨hadj, fun hEq => hab ?_⟩
  have heEq : e = (a, b) := Prod.ext hEq.left hEq.right
  exact heEq ▸ he

/-- **Lemma 3.3** (Section 3): deleting an edge `(a, b)` lowers `κ_G(v)` by at most one, and if it
does not lower `κ_G(v)`, then every terminal essential for `v` in `G` remains essential for `v` in
`G ∖ (a, b)`. -/
theorem lemma_3_3 [DecidableEq V] (G : Digraph V) (T : Finset V) (a b v : V) :
    terminalConnectivity G T v - 1 ≤ terminalConnectivity (deleteEdge G a b) T v ∧
      (terminalConnectivity (deleteEdge G a b) T v = terminalConnectivity G T v →
        ∀ t, IsEssential G T t v → IsEssential (deleteEdge G a b) T t v) := by
  constructor
  · obtain ⟨P, hP⟩ := exists_isDisjointTerminalPaths_terminalConnectivity G T v
    have huniq : ∀ i j, (a, b) ∈ (P i).zip (P i).tail → (a, b) ∈ (P j).zip (P j).tail → i = j := by
      intro i j hi hj
      by_contra hne
      exact hP.arcDisjoint hne (a, b) hi hj
    obtain ⟨f, hfinj, hfavoid⟩ :=
      exists_inj_avoiding_subsingleton (fun i => (a, b) ∈ (P i).zip (P i).tail) huniq
    have hsub : IsDisjointTerminalPaths (deleteEdge G a b) T v (fun k => P (f k)) := by
      refine ⟨fun k => ?_, fun i j hij => hP.ends_ne (hfinj.ne hij),
        fun i j hij => hP.eq_of_mem (hfinj.ne hij)⟩
      obtain ⟨t, hp⟩ := hP.isTerminalPath (f k)
      exact ⟨t, isTerminalPath_deleteEdge_of_not_mem hp (hfavoid k)⟩
    exact hsub.le_terminalConnectivity
  · intro heq t ht
    have hge : terminalConnectivity (deleteEdge G a b) T v ≤
        terminalConnectivity (removeVertex (deleteEdge G a b) t) (T.erase t) v + 1 :=
      terminalConnectivity_le_removeVertex_add_one (deleteEdge G a b) T ht.not_mem ht.mem
    have hle : terminalConnectivity (removeVertex (deleteEdge G a b) t) (T.erase t) v ≤
        terminalConnectivity (removeVertex G t) (T.erase t) v :=
      terminalConnectivity_mono_adj (G₁ := removeVertex (deleteEdge G a b) t)
        (G₂ := removeVertex G t) (fun _ _ h => ⟨h.left.left, h.right⟩) (T.erase t) v
    have hbase : terminalConnectivity (removeVertex G t) (T.erase t) v + 1 =
        terminalConnectivity G T v := ht.connectivity_eq
    exact ⟨ht.not_mem, ht.mem, by omega⟩

/-- Deleting a single edge lowers `κ_G(v)` by at most one (first part of Lemma 3.3). -/
theorem terminalConnectivity_sub_one_le_deleteEdge (G : Digraph V) (T : Finset V)
    (a b v : V) :
    terminalConnectivity G T v - 1 ≤ terminalConnectivity (deleteEdge G a b) T v := by
  classical
  exact (lemma_3_3 G T a b v).left

/-- If deleting `(a, b)` does not lower `κ_G(v)`, then every terminal essential for `v` in `G`
remains essential in `G ∖ (a, b)` (second part of Lemma 3.3). -/
theorem IsEssential.deleteEdge_of_connectivity_eq [DecidableEq V] {G : Digraph V} {T : Finset V}
    {a b v t : V} (ht : IsEssential G T t v)
    (heq : terminalConnectivity (deleteEdge G a b) T v = terminalConnectivity G T v) :
    IsEssential (deleteEdge G a b) T t v :=
  (lemma_3_3 G T a b v).right heq t ht

end Papers.arxiv_2608_30945

end
