/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Bridge.Normalize
public import Papers.arxiv_2608_30945.Statement.Relaxed

/-!
# Live subgraphs and graph operations on adjacency lists

The algorithms `GLPartition` and `GLWeightedPartition` keep original vertex numbers `0, …, n - 1`,
tracking the current vertex set in a list `live` (`alive`) while dead vertices have empty
out-neighbour lists and never appear in any row (`IsLiveAdj`).

This file defines the induced subgraph `liveGraph adj live` on
`{v : Fin adj.length // (v : ℕ) ∈ live}`, proves that each list operation (`Algorithm.deleteVertex`,
`Algorithm.contractInto`, `Algorithm.deleteArc`, `Algorithm.deleteVertices`) preserves both
`IsLiveAdj` and `IsNormalized`, constructs explicit digraph isomorphisms to the graph operations
`deleteVertex`, `contract`, `deleteEdge` and `deleteSet`, and proves that `terminalConnectivity`,
`IsEssential`, `IsCritical`, `outDegree` and `preTerminals` agree between `liveGraph adj live`
and `graphOf adj` on live vertices.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

section LiveGraphDef

/-- The subgraph of `graphOf adj` induced by the vertices in `live`. -/
@[expose] def liveGraph (adj : List (List ℕ)) (live : List ℕ) :
    Digraph {v : Fin adj.length // (v : ℕ) ∈ live} where
  Adj u v := (graphOf adj).Adj u.1 v.1

/-- The terminals of `ts` among the live vertices of `adj`. -/
@[expose] def liveTerminalSet (adj : List (List ℕ)) (live ts : List ℕ) :
    Finset {v : Fin adj.length // (v : ℕ) ∈ live} :=
  Finset.univ.filter fun v => (v.1 : ℕ) ∈ ts

/-- The live-graph invariant on an adjacency list `adj` and live-vertex list `live`: dead vertices
have empty rows and no row lists a dead vertex. -/
structure IsLiveAdj (adj : List (List ℕ)) (live : List ℕ) : Prop where
  /-- Every dead vertex has an empty out-neighbour list. -/
  dead_empty : ∀ u, u ∉ live → adj.getD u [] = []
  /-- Every out-neighbour listed in `adj` is live. -/
  mem_live : ∀ l ∈ adj, ∀ w ∈ l, w ∈ live

/-- Every vertex listed in row `u` of `adj` is live under `IsLiveAdj`. -/
theorem IsLiveAdj.mem_live_getD {adj : List (List ℕ)} {live : List ℕ}
    (h : IsLiveAdj adj live) {u w : ℕ} (hw : w ∈ adj.getD u []) : w ∈ live := by
  by_cases hu : u < adj.length
  · have hmem : adj.getD u [] ∈ adj := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
      exact List.getElem_mem hu
    exact h.mem_live _ hmem w hw
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hu)] at hw
    simp only [Option.getD_none, List.not_mem_nil] at hw

/-- The initial normalized adjacency list satisfies `IsLiveAdj` with `List.range adj.length`. -/
theorem isLiveAdj_normalize_range (adj : List (List ℕ)) (ts : List ℕ) :
    IsLiveAdj (Algorithm.normalize adj ts) (List.range adj.length) := by
  have hnorm := isNormalized_normalize adj ts
  refine ⟨?_, ?_⟩
  · intro u hu
    rw [List.mem_range] at hu
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by rw [normalize_length]; exact Nat.le_of_not_lt hu)]
    rfl
  · intro l hl w hw
    rw [List.mem_range]
    have hlt := hnorm.adj_lt l hl w hw
    rwa [normalize_length] at hlt

/-- When `live = List.range adj.length`, `liveGraph` is canonically isomorphic to `graphOf`. -/
@[expose] def liveGraphRangeIso (adj : List (List ℕ)) :
    (liveGraph adj (List.range adj.length)).Iso (graphOf adj) where
  toEquiv :=
    { toFun := Subtype.val
      invFun := fun v => ⟨v, List.mem_range.mpr v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  map_rel_iff' := by
    intro _ _
    rfl

end LiveGraphDef

section RowLemmas

/-- `Algorithm.deleteVertex` preserves `adj.length`. -/
theorem deleteVertex_length (adj : List (List ℕ)) (t : ℕ) :
    (Algorithm.deleteVertex adj t).length = adj.length := by
  simp only [Algorithm.deleteVertex, List.length_set, List.length_map]

/-- Row `u` of `Algorithm.deleteVertex adj t`. -/
theorem deleteVertex_getD (adj : List (List ℕ)) (t u : ℕ) :
    (Algorithm.deleteVertex adj t).getD u [] =
      if u = t then [] else (adj.getD u []).filter (· ≠ t) := by
  by_cases hu : u < adj.length
  · have hu' : u < (Algorithm.deleteVertex adj t).length := (deleteVertex_length adj t).symm ▸ hu
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hu', List.getElem?_eq_getElem hu, Option.getD_some, Option.getD_some]
    simp only [Algorithm.deleteVertex]
    by_cases hut : u = t
    · subst hut
      simp only [List.getElem_set_self, ↓reduceIte]
    · simp only [List.getElem_set_ne (Ne.symm hut), List.getElem_map, hut, ↓reduceIte]
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by rw [deleteVertex_length]; exact Nat.le_of_not_lt hu),
      List.getElem?_eq_none (Nat.le_of_not_lt hu)]
    simp only [Option.getD_none, List.filter_nil, ite_self]

/-- `Algorithm.contractInto` preserves `adj.length`. -/
theorem contractInto_length (adj : List (List ℕ)) (p t : ℕ) :
    (Algorithm.contractInto adj p t).length = adj.length := by
  simp only [Algorithm.contractInto, List.length_set, List.length_map]

/-- Row `u` of `Algorithm.contractInto adj p t`. -/
theorem contractInto_getD (adj : List (List ℕ)) (p t u : ℕ) :
    (Algorithm.contractInto adj p t).getD u [] =
      if u = p then [] else ((adj.getD u []).map fun x => if x = p then t else x).eraseDups := by
  by_cases hu : u < adj.length
  · have hu' : u < (Algorithm.contractInto adj p t).length :=
      (contractInto_length adj p t).symm ▸ hu
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hu', List.getElem?_eq_getElem hu, Option.getD_some, Option.getD_some]
    simp only [Algorithm.contractInto]
    by_cases hup : u = p
    · subst hup
      simp only [List.getElem_set_self, ↓reduceIte]
    · simp only [List.getElem_set_ne (Ne.symm hup), List.getElem_map, hup, ↓reduceIte]
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by rw [contractInto_length]; exact Nat.le_of_not_lt hu),
      List.getElem?_eq_none (Nat.le_of_not_lt hu)]
    simp only [Option.getD_none, List.map_nil, List.eraseDups_nil, ite_self]

/-- `Algorithm.deleteArc` preserves `adj.length`. -/
theorem deleteArc_length (adj : List (List ℕ)) (a b : ℕ) :
    (Algorithm.deleteArc adj a b).length = adj.length := by
  simp only [Algorithm.deleteArc, List.length_modify]

/-- Row `u` of `Algorithm.deleteArc adj a b`. -/
theorem deleteArc_getD (adj : List (List ℕ)) (a b u : ℕ) :
    (Algorithm.deleteArc adj a b).getD u [] =
      if u = a then (adj.getD u []).filter (· ≠ b) else adj.getD u [] := by
  by_cases hu : u < adj.length
  · have hu' : u < (Algorithm.deleteArc adj a b).length := (deleteArc_length adj a b).symm ▸ hu
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hu', List.getElem?_eq_getElem hu, Option.getD_some, Option.getD_some]
    simp only [Algorithm.deleteArc, List.getElem_modify]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by rw [deleteArc_length]; exact Nat.le_of_not_lt hu),
      List.getElem?_eq_none (Nat.le_of_not_lt hu)]
    simp only [Option.getD_none, List.filter_nil, ite_self]

/-- `Algorithm.deleteVertices` preserves `adj.length`. -/
theorem deleteVertices_length (adj : List (List ℕ)) (X : List ℕ) :
    (Algorithm.deleteVertices adj X).length = adj.length := by
  simp only [Algorithm.deleteVertices, List.length_mapIdx]

/-- Row `u` of `Algorithm.deleteVertices adj X`. -/
theorem deleteVertices_getD (adj : List (List ℕ)) (X : List ℕ) (u : ℕ) :
    (Algorithm.deleteVertices adj X).getD u [] =
      if u ∈ X then [] else (adj.getD u []).filter (· ∉ X) := by
  by_cases hu : u < adj.length
  · have hu' : u < (Algorithm.deleteVertices adj X).length :=
      (deleteVertices_length adj X).symm ▸ hu
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hu', List.getElem?_eq_getElem hu, Option.getD_some, Option.getD_some]
    simp only [Algorithm.deleteVertices, List.getElem_mapIdx]
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by rw [deleteVertices_length]; exact Nat.le_of_not_lt hu),
      List.getElem?_eq_none (Nat.le_of_not_lt hu)]
    simp only [Option.getD_none, List.filter_nil, ite_self]

end RowLemmas

section Invariants

private lemma getElem_eq_getD_self (adj : List (List ℕ)) {u : ℕ} (hu : u < adj.length) :
    adj[u] = adj.getD u [] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]

/-- `Algorithm.deleteVertex` preserves `IsLiveAdj` with `live.erase t`. -/
theorem IsLiveAdj.deleteVertex {adj : List (List ℕ)} {live : List ℕ} (h : IsLiveAdj adj live)
    (t : ℕ) : IsLiveAdj (Algorithm.deleteVertex adj t) (live.erase t) := by
  refine ⟨?_, ?_⟩
  · intro u hu
    rw [deleteVertex_getD]
    by_cases hut : u = t
    · simp only [hut, ↓reduceIte]
    · have hunot : u ∉ live := fun hm => hu (List.mem_erase_of_ne hut |>.mpr hm)
      simp only [hut, ↓reduceIte, h.dead_empty u hunot, List.filter_nil]
  · intro l hl w hw
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hl
    rw [getElem_eq_getD_self _ hu, deleteVertex_getD] at hw
    split_ifs at hw with hut
    · simp only [List.not_mem_nil] at hw
    · rw [List.mem_filter] at hw
      have hne : w ≠ t := decide_eq_true_iff.mp hw.right
      exact (List.mem_erase_of_ne hne).mpr (h.mem_live_getD hw.left)

/-- `Algorithm.contractInto` preserves `IsLiveAdj` with `live.erase p` when `t ∈ live` and
`p ≠ t`. -/
theorem IsLiveAdj.contractInto {adj : List (List ℕ)} {live : List ℕ} (h : IsLiveAdj adj live)
    {p t : ℕ} (ht : t ∈ live) (hpt : p ≠ t) :
    IsLiveAdj (Algorithm.contractInto adj p t) (live.erase p) := by
  refine ⟨?_, ?_⟩
  · intro u hu
    rw [contractInto_getD]
    by_cases hup : u = p
    · simp only [hup, ↓reduceIte]
    · have hunot : u ∉ live := fun hm => hu ((List.mem_erase_of_ne hup).mpr hm)
      simp only [hup, ↓reduceIte, h.dead_empty u hunot, List.map_nil, List.eraseDups_nil]
  · intro l hl w hw
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hl
    rw [getElem_eq_getD_self _ hu, contractInto_getD] at hw
    split_ifs at hw with hup
    · simp only [List.not_mem_nil] at hw
    · rw [List.mem_eraseDups, List.mem_map] at hw
      obtain ⟨x, hx, rfl⟩ := hw
      by_cases hxp : x = p
      · simp only [hxp, ↓reduceIte]
        exact (List.mem_erase_of_ne (Ne.symm hpt)).mpr ht
      · simp only [hxp, ↓reduceIte]
        exact (List.mem_erase_of_ne hxp).mpr (h.mem_live_getD hx)

/-- `Algorithm.deleteArc` preserves `IsLiveAdj`. -/
theorem IsLiveAdj.deleteArc {adj : List (List ℕ)} {live : List ℕ} (h : IsLiveAdj adj live)
    (a b : ℕ) : IsLiveAdj (Algorithm.deleteArc adj a b) live := by
  refine ⟨?_, ?_⟩
  · intro u hu
    rw [deleteArc_getD, h.dead_empty u hu]
    simp only [List.filter_nil, ite_self]
  · intro l hl w hw
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hl
    rw [getElem_eq_getD_self _ hu, deleteArc_getD] at hw
    split_ifs at hw
    · exact h.mem_live_getD (List.mem_filter.mp hw).left
    · exact h.mem_live_getD hw

/-- `Algorithm.deleteVertices` preserves `IsLiveAdj` with `live.filter (· ∉ X)`. -/
theorem IsLiveAdj.deleteVertices {adj : List (List ℕ)} {live : List ℕ} (h : IsLiveAdj adj live)
    (X : List ℕ) : IsLiveAdj (Algorithm.deleteVertices adj X) (live.filter (· ∉ X)) := by
  refine ⟨?_, ?_⟩
  · intro u hu
    rw [deleteVertices_getD]
    by_cases huX : u ∈ X
    · simp only [huX, ↓reduceIte]
    · have hunot : u ∉ live := by
        intro hm
        exact hu (List.mem_filter.mpr ⟨hm, decide_eq_true huX⟩)
      simp only [huX, ↓reduceIte, h.dead_empty u hunot, List.filter_nil]
  · intro l hl w hw
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hl
    rw [getElem_eq_getD_self _ hu, deleteVertices_getD] at hw
    split_ifs at hw with huX
    · simp only [List.not_mem_nil] at hw
    · rw [List.mem_filter] at hw
      exact List.mem_filter.mpr ⟨h.mem_live_getD hw.left, hw.right⟩

/-- `Algorithm.deleteVertex` preserves `IsNormalized` when removing a terminal. -/
theorem IsNormalized.deleteVertex {adj : List (List ℕ)} {ts : List ℕ} (h : IsNormalized adj ts)
    (t : ℕ) {ts' : List ℕ} (hts' : ∀ x ∈ ts', x ∈ ts) :
    IsNormalized (Algorithm.deleteVertex adj t) ts' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l hl w hw
    rw [deleteVertex_length]
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hl
    have hu' : u < adj.length := (deleteVertex_length adj t) ▸ hu
    rw [getElem_eq_getD_self _ hu, deleteVertex_getD] at hw
    split_ifs at hw
    · simp only [List.not_mem_nil] at hw
    · exact h.adj_lt _ (by rw [← getElem_eq_getD_self _ hu']; exact List.getElem_mem hu') w
        (List.mem_filter.mp hw).left
  · intro l hl
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hl
    have hu' : u < adj.length := (deleteVertex_length adj t) ▸ hu
    rw [getElem_eq_getD_self _ hu, deleteVertex_getD]
    split_ifs
    · exact List.nodup_nil
    · exact (h.nodup _ (by rw [← getElem_eq_getD_self _ hu']; exact List.getElem_mem hu')).filter _
  · intro u hu
    rw [deleteVertex_length] at hu
    rw [deleteVertex_getD]
    split_ifs
    · exact List.not_mem_nil
    · intro hmem
      exact h.loopless u hu (List.mem_filter.mp hmem).left
  · intro x hx
    rw [deleteVertex_getD, h.terminals_empty x (hts' x hx)]
    simp only [List.filter_nil, ite_self]

/-- `Algorithm.contractInto` preserves `IsNormalized` when contracting into a terminal `t ∈ ts`. -/
theorem IsNormalized.contractInto {adj : List (List ℕ)} {ts : List ℕ} (h : IsNormalized adj ts)
    (p : ℕ) {t : ℕ} (ht : t ∈ ts) (htlt : t < adj.length) :
    IsNormalized (Algorithm.contractInto adj p t) ts := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l hl w hw
    rw [contractInto_length]
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hl
    have hu' : u < adj.length := (contractInto_length adj p t) ▸ hu
    rw [getElem_eq_getD_self _ hu, contractInto_getD] at hw
    split_ifs at hw
    · simp only [List.not_mem_nil] at hw
    · rw [List.mem_eraseDups, List.mem_map] at hw
      obtain ⟨x, hx, rfl⟩ := hw
      split_ifs
      · exact htlt
      · exact h.adj_lt _ (by rw [← getElem_eq_getD_self _ hu']; exact List.getElem_mem hu') x hx
  · intro l hl
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hl
    rw [getElem_eq_getD_self _ hu, contractInto_getD]
    split_ifs
    · exact List.nodup_nil
    · exact nodup_eraseDups _
  · intro u hu
    rw [contractInto_length] at hu
    rw [contractInto_getD]
    split_ifs
    · exact List.not_mem_nil
    · rw [List.mem_eraseDups, List.mem_map]
      rintro ⟨x, hx, hxu⟩
      by_cases hxp : x = p
      · simp only [hxp, ↓reduceIte] at hxu
        subst hxu
        rw [h.terminals_empty t ht] at hx
        exact List.not_mem_nil hx
      · simp only [hxp, ↓reduceIte] at hxu
        subst hxu
        exact h.loopless x hu hx
  · intro x hx
    rw [contractInto_getD, h.terminals_empty x hx]
    simp only [List.map_nil, List.eraseDups_nil, ite_self]

/-- `Algorithm.deleteArc` preserves `IsNormalized`. -/
theorem IsNormalized.deleteArc {adj : List (List ℕ)} {ts : List ℕ} (h : IsNormalized adj ts)
    (a b : ℕ) : IsNormalized (Algorithm.deleteArc adj a b) ts := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l hl w hw
    rw [deleteArc_length]
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hl
    have hu' : u < adj.length := (deleteArc_length adj a b) ▸ hu
    rw [getElem_eq_getD_self _ hu, deleteArc_getD] at hw
    have hrow : adj.getD u [] ∈ adj := by
      rw [← getElem_eq_getD_self _ hu']; exact List.getElem_mem hu'
    split_ifs at hw
    · exact h.adj_lt _ hrow w (List.mem_filter.mp hw).left
    · exact h.adj_lt _ hrow w hw
  · intro l hl
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hl
    have hu' : u < adj.length := (deleteArc_length adj a b) ▸ hu
    have hrow : adj.getD u [] ∈ adj := by
      rw [← getElem_eq_getD_self _ hu']; exact List.getElem_mem hu'
    rw [getElem_eq_getD_self _ hu, deleteArc_getD]
    split_ifs
    · exact (h.nodup _ hrow).filter _
    · exact h.nodup _ hrow
  · intro u hu
    rw [deleteArc_length] at hu
    rw [deleteArc_getD]
    split_ifs
    · intro hmem
      exact h.loopless u hu (List.mem_filter.mp hmem).left
    · exact h.loopless u hu
  · intro x hx
    rw [deleteArc_getD, h.terminals_empty x hx]
    simp only [List.filter_nil, ite_self]

/-- `Algorithm.deleteVertices` preserves `IsNormalized` for any terminal subset `ts' ⊆ ts`. -/
theorem IsNormalized.deleteVertices {adj : List (List ℕ)} {ts : List ℕ} (h : IsNormalized adj ts)
    (X : List ℕ) {ts' : List ℕ} (hts' : ∀ x ∈ ts', x ∈ ts) :
    IsNormalized (Algorithm.deleteVertices adj X) ts' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l hl w hw
    rw [deleteVertices_length]
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hl
    have hu' : u < adj.length := (deleteVertices_length adj X) ▸ hu
    rw [getElem_eq_getD_self _ hu, deleteVertices_getD] at hw
    split_ifs at hw
    · simp only [List.not_mem_nil] at hw
    · exact h.adj_lt _ (by rw [← getElem_eq_getD_self _ hu']; exact List.getElem_mem hu') w
        (List.mem_filter.mp hw).left
  · intro l hl
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hl
    have hu' : u < adj.length := (deleteVertices_length adj X) ▸ hu
    rw [getElem_eq_getD_self _ hu, deleteVertices_getD]
    split_ifs
    · exact List.nodup_nil
    · exact (h.nodup _ (by rw [← getElem_eq_getD_self _ hu']; exact List.getElem_mem hu')).filter _
  · intro u hu
    rw [deleteVertices_length] at hu
    rw [deleteVertices_getD]
    split_ifs
    · exact List.not_mem_nil
    · intro hmem
      exact h.loopless u hu (List.mem_filter.mp hmem).left
  · intro x hx
    rw [deleteVertices_getD, h.terminals_empty x (hts' x hx)]
    simp only [List.filter_nil, ite_self]

end Invariants

section OperationIsos

/-- Equivalence between `{v : Fin m // (v : ℕ) ∈ live.erase x}` and `{y // y ≠ x}` when
`m = n` and `live.Nodup`. -/
@[expose] def eraseVertexEquiv {n m : ℕ} (hlen : m = n) {live : List ℕ} (hlive : live.Nodup)
    (x : {v : Fin n // (v : ℕ) ∈ live}) :
    {v : Fin m // (v : ℕ) ∈ live.erase x.1} ≃ {y : {v : Fin n // (v : ℕ) ∈ live} // y ≠ x} where
  toFun v :=
    ⟨⟨v.val.cast hlen, List.mem_of_mem_erase v.property⟩, by
      intro heq
      have hval : (v.val : ℕ) = (x.val : ℕ) := congrArg (fun z => (z.val : ℕ)) heq
      have hne : (v.val : ℕ) ≠ (x.val : ℕ) := (hlive.mem_erase_iff.mp v.property).left
      exact hne hval⟩
  invFun y :=
    ⟨y.val.val.cast hlen.symm, by
      have hne : (y.val.val : ℕ) ≠ (x.val : ℕ) := fun h => y.property (Subtype.ext (Fin.ext h))
      exact (List.mem_erase_of_ne hne).mpr y.val.property⟩
  left_inv v := by
    apply Subtype.ext
    ext
    rfl
  right_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    ext
    rfl

/-- `Algorithm.deleteVertex adj t` on `live.erase t` is isomorphic to
`deleteVertex (liveGraph adj live) t`. -/
@[expose] def liveGraphDeleteVertexIso (adj : List (List ℕ)) (live : List ℕ) (hlive : live.Nodup)
    (t : {v : Fin adj.length // (v : ℕ) ∈ live}) :
    (liveGraph (Algorithm.deleteVertex adj t.1) (live.erase t.1)).Iso
      (deleteVertex (liveGraph adj live) t) where
  toEquiv := eraseVertexEquiv (deleteVertex_length adj t.1) hlive t
  map_rel_iff' := by
    intro u v
    have hu : (u.val : ℕ) ≠ (t.val : ℕ) := (hlive.mem_erase_iff.mp u.property).left
    have hv : (v.val : ℕ) ≠ (t.val : ℕ) := (hlive.mem_erase_iff.mp v.property).left
    simp only [deleteVertex, liveGraph, graphOf, eraseVertexEquiv, Equiv.coe_fn_mk, Fin.val_cast,
      deleteVertex_getD, hu, ↓reduceIte, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => ⟨h, hv⟩, fun h => h.left⟩

/-- Under `liveGraphDeleteVertexIso`, the live terminals after removing `t` map to
`(liveTerminalSet adj live ts).subtype (· ≠ t)`. -/
theorem liveTerminalSet_map_deleteVertex (adj : List (List ℕ)) (live : List ℕ) (hlive : live.Nodup)
    (t : {v : Fin adj.length // (v : ℕ) ∈ live}) (ts ts' : List ℕ)
    (hts' : ∀ x, x ∈ ts' ↔ x ∈ ts ∧ x ≠ (t.1 : ℕ)) :
    (liveTerminalSet (Algorithm.deleteVertex adj t.1) (live.erase t.1) ts').map
      (liveGraphDeleteVertexIso adj live hlive t).toEquiv.toEmbedding =
      (liveTerminalSet adj live ts).subtype (· ≠ t) := by
  ext y
  simp only [mem_map_equiv, mem_subtype, liveTerminalSet, mem_filter, mem_univ, true_and,
    liveGraphDeleteVertexIso, eraseVertexEquiv, Equiv.coe_fn_symm_mk, Fin.val_cast, hts']
  have hne : (y.val.val : ℕ) ≠ (t.val : ℕ) := fun h => y.property (Subtype.ext (Fin.ext h))
  exact ⟨fun h => h.left, fun h => ⟨h, hne⟩⟩

/-- `Algorithm.contractInto adj p t` on `live.erase p` is isomorphic to
`contract (liveGraph adj live) p t`. -/
@[expose] def liveGraphContractIso (adj : List (List ℕ)) (live : List ℕ) (hlive : live.Nodup)
    (p t : {v : Fin adj.length // (v : ℕ) ∈ live}) :
    (liveGraph (Algorithm.contractInto adj p.1 t.1) (live.erase p.1)).Iso
      (contract (liveGraph adj live) p t) where
  toEquiv := eraseVertexEquiv (contractInto_length adj p.1 t.1) hlive p
  map_rel_iff' := by
    intro u v
    have hu : (u.1 : ℕ) ≠ (p.1 : ℕ) := (hlive.mem_erase_iff.mp u.2).1
    have hv : (v.1 : ℕ) ≠ (p.1 : ℕ) := (hlive.mem_erase_iff.mp v.2).1
    simp only [contract, liveGraph, graphOf, eraseVertexEquiv, Equiv.coe_fn_mk, Fin.val_cast,
      contractInto_getD, hu, ↓reduceIte, List.mem_eraseDups, List.mem_map]
    constructor
    · rintro (huv | ⟨hvt, hup⟩)
      · exact ⟨(v.1 : ℕ), huv, by simp only [hv, ↓reduceIte]⟩
      · have hval : (t.1 : ℕ) = (v.1 : ℕ) := congrArg (fun z => (z.1 : ℕ)) hvt.symm
        exact ⟨(p.1 : ℕ), hup, by simp only [↓reduceIte, hval]⟩
    · rintro ⟨x, hx, hxv⟩
      by_cases hxp : x = (p.1 : ℕ)
      · simp only [hxp, ↓reduceIte] at hxv
        exact Or.inr ⟨Subtype.ext (Fin.ext hxv.symm), hxp ▸ hx⟩
      · simp only [hxp, ↓reduceIte] at hxv
        exact Or.inl (hxv ▸ hx)

/-- Under `liveGraphContractIso`, the live terminals map to
`(liveTerminalSet adj live ts).subtype (· ≠ p)`. -/
theorem liveTerminalSet_map_contract (adj : List (List ℕ)) (live : List ℕ) (hlive : live.Nodup)
    (p t : {v : Fin adj.length // (v : ℕ) ∈ live}) (ts : List ℕ) :
    (liveTerminalSet (Algorithm.contractInto adj p.1 t.1) (live.erase p.1) ts).map
      (liveGraphContractIso adj live hlive p t).toEquiv.toEmbedding =
      (liveTerminalSet adj live ts).subtype (· ≠ p) := by
  ext y
  simp only [mem_map_equiv, mem_subtype, liveTerminalSet, mem_filter, mem_univ, true_and,
    liveGraphContractIso, eraseVertexEquiv, Equiv.coe_fn_symm_mk, Fin.val_cast]

/-- `Algorithm.deleteArc adj a b` on `live` is isomorphic to
`deleteEdge (liveGraph adj live) a b`. -/
@[expose] def liveGraphDeleteArcIso (adj : List (List ℕ)) (live : List ℕ)
    (a b : {v : Fin adj.length // (v : ℕ) ∈ live}) :
    (liveGraph (Algorithm.deleteArc adj a.1 b.1) live).Iso
      (deleteEdge (liveGraph adj live) a b) where
  toEquiv :=
    { toFun := fun v => ⟨v.1.cast (deleteArc_length adj a.1 b.1), v.2⟩
      invFun := fun v => ⟨v.1.cast (deleteArc_length adj a.1 b.1).symm, v.2⟩
      left_inv := fun _ => by apply Subtype.ext; ext; rfl
      right_inv := fun _ => by apply Subtype.ext; ext; rfl }
  map_rel_iff' := by
    intro u v
    simp only [deleteEdge, liveGraph, graphOf, Equiv.coe_fn_mk, Fin.val_cast, deleteArc_getD]
    by_cases hua : (u.1 : ℕ) = (a.1 : ℕ)
    · have hua' : (⟨u.1.cast (deleteArc_length adj a.1 b.1), u.2⟩ :
          {v : Fin adj.length // (v : ℕ) ∈ live}) = a := Subtype.ext (Fin.ext hua)
      simp only [hua, ↓reduceIte, hua', true_and, List.mem_filter, decide_eq_true_eq, ne_eq]
      exact and_congr_right fun _ =>
        ⟨fun h hv => h (Subtype.ext (Fin.ext hv)),
         fun h hv => h (congrArg (fun z => (z.1 : ℕ)) hv)⟩
    · have hua' : (⟨u.1.cast (deleteArc_length adj a.1 b.1), u.2⟩ :
          {v : Fin adj.length // (v : ℕ) ∈ live}) ≠ a :=
        fun h => hua (congrArg (fun z => (z.1 : ℕ)) h)
      simp only [hua, ↓reduceIte, hua', false_and, not_false_eq_true, and_true]

/-- Under `liveGraphDeleteArcIso`, the live terminals are unchanged. -/
theorem liveTerminalSet_map_deleteArc (adj : List (List ℕ)) (live : List ℕ)
    (a b : {v : Fin adj.length // (v : ℕ) ∈ live}) (ts : List ℕ) :
    (liveTerminalSet (Algorithm.deleteArc adj a.1 b.1) live ts).map
      (liveGraphDeleteArcIso adj live a b).toEquiv.toEmbedding =
      liveTerminalSet adj live ts := by
  ext y
  simp only [mem_map_equiv, liveTerminalSet, mem_filter, mem_univ, true_and,
    liveGraphDeleteArcIso, Equiv.coe_fn_symm_mk, Fin.val_cast]

/-- `Algorithm.deleteVertices adj X` on `live.filter (· ∉ X)` is isomorphic to
`deleteSet (liveGraph adj live) {v | (v.1 : ℕ) ∈ X}`. -/
@[expose] def liveGraphDeleteVerticesIso (adj : List (List ℕ)) (live X : List ℕ) :
    (liveGraph (Algorithm.deleteVertices adj X) (live.filter (· ∉ X))).Iso
      (deleteSet (liveGraph adj live) {v | (v.1 : ℕ) ∈ X}) where
  toEquiv :=
    { toFun := fun v =>
        ⟨⟨v.val.cast (deleteVertices_length adj X), (List.mem_filter.mp v.property).left⟩, by
          have h := decide_eq_true_iff.mp (List.mem_filter.mp v.property).right
          simpa only [Set.mem_ofPred_eq, Fin.val_cast] using h⟩
      invFun := fun y =>
        ⟨y.val.val.cast (deleteVertices_length adj X).symm,
          List.mem_filter.mpr ⟨y.val.property, decide_eq_true y.property⟩⟩
      left_inv := fun _ => by apply Subtype.ext; ext; rfl
      right_inv := fun _ => by apply Subtype.ext; apply Subtype.ext; ext; rfl }
  map_rel_iff' := by
    intro u v
    have hu : (u.val : ℕ) ∉ X := decide_eq_true_iff.mp (List.mem_filter.mp u.property).right
    have hv : (v.val : ℕ) ∉ X := decide_eq_true_iff.mp (List.mem_filter.mp v.property).right
    simp only [deleteSet, liveGraph, graphOf, Equiv.coe_fn_mk, Fin.val_cast, deleteVertices_getD,
      hu, ↓reduceIte, List.mem_filter, decide_eq_true_eq, hv, not_false_eq_true, and_true]

/-- Under `liveGraphDeleteVerticesIso`, the live terminals after removing `X` map to
`(liveTerminalSet adj live ts).subtype (· ∉ {v | (v.1 : ℕ) ∈ X})`. -/
theorem liveTerminalSet_map_deleteVertices (adj : List (List ℕ)) (live X ts ts' : List ℕ)
    (hts' : ∀ x, x ∈ ts' ↔ x ∈ ts ∧ x ∉ X) :
    (liveTerminalSet (Algorithm.deleteVertices adj X) (live.filter (· ∉ X)) ts').map
      (liveGraphDeleteVerticesIso adj live X).toEquiv.toEmbedding =
      (liveTerminalSet adj live ts).subtype (· ∉ {v | (v.1 : ℕ) ∈ X}) := by
  ext y
  simp only [mem_map_equiv, mem_subtype, liveTerminalSet, mem_filter, mem_univ, true_and,
    liveGraphDeleteVerticesIso, Equiv.coe_fn_symm_mk, Fin.val_cast, hts']
  have hy : (y.val.val : ℕ) ∉ X := y.property
  simp only [hy, not_false_eq_true, and_true]

end OperationIsos

section InducedBridge

variable {V : Type*}

private lemma mem_pred_of_isDipath {G : Digraph V} {P : V → Prop}
    (hP : ∀ u w, G.Adj u w → P w) {s t : V} {p : List V} (hs : P s)
    (hp : G.IsDipath s t p) : ∀ x ∈ p, P x := by
  rcases hp with ⟨hnd, hhead, hlast, hchain⟩
  clear hnd hlast
  cases p with
  | nil => simp only [List.head?_nil, reduceCtorEq] at hhead
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    intro x hx
    induction rest generalizing a with
    | nil =>
      simp only [List.mem_singleton] at hx
      exact hx ▸ hs
    | cons b tail ih =>
      rw [List.isChain_cons_cons] at hchain
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hs
      · exact ih b hchain.right (hP a b hchain.left) hx'

private def inducedDigraph (G : Digraph V) (P : V → Prop) : Digraph {x : V // P x} where
  Adj a b := G.Adj a.1 b.1

private lemma isDipath_induced_map_iff {G : Digraph V} {P : V → Prop}
    {s t : {x : V // P x}} {p : List {x : V // P x}} :
    (inducedDigraph G P).IsDipath s t p ↔ G.IsDipath s.1 t.1 (p.map Subtype.val) := by
  simp only [Digraph.IsDipath, List.nodup_map_iff Subtype.val_injective, List.head?_map,
    List.getLast?_map, List.isChain_map, inducedDigraph]
  constructor
  · rintro ⟨hnd, hhead, hlast, hchain⟩
    exact ⟨hnd, by rw [hhead]; rfl, by rw [hlast]; rfl, hchain⟩
  · rintro ⟨hnd, hhead, hlast, hchain⟩
    refine ⟨hnd, ?_, ?_, hchain⟩
    · cases hp : p.head? with
      | none => simp only [hp, Option.map_none, reduceCtorEq] at hhead
      | some a =>
        simp only [hp, Option.map_some, Option.some.injEq] at hhead
        exact congrArg some (Subtype.ext hhead)
    · cases hp : p.getLast? with
      | none => simp only [hp, Option.map_none, reduceCtorEq] at hlast
      | some a =>
        simp only [hp, Option.map_some, Option.some.injEq] at hlast
        exact congrArg some (Subtype.ext hlast)

private lemma dropLast_map_val {P : V → Prop} :
    ∀ l : List {x : V // P x}, (l.map Subtype.val).dropLast = l.dropLast.map Subtype.val
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    simp only [List.map_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
    exact congrArg (a.1 :: ·) (dropLast_map_val (b :: l))

private lemma isTerminalPath_induced_map_iff {G : Digraph V} {P : V → Prop} [DecidablePred P]
    {T : Finset V} {v t : {x : V // P x}} {p : List {x : V // P x}} :
    IsTerminalPath (inducedDigraph G P) (T.subtype P) v t p ↔
      IsTerminalPath G T v.1 t.1 (p.map Subtype.val) := by
  simp only [IsTerminalPath, mem_subtype, isDipath_induced_map_iff, dropLast_map_val,
    List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

private lemma terminalConnectivity_induced_eq {G : Digraph V} {P : V → Prop} [DecidablePred P]
    {T : Finset V} (hP : ∀ u w, G.Adj u w → P w) (hT : ∀ t ∈ T, P t) (v : {x : V // P x}) :
    terminalConnectivity (inducedDigraph G P) (T.subtype P) v = terminalConnectivity G T v.1 := by
  unfold terminalConnectivity
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨Q, hQ⟩
    refine ⟨fun i => (Q i).map Subtype.val, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨t, ht⟩ := hQ.isTerminalPath i
      exact ⟨t.1, isTerminalPath_induced_map_iff.mp ht⟩
    · intro i j hij heq
      apply hQ.ends_ne hij
      simp only [List.getLast?_map] at heq
      cases hi : (Q i).getLast? <;> cases hj : (Q j).getLast? <;>
        simp only [hi, hj, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at heq
      · rfl
      · exact congrArg some (Subtype.ext heq)
    · intro i j hij x hxi hxj
      obtain ⟨a, hai, rfl⟩ := List.mem_map.mp hxi
      obtain ⟨b, hbj, hab⟩ := List.mem_map.mp hxj
      have heq : a = b := Subtype.ext hab.symm
      exact congrArg Subtype.val (hQ.eq_of_mem hij a hai (heq ▸ hbj))
  · rintro ⟨Q, hQ⟩
    have hall : ∀ i, ∀ x ∈ Q i, P x := fun i => by
      obtain ⟨t, _, hdp, _⟩ := hQ.isTerminalPath i
      exact mem_pred_of_isDipath hP v.2 hdp
    let Q' : Fin r → List {x : V // P x} :=
      fun i => (Q i).attach.map fun x => ⟨x.1, hall i x.1 x.2⟩
    have hmap : ∀ i, (Q' i).map Subtype.val = Q i := fun i => by
      simp only [Q', List.map_map]
      exact (List.attach_map_val (l := Q i) (f := id)).trans (List.map_id _)
    refine ⟨Q', ?_, ?_, ?_⟩
    · intro i
      obtain ⟨t, ht⟩ := hQ.isTerminalPath i
      refine ⟨⟨t, hT t ht.left⟩, isTerminalPath_induced_map_iff.mpr ?_⟩
      rwa [hmap i]
    · intro i j hij heq
      apply hQ.ends_ne hij
      rw [← hmap i, ← hmap j]
      simp only [List.getLast?_map, heq]
    · intro i j hij x hxi hxj
      have hxi' : x.1 ∈ Q i := hmap i ▸ List.mem_map_of_mem hxi
      have hxj' : x.1 ∈ Q j := hmap j ▸ List.mem_map_of_mem hxj
      exact Subtype.ext (hQ.eq_of_mem hij x.1 hxi' hxj')

private lemma liveTerminalSet_eq_subtype (adj : List (List ℕ)) (live ts : List ℕ) :
    liveTerminalSet adj live ts =
      (terminalSetOf adj.length ts).subtype (fun v : Fin adj.length => (v : ℕ) ∈ live) := by
  ext v
  simp only [liveTerminalSet, mem_filter, mem_univ, true_and, mem_subtype, terminalSetOf]

/-- Under `IsLiveAdj adj live` with all terminals live, `terminalConnectivity` in `liveGraph`
agrees with `terminalConnectivity` in `graphOf`. -/
theorem terminalConnectivity_liveGraph {adj : List (List ℕ)} {live ts : List ℕ}
    (hlive : IsLiveAdj adj live) (hts : ∀ t ∈ ts, t ∈ live)
    (v : {x : Fin adj.length // (x : ℕ) ∈ live}) :
    terminalConnectivity (liveGraph adj live) (liveTerminalSet adj live ts) v =
      terminalConnectivity (graphOf adj) (terminalSetOf adj.length ts) v.1 := by
  rw [liveTerminalSet_eq_subtype]
  exact terminalConnectivity_induced_eq
    (G := graphOf adj) (P := fun x : Fin adj.length => (x : ℕ) ∈ live)
    (fun _ _ hadj => hlive.mem_live_getD hadj)
    (fun t ht => hts t (mem_filter.mp ht).right) v

private lemma subtype_erase_eq {P : V → Prop} [DecidablePred P] [DecidableEq V]
    (T : Finset V) (t : {x : V // P x}) :
    (T.subtype P).erase t = (T.erase t.1).subtype P := by
  ext x
  simp only [mem_erase, mem_subtype, ne_eq, Subtype.ext_iff]

private lemma isEssential_induced_iff {G : Digraph V} {P : V → Prop} [DecidablePred P]
    [DecidableEq V] {T : Finset V} (hP : ∀ u w, G.Adj u w → P w) (hT : ∀ t ∈ T, P t)
    (t v : {x : V // P x}) :
    IsEssential (inducedDigraph G P) (T.subtype P) t v ↔ IsEssential G T t.1 v.1 := by
  have h1 := terminalConnectivity_induced_eq hP hT v
  have hrem : removeVertex (inducedDigraph G P) t = inducedDigraph (removeVertex G t.1) P := by
    ext a b
    simp only [removeVertex, inducedDigraph, ne_eq, Subtype.ext_iff]
  have h2 : terminalConnectivity (removeVertex (inducedDigraph G P) t)
      ((T.subtype P).erase t) v =
      terminalConnectivity (removeVertex G t.1) (T.erase t.1) v.1 := by
    rw [hrem, subtype_erase_eq]
    exact terminalConnectivity_induced_eq (G := removeVertex G t.1) (P := P)
      (fun _ _ hadj => hP _ _ hadj.left) (fun x hx => hT x (mem_of_mem_erase hx)) v
  constructor
  · intro h
    exact ⟨(mem_subtype.not).mp h.not_mem, mem_subtype.mp h.mem,
      by rw [← h1, ← h2]; exact h.connectivity_eq⟩
  · intro h
    exact ⟨(mem_subtype.not).mpr h.not_mem, mem_subtype.mpr h.mem,
      by rw [h1, h2]; exact h.connectivity_eq⟩

/-- Under `IsLiveAdj adj live` with all terminals live, `IsEssential` in `liveGraph` agrees with
`IsEssential` in `graphOf`. -/
theorem isEssential_liveGraph_iff {adj : List (List ℕ)} {live ts : List ℕ}
    (hlive : IsLiveAdj adj live) (hts : ∀ t ∈ ts, t ∈ live)
    (t v : {x : Fin adj.length // (x : ℕ) ∈ live}) :
    IsEssential (liveGraph adj live) (liveTerminalSet adj live ts) t v ↔
      IsEssential (graphOf adj) (terminalSetOf adj.length ts) t.1 v.1 := by
  rw [liveTerminalSet_eq_subtype]
  exact isEssential_induced_iff (G := graphOf adj) (P := fun x : Fin adj.length => (x : ℕ) ∈ live)
    (fun _ _ hadj => hlive.mem_live_getD hadj) (fun x hx => hts x (mem_filter.mp hx).right) t v

/-- Under `IsLiveAdj adj live` with all terminals live, `IsCritical` in `liveGraph` agrees with
`IsCritical` in `graphOf`. -/
theorem isCritical_liveGraph_iff {adj : List (List ℕ)} {live ts : List ℕ}
    (hlive : IsLiveAdj adj live) (hts : ∀ t ∈ ts, t ∈ live)
    (a b v t : {x : Fin adj.length // (x : ℕ) ∈ live}) :
    IsCritical (liveGraph adj live) (liveTerminalSet adj live ts) a b v t ↔
      IsCritical (graphOf adj) (terminalSetOf adj.length ts) a.1 b.1 v.1 t.1 := by
  have hdel : IsEssential (deleteEdge (liveGraph adj live) a b) (liveTerminalSet adj live ts) t v ↔
      IsEssential (deleteEdge (graphOf adj) a.1 b.1) (terminalSetOf adj.length ts) t.1 v.1 := by
    have hG : deleteEdge (liveGraph adj live) a b =
        inducedDigraph (deleteEdge (graphOf adj) a.1 b.1)
          (fun x : Fin adj.length => (x : ℕ) ∈ live) := by
      ext x y
      simp only [deleteEdge, liveGraph, inducedDigraph, Subtype.ext_iff]
    rw [hG, liveTerminalSet_eq_subtype]
    exact isEssential_induced_iff (G := deleteEdge (graphOf adj) a.1 b.1)
      (P := fun x : Fin adj.length => (x : ℕ) ∈ live)
      (fun _ _ hadj => hlive.mem_live_getD hadj.left)
      (fun x hx => hts x (mem_filter.mp hx).right) t v
  simp only [IsCritical, isEssential_liveGraph_iff hlive hts, hdel]

/-- Under `IsLiveAdj adj live`, `outDegree` in `liveGraph` agrees with `outDegree` in `graphOf`. -/
theorem outDegree_liveGraph {adj : List (List ℕ)} {live : List ℕ} (hlive : IsLiveAdj adj live)
    (v : {x : Fin adj.length // (x : ℕ) ∈ live}) :
    outDegree (liveGraph adj live) v = outDegree (graphOf adj) v.1 := by
  unfold outDegree
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext w
  simp only [Set.mem_image, Set.mem_ofPred_eq, liveGraph]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact hu
  · intro hw
    exact ⟨⟨w, hlive.mem_live_getD hw⟩, hw, rfl⟩

/-- Under `IsLiveAdj adj live` with all terminals live, a live vertex is a pre-terminal in
`liveGraph` iff it is a pre-terminal in `graphOf`. -/
theorem mem_preTerminals_liveGraph_iff {adj : List (List ℕ)} {live ts : List ℕ}
    (hlive : IsLiveAdj adj live)
    (v : {x : Fin adj.length // (x : ℕ) ∈ live}) :
    v ∈ preTerminals (liveGraph adj live) (liveTerminalSet adj live ts)
        (liveTerminalSet adj live ts) ↔
      v.1 ∈ preTerminals (graphOf adj) (terminalSetOf adj.length ts)
        (terminalSetOf adj.length ts) := by
  simp only [preTerminals, Set.mem_ofPred_eq, liveTerminalSet, terminalSetOf, mem_filter,
    mem_univ, true_and, liveGraph]
  constructor
  · rintro ⟨hv, t, ht, hadj⟩
    exact ⟨hv, t.1, ht, hadj⟩
  · rintro ⟨hv, t, ht, hadj⟩
    exact ⟨hv, ⟨t, hlive.mem_live_getD hadj⟩, ht, hadj⟩

end InducedBridge

end Papers.arxiv_2608_30945

end
