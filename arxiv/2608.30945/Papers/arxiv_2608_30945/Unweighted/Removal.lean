/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Statement.Relaxed
import Papers.arxiv_2608_30945.Cuts.Essential

/-!
# Removing a terminal (Lemmas 4.1 and 4.2)

Formalizes the terminal-removal results of Section 4.2 of the paper:

* `lemma_4_1`: essential terminals survive the removal of another terminal (on `removeVertex G t`
  with `T.erase t`), together with the equivalence between `removeVertex G t` and `deleteVertex G t`
  (`terminalConnectivity_deleteVertex`, `isEssential_deleteVertex_iff`, `lemma_4_1_deleteVertex`).
* `lemma_4_2`: removing a terminal `t` of capacity zero preserves the Flow-Essential Assignment
  Condition on `deleteVertex G t` with terminals `T.subtype (· ≠ t)` (`lemma_4_2_assignment`), and
  every valid partition of the reduced instance extends to the original instance by adding `{t}`
  (`lemma_4_2_partition`).
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

variable {V : Type*}

/-! ### Lemma 4.1: Essential terminals survive terminal removal -/

/-- A cut separating `v` from `T` in `G` also separates `v` from `T.erase t` in
`removeVertex G t`. -/
private theorem cut_separates_removeVertex [DecidableEq V] {G : Digraph V} {T : Finset V}
    {v t : V} {C : Cut V} (hC : C.Separates G T v) :
    C.Separates (removeVertex G t) (T.erase t) v :=
  ⟨hC.disjoint_LS, hC.disjoint_LR, hC.disjoint_SR, hC.cover, hC.mem_R,
    Finset.disjoint_left.mpr fun _ hxT hxR =>
      Finset.disjoint_left.mp hC.disjoint_T_R (Finset.mem_of_mem_erase hxT) hxR,
    fun x hxR y hyL hxy => hC.no_edge x hxR y hyL hxy.left⟩

/-- Moving a vertex `t ∈ S(C)` into `L(C)` gives a valid cut in `removeVertex G t` separating `v`
from `T.erase t` of size `|C| - 1`. -/
private theorem cut_removeVertex_of_mem_S [DecidableEq V] {G : Digraph V} {T : Finset V} {v t : V}
    {C : Cut V} (hC : C.Separates G T v) (htS : t ∈ C.S) :
    ∃ C' : Cut V, C'.Separates (removeVertex G t) (T.erase t) v ∧
      C'.S = C.S.erase t ∧ C'.size + 1 = C.size := by
  let C' : Cut V := ⟨insert t C.L, C.S.erase t, C.R⟩
  have htR : t ∉ C.R := Finset.disjoint_left.mp hC.disjoint_SR htS
  refine ⟨C', ⟨?_, ?_, ?_, ?_, hC.mem_R, ?_, ?_⟩, rfl, Finset.card_erase_add_one htS⟩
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

/-- **Lemma 4.1** (Section 4.2): let `t, t' ∈ T` be distinct terminals and `v ∉ T`. If `t'` is
essential for `v` in `G`, then `t'` remains essential for `v` in `G ∖ {t}`. -/
theorem lemma_4_1 [Finite V] [DecidableEq V] (G : Digraph V) (T : Finset V) {t t' v : V}
    (ht : t ∈ T) (hne : t ≠ t') (hess : IsEssential G T t' v) :
    IsEssential (removeVertex G t) (T.erase t) t' v := by
  have := Fintype.ofFinite V
  let C := tightestMinCut G T v
  have hCmin : C.IsMinCut G T v := tightestMinCut_isMinCut G T hess.not_mem
  have hCsize : C.size = terminalConnectivity G T v := hCmin.right
  have ht'S : t' ∈ C.S := (lemma_3_1 G T hess.not_mem hess.mem).mp hess
  have ht'mem : t' ∈ T.erase t := Finset.mem_erase.mpr ⟨hne.symm, hess.mem⟩
  by_cases htess : IsEssential G T t v
  · have htS : t ∈ C.S := (lemma_3_1 G T hess.not_mem ht).mp htess
    obtain ⟨C', hC'sep, hC'S, hC'size⟩ := cut_removeVertex_of_mem_S hCmin.left htS
    have hconn := htess.connectivity_eq
    have hC'min : C'.IsMinCut (removeVertex G t) (T.erase t) v := ⟨hC'sep, by omega⟩
    exact isEssential_of_mem_minCut_S ht'mem hC'min
      (hC'S ▸ Finset.mem_erase.mpr ⟨hne.symm, ht'S⟩)
  · have hvt : v ≠ t := fun h => hess.not_mem (h ▸ ht)
    have hle : terminalConnectivity (removeVertex G t) (T.erase t) v ≤
        terminalConnectivity G T v := terminalConnectivity_removeVertex_le G T hvt
    have hge : terminalConnectivity G T v ≤
        terminalConnectivity (removeVertex G t) (T.erase t) v + 1 :=
      terminalConnectivity_le_removeVertex_add_one G T hess.not_mem ht
    have hneq : terminalConnectivity (removeVertex G t) (T.erase t) v + 1 ≠
        terminalConnectivity G T v := fun h => htess ⟨hess.not_mem, ht, h⟩
    have hCmin' : C.IsMinCut (removeVertex G t) (T.erase t) v :=
      ⟨cut_separates_removeVertex hCmin.left, by omega⟩
    exact isEssential_of_mem_minCut_S ht'mem hCmin' ht'S

/-! ### Correspondence between `removeVertex G t` and `deleteVertex G t` -/

/-- No vertex of a directed path in `removeVertex G t` starting away from `t` equals `t`. -/
private theorem not_mem_of_isDipath_removeVertex {G : Digraph V} {t : V} :
    ∀ {p : List V} {a b : V}, (removeVertex G t).IsDipath a b p → a ≠ t → t ∉ p
  | [], _, _, hp, _ => by
    obtain ⟨_, hhead, _, _⟩ := hp
    cases hhead
  | [x], a, _, ⟨_, hhead, _, _⟩, hat => by
    have hxa : x = a := Option.some.inj hhead
    intro ht
    rw [List.mem_singleton] at ht
    exact hat (hxa.symm.trans ht.symm)
  | x :: y :: rest, a, b, ⟨hnd, _, hlast, hchain⟩, _ => by
    rw [List.isChain_cons_cons] at hchain
    have hxt : x ≠ t := hchain.left.right.left
    have hyt : y ≠ t := hchain.left.right.right
    have hlast' : (y :: rest).getLast? = some b := by
      simpa only [List.getLast?_cons_cons] using hlast
    have hrest : t ∉ y :: rest :=
      not_mem_of_isDipath_removeVertex ⟨(List.nodup_cons.mp hnd).right, rfl, hlast', hchain.right⟩
        hyt
    intro ht
    rw [List.mem_cons] at ht
    rcases ht with hEq | hmem
    · exact hxt hEq.symm
    · exact hrest hmem

/-- Map a terminal path in `deleteVertex G t` to one in `removeVertex G t`. -/
private theorem isTerminalPath_map_val [DecidableEq V] {G : Digraph V} {T : Finset V} {t : V}
    {v u : {y // y ≠ t}} {p : List {y // y ≠ t}}
    (hp : IsTerminalPath (deleteVertex G t) (T.subtype (· ≠ t)) v u p) :
    IsTerminalPath (removeVertex G t) (T.erase t) v.1 u.1 (p.map Subtype.val) := by
  refine ⟨Finset.mem_erase.mpr ⟨u.2, (Finset.mem_subtype.mp hp.mem_terminals)⟩,
    ⟨hp.nodup.map Subtype.val_injective, ?_, ?_, ?_⟩, ?_⟩
  · rw [List.head?_map, hp.head?_eq]; rfl
  · rw [List.getLast?_map, hp.getLast?_eq]; rfl
  · rw [List.isChain_map]
    exact hp.isChain.imp fun a b hab => ⟨hab, a.2, b.2⟩
  · intro x hx hxT
    rw [← List.map_dropLast, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hp.not_mem_terminals_dropLast y hy
      (Finset.mem_subtype.mpr (Finset.mem_of_mem_erase hxT))

/-- Lift a list of vertices avoiding `t` to a list of `{y // y ≠ t}`. -/
private def liftListAvoid (t : V) : ∀ (p : List V), (∀ x ∈ p, x ≠ t) → List {y // y ≠ t}
  | [], _ => []
  | x :: xs, h => ⟨x, h x List.mem_cons_self⟩ ::
      liftListAvoid t xs (fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem liftListAvoid_map_val {t : V} :
    ∀ (p : List V) (h : ∀ x ∈ p, x ≠ t), (liftListAvoid t p h).map Subtype.val = p
  | [], _ => rfl
  | x :: xs, h => by
    simp only [liftListAvoid, List.map_cons, liftListAvoid_map_val]

/-- Lift a terminal path in `removeVertex G t` starting at `v.1 ≠ t` to `deleteVertex G t`. -/
private theorem isTerminalPath_lift_deleteVertex [DecidableEq V] {G : Digraph V} {T : Finset V}
    {t : V} {v : {y // y ≠ t}} {u : V} {p : List V}
    (hp : IsTerminalPath (removeVertex G t) (T.erase t) v.1 u p) :
    ∃ (u' : {y // y ≠ t}) (q : List {y // y ≠ t}),
      q.map Subtype.val = p ∧
      IsTerminalPath (deleteVertex G t) (T.subtype (· ≠ t)) v u' q := by
  have hnot : t ∉ p := not_mem_of_isDipath_removeVertex hp.isDipath v.2
  have havoid : ∀ x ∈ p, x ≠ t := fun x hx hxt => hnot (hxt ▸ hx)
  let q := liftListAvoid t p havoid
  have hqmap : q.map Subtype.val = p := liftListAvoid_map_val p havoid
  have hu_ne : u ≠ t := (Finset.mem_erase.mp hp.mem_terminals).left
  let u' : {y // y ≠ t} := ⟨u, hu_ne⟩
  refine ⟨u', q, hqmap, Finset.mem_subtype.mpr (Finset.mem_of_mem_erase hp.mem_terminals),
    ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact List.Nodup.of_map Subtype.val (hqmap.symm ▸ hp.nodup)
  · have hhead : (q.map Subtype.val).head? = some v.1 := hqmap.symm ▸ hp.head?_eq
    rw [List.head?_map] at hhead
    rcases hq : q.head? with _ | x
    · rw [hq, Option.map_none] at hhead
      cases hhead
    · rw [hq, Option.map_some] at hhead
      exact congrArg some (Subtype.ext (Option.some.inj hhead))
  · have hlast : (q.map Subtype.val).getLast? = some u'.1 := hqmap.symm ▸ hp.getLast?_eq
    rw [List.getLast?_map] at hlast
    rcases hq : q.getLast? with _ | x
    · rw [hq, Option.map_none] at hlast
      cases hlast
    · rw [hq, Option.map_some] at hlast
      exact congrArg some (Subtype.ext (Option.some.inj hlast))
  · have hchain : (q.map Subtype.val).IsChain (removeVertex G t).Adj := hqmap.symm ▸ hp.isChain
    rw [List.isChain_map] at hchain
    exact hchain.imp fun _ _ h => h.left
  · intro x hx hxT
    have hxmem : x.1 ∈ p.dropLast := by
      rw [← hqmap, ← List.map_dropLast]
      exact List.mem_map_of_mem hx
    exact hp.not_mem_terminals_dropLast x.1 hxmem
      (Finset.mem_erase.mpr ⟨x.2, Finset.mem_subtype.mp hxT⟩)

/-- Terminal connectivity in `deleteVertex G t` with terminals `T.subtype (· ≠ t)` equals terminal
connectivity in `removeVertex G t` with terminals `T.erase t`. -/
theorem terminalConnectivity_deleteVertex [DecidableEq V] (G : Digraph V) (T : Finset V) (t : V)
    (v : {y // y ≠ t}) :
    terminalConnectivity (deleteVertex G t) (T.subtype (· ≠ t)) v =
      terminalConnectivity (removeVertex G t) (T.erase t) v.1 := by
  apply le_antisymm
  · obtain ⟨P, hP⟩ := exists_isDisjointTerminalPaths_terminalConnectivity
      (deleteVertex G t) (T.subtype (· ≠ t)) v
    refine IsDisjointTerminalPaths.le_terminalConnectivity (P := fun i => (P i).map Subtype.val)
      ⟨fun i => ?_, fun i j hij hlast => ?_, fun i j hij x hxi hxj => ?_⟩
    · obtain ⟨u, hu⟩ := hP.isTerminalPath i
      exact ⟨u.1, isTerminalPath_map_val hu⟩
    · rw [List.getLast?_map, List.getLast?_map] at hlast
      exact hP.ends_ne hij (Option.map_injective Subtype.val_injective hlast)
    · rw [List.mem_map] at hxi hxj
      obtain ⟨a, ha, rfl⟩ := hxi
      obtain ⟨b, hb, hba⟩ := hxj
      have hab : a = b := Subtype.ext hba.symm
      exact congrArg Subtype.val (hP.eq_of_mem hij a ha (hab ▸ hb))
  · obtain ⟨P, hP⟩ := exists_isDisjointTerminalPaths_terminalConnectivity
      (removeVertex G t) (T.erase t) v.1
    have hlift : ∀ i, ∃ (u' : {y // y ≠ t}) (q : List {y // y ≠ t}),
        q.map Subtype.val = P i ∧
        IsTerminalPath (deleteVertex G t) (T.subtype (· ≠ t)) v u' q := fun i => by
      obtain ⟨u, hu⟩ := hP.isTerminalPath i
      exact isTerminalPath_lift_deleteVertex hu
    choose u' Q hQmap hQ using hlift
    refine IsDisjointTerminalPaths.le_terminalConnectivity (P := Q)
      ⟨fun i => ⟨u' i, hQ i⟩, fun i j hij hlast => ?_, fun i j hij x hxi hxj => ?_⟩
    · apply hP.ends_ne hij
      rw [← hQmap i, ← hQmap j, List.getLast?_map, List.getLast?_map, hlast]
    · have hx1 : x.1 ∈ P i := hQmap i ▸ List.mem_map_of_mem hxi
      have hx2 : x.1 ∈ P j := hQmap j ▸ List.mem_map_of_mem hxj
      exact Subtype.ext (hP.eq_of_mem hij x.1 hx1 hx2)

/-- Essentiality in `deleteVertex G t` with terminals `T.subtype (· ≠ t)` is equivalent to
essentiality in `removeVertex G t` with terminals `T.erase t`. -/
theorem isEssential_deleteVertex_iff [DecidableEq V] (G : Digraph V) (T : Finset V) (t : V)
    (t' v : {y // y ≠ t}) :
    IsEssential (deleteVertex G t) (T.subtype (· ≠ t)) t' v ↔
      IsEssential (removeVertex G t) (T.erase t) t'.1 v.1 := by
  have hG : removeVertex (deleteVertex G t) t' = deleteVertex (removeVertex G t'.1) t := by
    ext a b
    simp only [removeVertex, deleteVertex, ne_eq, Subtype.ext_iff]
  have hG' : removeVertex (removeVertex G t'.1) t = removeVertex (removeVertex G t) t'.1 := by
    ext a b
    simp only [removeVertex]
    tauto
  have hT : (T.subtype (· ≠ t)).erase t' = (T.erase t'.1).subtype (· ≠ t) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_subtype, ne_eq, Subtype.ext_iff]
  have hT' : (T.erase t'.1).erase t = (T.erase t).erase t'.1 := Finset.erase_right_comm
  have hκ1 : terminalConnectivity (removeVertex (deleteVertex G t) t')
      ((T.subtype (· ≠ t)).erase t') v =
      terminalConnectivity (removeVertex (removeVertex G t) t'.1)
        ((T.erase t).erase t'.1) v.1 := by
    rw [hG, hT, terminalConnectivity_deleteVertex, hG', hT']
  have hκ2 := terminalConnectivity_deleteVertex G T t v
  constructor
  · intro h
    refine ⟨fun hv => h.not_mem (Finset.mem_subtype.mpr (Finset.mem_of_mem_erase hv)),
      Finset.mem_erase.mpr ⟨t'.2, Finset.mem_subtype.mp h.mem⟩, ?_⟩
    rw [← hκ1, ← hκ2]
    exact h.connectivity_eq
  · intro h
    refine ⟨fun hv => h.not_mem (Finset.mem_erase.mpr ⟨v.2, Finset.mem_subtype.mp hv⟩),
      Finset.mem_subtype.mpr (Finset.mem_of_mem_erase h.mem), ?_⟩
    rw [hκ1, hκ2]
    exact h.connectivity_eq

/-- Subtype form of Lemma 4.1 on `deleteVertex G t` with terminals `T.subtype (· ≠ t)`. -/
theorem lemma_4_1_deleteVertex [Finite V] [DecidableEq V] (G : Digraph V) (T : Finset V) {t : V}
    (ht : t ∈ T) {t' v : {y // y ≠ t}} (hess : IsEssential G T t'.1 v.1) :
    IsEssential (deleteVertex G t) (T.subtype (· ≠ t)) t' v :=
  (isEssential_deleteVertex_iff G T t t' v).mpr (lemma_4_1 G T ht t'.2.symm hess)

/-! ### Lemma 4.2: Removing a terminal with zero capacity -/

/-- Restrict an assignment `σ` to `{y // y ≠ t}`: maps `x` to `⟨σ x.1, _⟩` whenever `σ x.1 ≠ t`
(which holds on every non-terminal when `c t = 0`), falling back to `x` otherwise. -/
@[expose] def deleteVertexAssignment [DecidableEq V] (σ : V → V) (t : V) (x : {y // y ≠ t}) :
    {y // y ≠ t} :=
  if h : σ x.1 ≠ t then ⟨σ x.1, h⟩ else x

/-- Extend a partition `part'` of `deleteVertex G t` to `V` by putting `t` in its own part `{t}`
and keeping every other vertex in its part under `part'`. -/
@[expose] def extendPartitionBySingleton [DecidableEq V] (t : V)
    (part' : {y // y ≠ t} → {y // y ≠ t}) (x : V) : V :=
  if h : x = t then t else (part' ⟨x, h⟩).1

private theorem extendPartitionBySingleton_self [DecidableEq V] (t : V)
    (part' : {y // y ≠ t} → {y // y ≠ t}) : extendPartitionBySingleton t part' t = t := by
  simp only [extendPartitionBySingleton, ↓reduceDIte]

private theorem extendPartitionBySingleton_of_ne [DecidableEq V] (t : V)
    (part' : {y // y ≠ t} → {y // y ≠ t}) {x : V} (hx : x ≠ t) :
    extendPartitionBySingleton t part' x = (part' ⟨x, hx⟩).1 := by
  simp only [extendPartitionBySingleton, hx, ↓reduceDIte]

/-- When `c t = 0`, no non-terminal is assigned to `t`, so `deleteVertexAssignment σ t` agrees
with `σ` on every non-terminal. -/
theorem deleteVertexAssignment_val_of_not_mem [Fintype V] [DecidableEq V] {G : Digraph V}
    {T : Finset V} {c : V → ℕ} {σ : V → V} {t : V}
    (hassign : IsFlowEssentialAssignment G T c σ) (ht : t ∈ T) (hct : c t = 0)
    {v : {y // y ≠ t}} (hv : v.1 ∉ T) :
    (deleteVertexAssignment σ t v).1 = σ v.1 := by
  have hne : σ v.1 ≠ t := by
    intro heq
    have hmem : v.1 ∈ assignedTo T σ t := by
      simp only [assignedTo, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hv, heq⟩
    have hcard : (assignedTo T σ t).card = 0 := (hassign.right t ht).trans hct
    exact Finset.notMem_empty v.1 (Finset.card_eq_zero.mp hcard ▸ hmem)
  unfold deleteVertexAssignment
  split
  · rfl
  · exact absurd hne ‹_›

/-- **Lemma 4.2, part 1 (general assignment form)**: removing a zero-capacity terminal `t` preserves
the Flow-Essential Assignment Condition for any assignment `σ'` agreeing with `σ` on
non-terminals. -/
theorem lemma_4_2_assignment_of_eq [Fintype V] [DecidableEq V] {G : Digraph V} {T : Finset V}
    {c : V → ℕ} {σ : V → V} {t : V}
    (hassign : IsFlowEssentialAssignment G T c σ) (ht : t ∈ T)
    {σ' : {y // y ≠ t} → {y // y ≠ t}}
    (hσ' : ∀ v : {y // y ≠ t}, v.1 ∉ T → (σ' v).1 = σ v.1) :
    IsFlowEssentialAssignment (deleteVertex G t) (T.subtype (· ≠ t)) (fun x => c x.1) σ' := by
  refine ⟨fun v hv => ?_, fun u hu => ?_⟩
  · have hvT : v.1 ∉ T := fun h => hv (Finset.mem_subtype.mpr h)
    have hess : IsEssential G T (σ' v).1 v.1 := hσ' v hvT ▸ hassign.left v.1 hvT
    exact lemma_4_1_deleteVertex G T ht hess
  · have huT : u.1 ∈ T := Finset.mem_subtype.mp hu
    have hmap : (assignedTo (T.subtype (· ≠ t)) σ' u).map ⟨Subtype.val, Subtype.val_injective⟩ =
        assignedTo T σ u.1 := by
      ext x
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, assignedTo, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_subtype]
      constructor
      · rintro ⟨a, ⟨haT, haσ⟩, rfl⟩
        exact ⟨haT, (hσ' a haT).symm.trans (congrArg Subtype.val haσ)⟩
      · rintro ⟨hxT, hxσ⟩
        have hxt : x ≠ t := fun h => hxT (h ▸ ht)
        refine ⟨⟨x, hxt⟩, ⟨hxT, Subtype.ext ?_⟩, rfl⟩
        exact (hσ' ⟨x, hxt⟩ hxT).trans hxσ
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap]
    exact hassign.right u.1 huT

/-- **Lemma 4.2, part 1**: removing a terminal `t` of capacity zero preserves the Flow-Essential
Assignment Condition on `deleteVertex G t` with terminals `T.subtype (· ≠ t)`. -/
theorem lemma_4_2_assignment [Fintype V] [DecidableEq V] {G : Digraph V} {T : Finset V}
    {c : V → ℕ} {σ : V → V} {t : V}
    (hassign : IsFlowEssentialAssignment G T c σ) (ht : t ∈ T) (hct : c t = 0) :
    IsFlowEssentialAssignment (deleteVertex G t) (T.subtype (· ≠ t)) (fun x => c x.1)
      (deleteVertexAssignment σ t) :=
  lemma_4_2_assignment_of_eq hassign ht fun _ hv =>
    deleteVertexAssignment_val_of_not_mem hassign ht hct hv

/-- Each part of `extendPartitionBySingleton t part'` is connected to its terminal in `G`. -/
private theorem extendPartitionBySingleton_connected [DecidableEq V] {G : Digraph V} {T : Finset V}
    {t : V} {part' : {y // y ≠ t} → {y // y ≠ t}}
    (hpart : IsConnectedPartition (deleteVertex G t) (T.subtype (· ≠ t)) part')
    {u : V} (hu : u ∈ T) :
    IsConnectedTo G {v | extendPartitionBySingleton t part' v = u} u := by
  intro x hx
  by_cases hut : u = t
  · subst hut
    have hxt : x = u := by
      by_contra hne
      rw [Set.mem_ofPred_eq, extendPartitionBySingleton_of_ne _ _ hne] at hx
      exact (part' ⟨x, hne⟩).2 hx
    subst hxt
    refine ⟨[x], ⟨List.nodup_singleton x, rfl, rfl, List.isChain_singleton x⟩, fun y hy => ?_⟩
    rw [List.mem_singleton] at hy
    exact hy ▸ hx
  · have hxt : x ≠ t := by
      intro h
      rw [Set.mem_ofPred_eq, h, extendPartitionBySingleton_self] at hx
      exact hut hx.symm
    have hx' : part' ⟨x, hxt⟩ = ⟨u, hut⟩ := by
      apply Subtype.ext
      simpa only [Set.mem_ofPred_eq, extendPartitionBySingleton_of_ne _ _ hxt] using hx
    obtain ⟨p', hp'dipath, hp'in⟩ :=
      hpart.connected ⟨u, hut⟩ (Finset.mem_subtype.mpr hu) ⟨x, hxt⟩ hx'
    refine ⟨p'.map Subtype.val, ⟨hp'dipath.left.map Subtype.val_injective, ?_, ?_, ?_⟩,
      fun y hy => ?_⟩
    · rw [List.head?_map, hp'dipath.right.left]; rfl
    · rw [List.getLast?_map, hp'dipath.right.right.left]; rfl
    · rw [List.isChain_map]
      exact hp'dipath.right.right.right
    · rw [List.mem_map] at hy
      obtain ⟨a, ha, rfl⟩ := hy
      rw [Set.mem_ofPred_eq, extendPartitionBySingleton_of_ne _ _ a.2]
      exact congrArg Subtype.val (hp'in a ha)

/-- Each part of `extendPartitionBySingleton t part'` has size `c u + 1`. -/
private theorem extendPartitionBySingleton_card_partOf [Fintype V] [DecidableEq V] {G : Digraph V}
    {T : Finset V} {c : V → ℕ} {t : V} (hct : c t = 0)
    {part' : {y // y ≠ t} → {y // y ≠ t}}
    (hpart : IsGLPartition (deleteVertex G t) (T.subtype (· ≠ t)) (fun x => c x.1) part')
    {u : V} (hu : u ∈ T) :
    (partOf (extendPartitionBySingleton t part') u).card = c u + 1 := by
  by_cases hut : u = t
  · subst hut
    have hpart_eq : partOf (extendPartitionBySingleton u part') u = {u} := by
      ext x
      simp only [partOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hxu : x = u
      · rw [hxu, extendPartitionBySingleton_self]
      · rw [extendPartitionBySingleton_of_ne _ _ hxu]
        exact ⟨fun h => absurd h (part' ⟨x, hxu⟩).2, fun h => absurd h hxu⟩
    rw [hpart_eq, Finset.card_singleton, hct]
  · have hmap : (partOf part' ⟨u, hut⟩).map ⟨Subtype.val, Subtype.val_injective⟩ =
        partOf (extendPartitionBySingleton t part') u := by
      ext x
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, partOf, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ha, rfl⟩
        rw [extendPartitionBySingleton_of_ne _ _ a.2]
        exact congrArg Subtype.val ha
      · intro hx
        have hxt : x ≠ t := by
          intro h
          rw [h, extendPartitionBySingleton_self] at hx
          exact hut hx.symm
        refine ⟨⟨x, hxt⟩, Subtype.ext ?_, rfl⟩
        simpa only [extendPartitionBySingleton_of_ne _ _ hxt] using hx
    rw [← hmap, Finset.card_map]
    exact hpart.card_partOf ⟨u, hut⟩ (Finset.mem_subtype.mpr hu)

/-- **Lemma 4.2, part 2**: any valid partition of `(deleteVertex G t, T.subtype (· ≠ t), c)`
extends to a valid partition of `(G, T, c)` by setting `V_t = {t}`. -/
theorem lemma_4_2_partition [Fintype V] [DecidableEq V] {G : Digraph V} {T : Finset V}
    {c : V → ℕ} {t : V} (ht : t ∈ T) (hct : c t = 0)
    {part' : {y // y ≠ t} → {y // y ≠ t}}
    (hpart : IsGLPartition (deleteVertex G t) (T.subtype (· ≠ t)) (fun x => c x.1) part') :
    IsGLPartition G T c (extendPartitionBySingleton t part') := by
  refine ⟨⟨fun v => ?_, fun u hu => ?_, fun _ hu =>
    extendPartitionBySingleton_connected hpart.isConnectedPartition hu⟩,
    fun _ hu => extendPartitionBySingleton_card_partOf hct hpart hu⟩
  · by_cases hvt : v = t
    · rw [hvt, extendPartitionBySingleton_self]; exact ht
    · rw [extendPartitionBySingleton_of_ne _ _ hvt]
      exact Finset.mem_subtype.mp (hpart.isConnectedPartition.mem ⟨v, hvt⟩)
  · by_cases hut : u = t
    · rw [hut, extendPartitionBySingleton_self]
    · rw [extendPartitionBySingleton_of_ne _ _ hut]
      exact congrArg Subtype.val
        (hpart.isConnectedPartition.self ⟨u, hut⟩ (Finset.mem_subtype.mpr hu))

/-- **Lemma 4.2** (Removing a terminal with zero capacity, Section 4.2): if `(G, T, c, σ)`
satisfies the Flow-Essential Assignment Condition and `c t = 0` for `t ∈ T`, then removing `t`
preserves the Flow-Essential Assignment Condition on `deleteVertex G t` with terminals
`T.subtype (· ≠ t)`, and any valid partition of the reduced instance extends to `(G, T, c)` by
adding `{t}`. -/
theorem lemma_4_2 [Fintype V] [DecidableEq V] {G : Digraph V} {T : Finset V} {c : V → ℕ}
    {σ : V → V} {t : V}
    (hassign : IsFlowEssentialAssignment G T c σ) (ht : t ∈ T) (hct : c t = 0) :
    IsFlowEssentialAssignment (deleteVertex G t) (T.subtype (· ≠ t)) (fun x => c x.1)
      (deleteVertexAssignment σ t) ∧
    ∀ part' : {y // y ≠ t} → {y // y ≠ t},
      IsGLPartition (deleteVertex G t) (T.subtype (· ≠ t)) (fun x => c x.1) part' →
        IsGLPartition G T c (extendPartitionBySingleton t part') :=
  ⟨lemma_4_2_assignment hassign ht hct, fun _ hpart => lemma_4_2_partition ht hct hpart⟩

end Papers.arxiv_2608_30945

end
