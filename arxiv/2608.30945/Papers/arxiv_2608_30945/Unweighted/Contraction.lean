/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Basic.Graph
public import Papers.arxiv_2608_30945.Statement.Relaxed
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Chain
import Mathlib.Data.Set.Card
import Papers.arxiv_2608_30945.Cuts.Basic
import Papers.arxiv_2608_30945.Unweighted.PathFamily

/-!
# Contraction of a pre-terminal of out-degree one (Lemmas 4.3 and 4.4)

Formalization of Lemmas 4.3 and 4.4 of Section 4.2 of arXiv:2608.30945v1:

* `isEssential_iff_eq_of_outDegree_one`: a pre-terminal `p ∈ PT(G, T)` of out-degree `1` with
  edge `(p, t)` has `t` as its unique essential terminal.
* `lemma_4_3`: contracting `p` into `t` preserves the essentiality of every terminal `t' ∈ T`
  for every non-terminal `v ≠ p`, proved by transporting vertex-disjoint terminal-path families
  between `G` and `contract G p t` while preserving their terminal endpoints.
* `lemma_4_4`: under the Flow-Essential Assignment Condition, contracting `p` into `t` and
  decrementing `c_t` by one preserves the condition via the restricted assignment
  `restrictAssignment σ p`, and any valid partition of the contracted instance extends to `G`
  by placing `p` in the part of `t` (`extendPartition p t part'`).

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

variable {V : Type*}

/-! ### Pre-terminals of out-degree one -/

/-- If `outDegree G p = 1` and `G.Adj p t`, then `t` is the unique out-neighbour of `p`. -/
theorem adj_iff_eq_of_outDegree_one {G : Digraph V} {p t : V}
    (hpt : G.Adj p t) (hd : outDegree G p = 1) (w : V) :
    G.Adj p w ↔ w = t := by
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hd
  have hta : t = a := by
    have ht_mem : t ∈ ({w | G.Adj p w} : Set V) := hpt
    rw [ha, Set.mem_singleton_iff] at ht_mem
    exact ht_mem
  subst hta
  have hw : w ∈ ({w | G.Adj p w} : Set V) ↔ w ∈ ({t} : Set V) := by rw [ha]
  simpa only [Set.mem_ofPred_eq, Set.mem_singleton_iff] using hw

/-- If `p ∈ PT(G, T)` has `outDegree G p = 1` and `G.Adj p t`, then `t ∈ T`. -/
theorem mem_terminals_of_preTerminal_outDegree_one {G : Digraph V} {T : Finset V} {p t : V}
    (hp : p ∈ preTerminals G T T) (hpt : G.Adj p t) (hd : outDegree G p = 1) :
    t ∈ T := by
  obtain ⟨_, t₀, ht₀, hpt₀⟩ := hp
  exact (adj_iff_eq_of_outDegree_one hpt hd t₀).mp hpt₀ ▸ ht₀

/-- Every terminal path starting at a pre-terminal `p` of out-degree one with edge `(p, t)`
ends at `t`. -/
private theorem end_eq_of_outDegree_one {G : Digraph V} {T : Finset V} {p t u : V} {path : List V}
    (hp : p ∈ preTerminals G T T) (hpt : G.Adj p t) (hd : outDegree G p = 1)
    (hpath : IsTerminalPath G T p u path) :
    u = t := by
  have hpT : p ∉ T := hp.left
  have htT : t ∈ T := mem_terminals_of_preTerminal_outDegree_one hp hpt hd
  obtain ⟨huT, ⟨_, hhead, hlast, hchain⟩, havoid⟩ := hpath
  cases path with
  | nil => simp only [List.head?_nil] at hhead; cases hhead
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    rw [hhead] at hlast hchain havoid
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      exact absurd (hlast ▸ huT) hpT
    | cons b tail =>
      rw [List.isChain_cons_cons] at hchain
      have hbt : b = t := (adj_iff_eq_of_outDegree_one hpt hd b).mp hchain.left
      rw [hbt] at hlast havoid
      cases tail with
      | nil =>
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
        exact hlast.symm
      | cons c cs =>
        have hmem : t ∈ (p :: t :: c :: cs).dropLast := by
          simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.mem_cons, true_or,
            or_true]
        exact absurd htT (havoid t hmem)

/-- A pre-terminal `p ∈ PT(G, T)` of out-degree one has terminal connectivity `1`. -/
theorem terminalConnectivity_eq_one_of_outDegree_one {G : Digraph V} {T : Finset V} {p t : V}
    (hp : p ∈ preTerminals G T T) (hpt : G.Adj p t) (hd : outDegree G p = 1) :
    terminalConnectivity G T p = 1 := by
  have htT : t ∈ T := mem_terminals_of_preTerminal_outDegree_one hp hpt hd
  apply le_antisymm
  · obtain ⟨P, hP⟩ := exists_isDisjointTerminalPaths_terminalConnectivity G T p
    by_contra hgt
    let i0 : Fin (terminalConnectivity G T p) := ⟨0, by omega⟩
    let i1 : Fin (terminalConnectivity G T p) := ⟨1, by omega⟩
    have hne : i0 ≠ i1 := fun heq => by
      have h01 : (0 : ℕ) = 1 := congrArg Fin.val heq
      omega
    obtain ⟨u0, hu0⟩ := hP.isTerminalPath i0
    obtain ⟨u1, hu1⟩ := hP.isTerminalPath i1
    have h0 : (P i0).getLast? = some t := end_eq_of_outDegree_one hp hpt hd hu0 ▸ hu0.getLast?_eq
    have h1 : (P i1).getLast? = some t := end_eq_of_outDegree_one hp hpt hd hu1 ▸ hu1.getLast?_eq
    exact hP.ends_ne hne (h0.trans h1.symm)
  · let P : Fin 1 → List V := fun _ => [p, t]
    exact IsDisjointTerminalPaths.le_terminalConnectivity (P := P)
      ⟨fun _ => ⟨t, isTerminalPath_pair hp.left htT hpt⟩,
        fun i j hij => absurd (Subsingleton.elim i j) hij,
        fun i j hij => absurd (Subsingleton.elim i j) hij⟩

/-- For a pre-terminal `p ∈ PT(G, T)` of out-degree one with edge `(p, t)`, `t` is the unique
terminal essential for `p`. -/
theorem isEssential_iff_eq_of_outDegree_one [DecidableEq V] {G : Digraph V} {T : Finset V}
    {p t t' : V} (hp : p ∈ preTerminals G T T) (hpt : G.Adj p t) (hd : outDegree G p = 1) :
    IsEssential G T t' p ↔ t' = t := by
  have htT : t ∈ T := mem_terminals_of_preTerminal_outDegree_one hp hpt hd
  have hκ : terminalConnectivity G T p = 1 :=
    terminalConnectivity_eq_one_of_outDegree_one hp hpt hd
  constructor
  · intro hess
    by_contra hne
    have hpair : IsTerminalPath (removeVertex G t') (T.erase t') p t [p, t] :=
      (isTerminalPath_removeVertex_iff hess.mem).mpr
        ⟨isTerminalPath_pair hp.left htT hpt, Ne.symm hne⟩
    let P : Fin 1 → List V := fun _ => [p, t]
    have hle : 1 ≤ terminalConnectivity (removeVertex G t') (T.erase t') p :=
      IsDisjointTerminalPaths.le_terminalConnectivity (P := P)
        ⟨fun _ => ⟨t, hpair⟩,
          fun i j hij => absurd (Subsingleton.elim i j) hij,
          fun i j hij => absurd (Subsingleton.elim i j) hij⟩
    have heq := hess.connectivity_eq
    omega
  · intro hEq
    rw [hEq]
    refine ⟨hp.left, htT, ?_⟩
    rw [hκ]
    suffices h0 : terminalConnectivity (removeVertex G t) (T.erase t) p = 0 by omega
    obtain ⟨P, hP⟩ :=
      exists_isDisjointTerminalPaths_terminalConnectivity (removeVertex G t) (T.erase t) p
    by_contra hpos
    let i0 : Fin (terminalConnectivity (removeVertex G t) (T.erase t) p) := ⟨0, by omega⟩
    obtain ⟨u, hu⟩ := hP.isTerminalPath i0
    obtain ⟨huG, hu_ne⟩ := (isTerminalPath_removeVertex_iff htT).mp hu
    exact hu_ne (end_eq_of_outDegree_one hp hpt hd huG)

/-! ### Transporting paths across a contraction -/

/-- Lift a vertex list avoiding `p` to `{y // y ≠ p}`. -/
private def liftList {p : V} (l : List V) (hl : ∀ x ∈ l, x ≠ p) : List {y // y ≠ p} :=
  l.pmap (fun x hx => ⟨x, hx⟩) hl

private theorem liftList_map_val {p : V} (l : List V) (hl : ∀ x ∈ l, x ≠ p) :
    (liftList l hl).map Subtype.val = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [liftList, List.pmap_cons, List.map_cons]
    exact congrArg (a :: ·) (ih fun x hx => hl x (List.mem_cons_of_mem a hx))

private theorem mem_liftList_iff {p : V} {l : List V} {hl : ∀ x ∈ l, x ≠ p}
    {x : {y // y ≠ p}} :
    x ∈ liftList l hl ↔ x.1 ∈ l := by
  simp only [liftList, List.mem_pmap]
  exact ⟨fun ⟨_, ha, hax⟩ => hax ▸ ha, fun hx => ⟨x.1, hx, Subtype.ext rfl⟩⟩

private theorem liftList_nodup {p : V} {l : List V} {hl : ∀ x ∈ l, x ≠ p} (hnd : l.Nodup) :
    (liftList l hl).Nodup :=
  List.Nodup.of_map Subtype.val (by rw [liftList_map_val]; exact hnd)

private theorem liftList_head? {p : V} {l : List V} {hl : ∀ x ∈ l, x ≠ p} {v : {y // y ≠ p}}
    (hh : l.head? = some v.1) :
    (liftList l hl).head? = some v := by
  cases l with
  | nil => simp only [List.head?_nil] at hh; cases hh
  | cons a as =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    simp only [liftList, List.pmap_cons, List.head?_cons, Option.some.injEq]
    exact Subtype.ext hh

private theorem liftList_getLast? {p : V} {l : List V} {hl : ∀ x ∈ l, x ≠ p} {u : {y // y ≠ p}}
    (hlst : l.getLast? = some u.1) :
    (liftList l hl).getLast? = some u := by
  have h1 : (liftList l hl).getLast?.map Subtype.val = some u.1 := by
    rw [← List.getLast?_map, liftList_map_val]; exact hlst
  cases h : (liftList l hl).getLast? with
  | none => rw [h] at h1; cases h1
  | some w =>
    rw [h, Option.map_some, Option.some.injEq] at h1
    exact congrArg some (Subtype.ext h1)

private theorem liftList_dropLast {p : V} {l : List V} {hl : ∀ x ∈ l, x ≠ p}
    {x : {y // y ≠ p}} (hx : x ∈ (liftList l hl).dropLast) :
    x.1 ∈ l.dropLast := by
  have hmap : ((liftList l hl).dropLast).map Subtype.val = l.dropLast := by
    rw [List.map_dropLast, liftList_map_val]
  rw [← hmap]
  exact List.mem_map_of_mem hx

private theorem liftList_isChain {p : V} {R : V → V → Prop}
    {S : {y // y ≠ p} → {y // y ≠ p} → Prop} {l : List V} {hl : ∀ x ∈ l, x ≠ p}
    (himp : ∀ a b (ha : a ≠ p) (hb : b ≠ p), R a b → S ⟨a, ha⟩ ⟨b, hb⟩)
    (hchain : l.IsChain R) :
    (liftList l hl).IsChain S :=
  List.isChain_pmap_of_isChain (S := S) (f := fun x hx => (⟨x, hx⟩ : {y // y ≠ p}))
    (fun a b ha hb h => himp a b ha hb h) hchain hl

/-- If a terminal path in `G` from `v ≠ p` visits a pre-terminal `p` of out-degree one with edge
`(p, t)`, then `path` ends with `[p, t]` and its endpoint is `t`. -/
private theorem split_at_preTerminal {G : Digraph V} {T : Finset V} {p t u : V}
    {v : {y // y ≠ p}} {path : List V}
    (hp : p ∈ preTerminals G T T) (hpt : G.Adj p t) (hd : outDegree G p = 1)
    (hpath : IsTerminalPath G T v.1 u path) (hmem : p ∈ path) :
    u = t ∧ ∃ l₁ : List V, l₁ ≠ [] ∧ path = l₁ ++ [p, t] := by
  have hpT : p ∉ T := hp.left
  have htT : t ∈ T := mem_terminals_of_preTerminal_outDegree_one hp hpt hd
  obtain ⟨huT, ⟨_, hhead, hlast, hchain⟩, havoid⟩ := hpath
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hmem
  have hl₁_ne : l₁ ≠ [] := by
    rintro rfl
    simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hhead
    exact v.2 hhead.symm
  cases l₂ with
  | nil =>
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil p [])] at hlast
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    exact absurd (hlast ▸ huT) hpT
  | cons b l₃ =>
    have hsuf : (p :: b :: l₃).IsChain G.Adj := hchain.right_of_append
    rw [List.isChain_cons_cons] at hsuf
    have hbt : b = t := (adj_iff_eq_of_outDegree_one hpt hd b).mp hsuf.left
    rw [hbt] at hlast havoid ⊢
    cases l₃ with
    | nil =>
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil p [t])] at hlast
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
      exact ⟨hlast.symm, l₁, hl₁_ne, rfl⟩
    | cons c cs =>
      have ht_dl : t ∈ (l₁ ++ p :: t :: c :: cs).dropLast := by
        rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil p _)]
        simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.mem_append,
          List.mem_cons, true_or, or_true]
      exact absurd htT (havoid t ht_dl)

/-- Chain property for `l₁ ++ [t]` in `contract G p t` obtained from `l₁ ++ [p, t]` in `G`. -/
private theorem isChain_contract_of_split {G : Digraph V} {p t : V} {l₁ : List V}
    (hl₁_ne : l₁ ≠ []) (hchain : (l₁ ++ [p, t]).IsChain G.Adj)
    (havoid_p : ∀ x ∈ l₁ ++ [t], x ≠ p) :
    (liftList (l₁ ++ [t]) havoid_p).IsChain (contract G p t).Adj := by
  have hadj_ap : G.Adj (l₁.getLast hl₁_ne) p :=
    hchain.rel_getLast_head_of_append hl₁_ne (List.cons_ne_nil p [t])
  have hchain_raw : (l₁ ++ [t]).IsChain (fun a b => G.Adj a b ∨ (b = t ∧ G.Adj a p)) := by
    refine List.IsChain.append (hchain.left_of_append.imp fun _ _ h => Or.inl h)
      (List.isChain_singleton t) ?_
    intro x hx y hy
    rw [List.getLast?_eq_some_getLast hl₁_ne, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    rw [← hx, ← hy]
    exact Or.inr ⟨rfl, hadj_ap⟩
  exact liftList_isChain (fun _ _ _ _ h => h) hchain_raw

/-- Contracting a terminal path that visits `p` removes `p` and uses the contracted edge into
`t`. -/
private theorem contract_terminalPath_of_mem [DecidableEq V] {G : Digraph V} {T : Finset V}
    {p t u : V} {v : {y // y ≠ p}} {path : List V}
    (hp : p ∈ preTerminals G T T) (hpt : G.Adj p t) (hd : outDegree G p = 1)
    (hpath : IsTerminalPath G T v.1 u path) (hmem : p ∈ path) :
    ∃ (hu_ne : u ≠ p) (q : List {y // y ≠ p}),
      IsTerminalPath (contract G p t) (T.subtype (· ≠ p)) v ⟨u, hu_ne⟩ q ∧
      ∀ x ∈ q, x.1 ∈ path := by
  have hu_ne : u ≠ p := fun heq => hp.left (heq ▸ hpath.left)
  obtain ⟨hut, l₁, hl₁_ne, rfl⟩ := split_at_preTerminal hp hpt hd hpath hmem
  rw [hut] at hpath hu_ne ⊢
  obtain ⟨htT, ⟨hnodup, hhead, _, hchain⟩, havoid⟩ := hpath
  have hp_not_l₁ : p ∉ l₁ := by
    rw [List.nodup_append] at hnodup
    obtain ⟨_, _, hdisj⟩ := hnodup
    exact fun hp1 => hdisj p hp1 p List.mem_cons_self rfl
  have havoid_p : ∀ x ∈ l₁ ++ [t], x ≠ p := by
    intro x hx hxp
    rw [hxp, List.mem_append, List.mem_singleton] at hx
    exact hx.elim hp_not_l₁ (fun h2 => hu_ne h2.symm)
  refine ⟨hu_ne, liftList (l₁ ++ [t]) havoid_p,
    ⟨Finset.mem_subtype.mpr htT, ⟨?_, ?_, ?_, isChain_contract_of_split hl₁_ne hchain havoid_p⟩,
      ?_⟩, ?_⟩
  · exact liftList_nodup
      (hnodup.sublist (List.Sublist.append (List.Sublist.refl l₁) (List.sublist_cons_self p [t])))
  · exact liftList_head? (by rw [List.head?_append_of_ne_nil _ hl₁_ne] at hhead ⊢; exact hhead)
  · exact liftList_getLast? (by
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil t []), List.getLast?_singleton])
  · intro x hx hxT
    have hx1 : x.1 ∈ (l₁ ++ [t]).dropLast := liftList_dropLast hx
    rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil t []), List.dropLast_singleton,
      List.append_nil] at hx1
    have hx_dl : x.1 ∈ (l₁ ++ [p, t]).dropLast := by
      rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil p [t])]
      exact List.mem_append_left _ hx1
    exact havoid x.1 hx_dl (Finset.mem_subtype.mp hxT)
  · intro x hx
    have hx1 : x.1 ∈ l₁ ++ [t] := mem_liftList_iff.mp hx
    rw [List.mem_append, List.mem_singleton] at hx1
    rw [List.mem_append, List.mem_cons, List.mem_singleton]
    exact hx1.elim Or.inl (fun h2 => Or.inr (Or.inr h2))

/-- Contract a single terminal path `path` from `v.1` to `u` in `G` to a terminal path in
`contract G p t` with the same endpoint `u` and vertex set contained in `path`. -/
private theorem contract_terminalPath [DecidableEq V] {G : Digraph V} {T : Finset V} {p t u : V}
    {v : {y // y ≠ p}} {path : List V}
    (hp : p ∈ preTerminals G T T) (hpt : G.Adj p t) (hd : outDegree G p = 1)
    (hpath : IsTerminalPath G T v.1 u path) :
    ∃ (hu_ne : u ≠ p) (q : List {y // y ≠ p}),
      IsTerminalPath (contract G p t) (T.subtype (· ≠ p)) v ⟨u, hu_ne⟩ q ∧
      ∀ x ∈ q, x.1 ∈ path := by
  by_cases hmem : p ∈ path
  · exact contract_terminalPath_of_mem hp hpt hd hpath hmem
  · have hu_ne : u ≠ p := fun heq => hp.left (heq ▸ hpath.left)
    obtain ⟨huT, ⟨hnodup, hhead, hlast, hchain⟩, havoid⟩ := hpath
    have havoid_p : ∀ x ∈ path, x ≠ p := fun x hx hxp => hmem (hxp ▸ hx)
    refine ⟨hu_ne, liftList path havoid_p, ⟨Finset.mem_subtype.mpr huT,
      ⟨liftList_nodup hnodup, liftList_head? hhead, liftList_getLast? hlast,
        liftList_isChain (fun _ _ _ _ h => Or.inl h) hchain⟩, ?_⟩, ?_⟩
    · intro x hx hxT
      exact havoid x.1 (liftList_dropLast hx) (Finset.mem_subtype.mp hxT)
    · intro x hx
      exact mem_liftList_iff.mp hx

/-- Helper for `expand_dipath_contract`: expanding a contracted final edge `(z, t)` via `[p, t]`
yields a dipath in `G`. -/
private theorem isDipath_expand_via_p {G : Digraph V} {p t : V} {a : {y // y ≠ p}}
    {q : List {y // y ≠ p}} (hpt : G.Adj p t) (hne_pt : p ≠ t)
    (hnd_map : (q.map Subtype.val).Nodup) (hdl : q.dropLast ≠ [])
    (havoid_t : ∀ x ∈ q.dropLast, x.1 ≠ t)
    (hdl_chain : (q.dropLast.map Subtype.val).IsChain G.Adj)
    (hhead_dl : (q.dropLast.map Subtype.val).head? = some a.1)
    (hadj_p : G.Adj (q.dropLast.getLast hdl).1 p) :
    G.IsDipath a.1 t (q.dropLast.map Subtype.val ++ [p, t]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hnd_map.sublist ((List.dropLast_sublist q).map Subtype.val), ?_, ?_⟩
    · rw [List.nodup_cons, List.mem_singleton]
      exact ⟨hne_pt, List.nodup_singleton t⟩
    · intro x hx y hy hxy
      rw [hxy] at hx
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
      rw [List.mem_cons, List.mem_singleton] at hy
      exact hy.elim z.2 (havoid_t z hz)
  · rw [List.head?_append_of_ne_nil _ (mt List.map_eq_nil_iff.mp hdl)]
    exact hhead_dl
  · simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil p [t]),
      List.getLast?_cons_cons, List.getLast?_singleton]
  · refine List.IsChain.append hdl_chain (List.isChain_pair.mpr hpt) ?_
    intro x hx y hy
    rw [List.getLast?_map, List.getLast?_eq_some_getLast hdl, Option.map_some,
      Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    rw [← hx, ← hy]; exact hadj_p

/-- Expanding a dipath `q` in `contract G p t` whose `dropLast` avoids `t`: either `q.map val`
is already a dipath in `G`, or `q` ends at `t` and replacing the last edge by `[p, t]` yields a
dipath in `G`. -/
theorem expand_dipath_contract {G : Digraph V} {p t : V} {a b : {y // y ≠ p}}
    {q : List {y // y ≠ p}} (hpt : G.Adj p t) (hne_pt : p ≠ t)
    (hq : (contract G p t).IsDipath a b q) (havoid_t : ∀ x ∈ q.dropLast, x.1 ≠ t) :
    G.IsDipath a.1 b.1 (q.map Subtype.val) ∨
      (b.1 = t ∧ G.IsDipath a.1 t (q.dropLast.map Subtype.val ++ [p, t])) := by
  obtain ⟨hnodup, hhead, hlast, hchain⟩ := hq
  have hne : q ≠ [] := ne_nil_of_head?_eq_some hhead
  have hnd_map : (q.map Subtype.val).Nodup := hnodup.map Subtype.val_injective
  by_cases hdl : q.dropLast = []
  · left
    have hq_eq : q = [b] := by
      have h1 := List.dropLast_append_getLast hne
      rw [hdl, List.nil_append, (List.getLast_eq_iff_getLast?_eq_some hne).mpr hlast] at h1
      exact h1.symm
    rw [hq_eq] at hhead ⊢
    simp only [List.head?_singleton, Option.some.injEq] at hhead
    rw [hhead, List.map_singleton]
    exact ⟨List.nodup_singleton a.1, rfl, rfl, List.isChain_singleton a.1⟩
  · have hdl_chain : (q.dropLast.map Subtype.val).IsChain G.Adj := by
      rw [List.isChain_map]
      refine hchain.dropLast.imp_of_mem_imp fun _ y _ hy hadj =>
        hadj.elim id (fun ⟨hyt, _⟩ => absurd hyt (havoid_t y hy))
    have hsplit : q.dropLast ++ [b] = q := by
      rw [← (List.getLast_eq_iff_getLast?_eq_some hne).mpr hlast]
      exact List.dropLast_append_getLast hne
    have hlast_adj : (contract G p t).Adj (q.dropLast.getLast hdl) b := by
      have h1 := hchain.rel_getLast_dropLast hdl
      rwa [(List.getLast_eq_iff_getLast?_eq_some hne).mpr hlast] at h1
    have hhead_dl : (q.dropLast.map Subtype.val).head? = some a.1 := by
      rw [List.head?_map]
      rw [← hsplit, List.head?_append_of_ne_nil _ hdl] at hhead
      rw [hhead]; rfl
    rcases hlast_adj with hadjG | ⟨hbt, hadj_p⟩
    · left
      refine ⟨hnd_map, by rw [List.head?_map, hhead]; rfl,
        by rw [List.getLast?_map, hlast]; rfl, ?_⟩
      rw [← hsplit, List.map_append, List.map_singleton]
      refine List.IsChain.append hdl_chain (List.isChain_singleton b.1) ?_
      intro x hx y hy
      rw [List.getLast?_map, List.getLast?_eq_some_getLast hdl, Option.map_some,
        Option.mem_def, Option.some.injEq] at hx
      rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      rw [← hx, ← hy]; exact hadjG
    · exact Or.inr ⟨hbt, isDipath_expand_via_p hpt hne_pt hnd_map hdl havoid_t
        hdl_chain hhead_dl hadj_p⟩

/-- Expand a single terminal path `q` in `contract G p t` to a terminal path `path` in `G` with
the same endpoint, visiting `p` only if `q` ends at `t`. -/
private theorem expand_terminalPath [DecidableEq V] {G : Digraph V} {T : Finset V} {p t : V}
    {v u : {y // y ≠ p}} {q : List {y // y ≠ p}}
    (hp : p ∈ preTerminals G T T) (hpt : G.Adj p t) (hd : outDegree G p = 1)
    (hq : IsTerminalPath (contract G p t) (T.subtype (· ≠ p)) v u q) :
    ∃ path : List V, IsTerminalPath G T v.1 u.1 path ∧
      (∀ y ∈ path, y = p ∨ ∃ x ∈ q, x.1 = y) ∧
      (p ∈ path → u.1 = t) := by
  have hpT : p ∉ T := hp.left
  have htT : t ∈ T := mem_terminals_of_preTerminal_outDegree_one hp hpt hd
  have hne_pt : p ≠ t := fun heq => hpT (heq ▸ htT)
  obtain ⟨huT, hdip, havoid⟩ := hq
  have huT' : u.1 ∈ T := Finset.mem_subtype.mp huT
  have havoid_t : ∀ x ∈ q.dropLast, x.1 ≠ t := fun x hx hxt =>
    havoid x hx (Finset.mem_subtype.mpr (hxt ▸ htT))
  rcases expand_dipath_contract hpt hne_pt hdip havoid_t with hdir | ⟨hbt, hexp⟩
  · refine ⟨q.map Subtype.val, ⟨huT', hdir, ?_⟩, ?_, ?_⟩
    · intro y hy
      rw [← List.map_dropLast, List.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact fun hxT => havoid x hx (Finset.mem_subtype.mpr hxT)
    · intro y hy
      rw [List.mem_map] at hy
      exact Or.inr hy
    · intro hp_in
      rw [List.mem_map] at hp_in
      obtain ⟨x, _, hxp⟩ := hp_in
      exact absurd hxp x.2
  · refine ⟨q.dropLast.map Subtype.val ++ [p, t], ⟨huT', hbt.symm ▸ hexp, ?_⟩, ?_, fun _ => hbt⟩
    · intro y hy
      rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil p [t])] at hy
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil t []), List.dropLast_singleton,
        List.mem_append, List.mem_map, List.mem_singleton] at hy
      rcases hy with ⟨x, hx, rfl⟩ | rfl
      · exact fun hxT => havoid x hx (Finset.mem_subtype.mpr hxT)
      · exact hpT
    · intro y hy
      rw [List.mem_append, List.mem_map, List.mem_cons, List.mem_singleton] at hy
      rcases hy with ⟨x, hx, rfl⟩ | rfl | rfl
      · exact Or.inr ⟨x, List.mem_of_mem_dropLast hx, rfl⟩
      · exact Or.inl rfl
      · obtain ⟨_, _, hq_last, _⟩ := hdip
        exact Or.inr ⟨u, List.mem_of_getLast? hq_last, hbt⟩

/-- Transport a disjoint terminal-path family from `G` to `contract G p t`, preserving all
terminal endpoints. -/
theorem transport_disjointTerminalPaths_to_contract [DecidableEq V] {G : Digraph V} {T : Finset V}
    {p t : V} {v : {y // y ≠ p}} {r : ℕ} {P : Fin r → List V}
    (hp : p ∈ preTerminals G T T) (hpt : G.Adj p t) (hd : outDegree G p = 1)
    (hP : IsDisjointTerminalPaths G T v.1 P) :
    ∃ Q : Fin r → List {y // y ≠ p},
      IsDisjointTerminalPaths (contract G p t) (T.subtype (· ≠ p)) v Q ∧
      ∀ i, (Q i).getLast?.map Subtype.val = (P i).getLast? := by
  have hex : ∀ i, ∃ (u : {y // y ≠ p}) (q : List {y // y ≠ p}),
      IsTerminalPath (contract G p t) (T.subtype (· ≠ p)) v u q ∧
      (∀ x ∈ q, x.1 ∈ P i) ∧ q.getLast?.map Subtype.val = (P i).getLast? := by
    intro i
    obtain ⟨u, hu⟩ := hP.isTerminalPath i
    obtain ⟨hu_ne, q, hq, hsub⟩ := contract_terminalPath hp hpt hd hu
    refine ⟨⟨u, hu_ne⟩, q, hq, hsub, ?_⟩
    rw [hq.getLast?_eq, hu.getLast?_eq]; rfl
  choose U Q hQ hsub hlast using hex
  refine ⟨Q, ⟨fun i => ⟨U i, hQ i⟩, ?_, ?_⟩, hlast⟩
  · intro i j hij heq
    apply hP.ends_ne hij
    rw [← hlast i, ← hlast j, heq]
  · intro i j hij x hxi hxj
    exact Subtype.ext (hP.eq_of_mem hij x.1 (hsub i x hxi) (hsub j x hxj))

/-- Transport a disjoint terminal-path family from `contract G p t` back to `G`, preserving all
terminal endpoints. -/
theorem transport_disjointTerminalPaths_from_contract [DecidableEq V] {G : Digraph V}
    {T : Finset V} {p t : V} {v : {y // y ≠ p}} {r : ℕ} {Q : Fin r → List {y // y ≠ p}}
    (hp : p ∈ preTerminals G T T) (hpt : G.Adj p t) (hd : outDegree G p = 1)
    (hQ : IsDisjointTerminalPaths (contract G p t) (T.subtype (· ≠ p)) v Q) :
    ∃ P : Fin r → List V,
      IsDisjointTerminalPaths G T v.1 P ∧
      ∀ i, (P i).getLast? = (Q i).getLast?.map Subtype.val := by
  have hex : ∀ i, ∃ (u : {y // y ≠ p}) (path : List V),
      IsTerminalPath G T v.1 u.1 path ∧
      (∀ y ∈ path, y = p ∨ ∃ x ∈ Q i, x.1 = y) ∧
      (p ∈ path → u.1 = t) ∧
      path.getLast? = (Q i).getLast?.map Subtype.val := by
    intro i
    obtain ⟨u, hu⟩ := hQ.isTerminalPath i
    obtain ⟨path, hpath, hsub, hp_end⟩ := expand_terminalPath hp hpt hd hu
    refine ⟨u, path, hpath, hsub, hp_end, ?_⟩
    rw [hpath.getLast?_eq, hu.getLast?_eq]; rfl
  choose U P hP hsub hp_end hlast using hex
  have hQlast : ∀ i, (Q i).getLast? = some (U i) := by
    intro i
    obtain ⟨w, hw⟩ := hQ.isTerminalPath i
    have h1 := hlast i
    rw [(hP i).getLast?_eq, hw.getLast?_eq, Option.map_some, Option.some.injEq] at h1
    rw [hw.getLast?_eq, congrArg some (Subtype.ext h1.symm)]
  refine ⟨P, ⟨fun i => ⟨(U i).1, hP i⟩, ?_, ?_⟩, hlast⟩
  · intro i j hij heq
    apply hQ.ends_ne hij
    rw [hlast i, hlast j, hQlast i, hQlast j, Option.map_some, Option.map_some,
      Option.some.injEq] at heq
    rw [hQlast i, hQlast j, congrArg some (Subtype.ext heq)]
  · intro i j hij y hyi hyj
    rcases hsub i y hyi with rfl | ⟨xi, hxi, rfl⟩
    · have hU : U i = U j := Subtype.ext ((hp_end i hyi).trans (hp_end j hyj).symm)
      exact absurd ((hQlast i).trans ((congrArg some hU).trans (hQlast j).symm)) (hQ.ends_ne hij)
    · rcases hsub j xi.1 hyj with hxp | ⟨xj, hxj, hxeq⟩
      · exact absurd hxp xi.2
      · exact congrArg Subtype.val (hQ.eq_of_mem hij xi hxi (Subtype.ext hxeq.symm ▸ hxj))

/-! ### Lemma 4.3: Essentiality survives degree-one pre-terminal contraction -/

/-- Contracting a pre-terminal `p ∈ PT(G, T)` of out-degree one preserves `κ(v)` for every
`v ≠ p`. -/
theorem terminalConnectivity_contract_eq [DecidableEq V] {G : Digraph V} {T : Finset V} {p t : V}
    (hp : p ∈ preTerminals G T T) (hpt : G.Adj p t) (hd : outDegree G p = 1)
    (v : {y // y ≠ p}) :
    terminalConnectivity (contract G p t) (T.subtype (· ≠ p)) v =
      terminalConnectivity G T v.1 := by
  apply le_antisymm
  · obtain ⟨Q, hQ⟩ := exists_isDisjointTerminalPaths_terminalConnectivity
      (contract G p t) (T.subtype (· ≠ p)) v
    obtain ⟨_, hP, _⟩ := transport_disjointTerminalPaths_from_contract hp hpt hd hQ
    exact hP.le_terminalConnectivity
  · obtain ⟨P, hP⟩ := exists_isDisjointTerminalPaths_terminalConnectivity G T v.1
    obtain ⟨_, hQ, _⟩ := transport_disjointTerminalPaths_to_contract hp hpt hd hP
    exact hQ.le_terminalConnectivity

/-- Contracting a pre-terminal `p ∈ PT(G, T)` of out-degree one preserves `κ_{G ∖ {t'}}(v)` for
every `v ≠ p` and every terminal `t' ≠ p`. -/
theorem terminalConnectivity_removeVertex_contract_eq [DecidableEq V] {G : Digraph V}
    {T : Finset V} {p t : V}
    (hp : p ∈ preTerminals G T T) (hpt : G.Adj p t) (hd : outDegree G p = 1)
    {v t' : {y // y ≠ p}} (ht' : t'.1 ∈ T) :
    terminalConnectivity (removeVertex (contract G p t) t')
      ((T.subtype (· ≠ p)).erase t') v =
      terminalConnectivity (removeVertex G t'.1) (T.erase t'.1) v.1 := by
  have ht'_sub : t' ∈ T.subtype (· ≠ p) := Finset.mem_subtype.mpr ht'
  apply le_antisymm
  · obtain ⟨Q, hQ⟩ := exists_isDisjointTerminalPaths_terminalConnectivity
      (removeVertex (contract G p t) t') ((T.subtype (· ≠ p)).erase t') v
    obtain ⟨hQ', havoidQ⟩ := (isDisjointTerminalPaths_removeVertex_iff ht'_sub).mp hQ
    obtain ⟨P, hP', hlast⟩ := transport_disjointTerminalPaths_from_contract hp hpt hd hQ'
    have havoidP : ∀ i, (P i).getLast? ≠ some t'.1 := by
      intro i heq
      rw [hlast i] at heq
      cases h : (Q i).getLast? with
      | none => rw [h] at heq; cases heq
      | some w =>
        rw [h, Option.map_some, Option.some.injEq] at heq
        exact havoidQ i (h.trans (congrArg some (Subtype.ext heq)))
    exact ((isDisjointTerminalPaths_removeVertex_iff ht').mpr
      ⟨hP', havoidP⟩).le_terminalConnectivity
  · obtain ⟨P, hP⟩ := exists_isDisjointTerminalPaths_terminalConnectivity
      (removeVertex G t'.1) (T.erase t'.1) v.1
    obtain ⟨hP', havoidP⟩ := (isDisjointTerminalPaths_removeVertex_iff ht').mp hP
    obtain ⟨Q, hQ', hlast⟩ := transport_disjointTerminalPaths_to_contract hp hpt hd hP'
    have havoidQ : ∀ i, (Q i).getLast? ≠ some t' := fun i heq =>
      havoidP i (by rw [← hlast i, heq]; rfl)
    exact ((isDisjointTerminalPaths_removeVertex_iff ht'_sub).mpr
      ⟨hQ', havoidQ⟩).le_terminalConnectivity

/-- Contracting a pre-terminal `p ∈ PT(G, T)` of out-degree one preserves essentiality in both
directions. -/
theorem isEssential_contract_iff [DecidableEq V] {G : Digraph V} {T : Finset V} {p t : V}
    (hp : p ∈ preTerminals G T T) (hpt : G.Adj p t) (hd : outDegree G p = 1)
    {v t' : {y // y ≠ p}} :
    IsEssential (contract G p t) (T.subtype (· ≠ p)) t' v ↔ IsEssential G T t'.1 v.1 := by
  constructor
  · intro hess
    have ht' : t'.1 ∈ T := Finset.mem_subtype.mp hess.mem
    refine ⟨fun hvT => hess.not_mem (Finset.mem_subtype.mpr hvT), ht', ?_⟩
    have h1 := terminalConnectivity_removeVertex_contract_eq hp hpt hd (v := v) ht'
    have h2 := terminalConnectivity_contract_eq hp hpt hd v
    have h3 := hess.connectivity_eq
    omega
  · intro hess
    refine ⟨fun hvT => hess.not_mem (Finset.mem_subtype.mp hvT),
      Finset.mem_subtype.mpr hess.mem, ?_⟩
    have h1 := terminalConnectivity_removeVertex_contract_eq hp hpt hd (v := v) hess.mem
    have h2 := terminalConnectivity_contract_eq hp hpt hd v
    have h3 := hess.connectivity_eq
    omega

/-- **Lemma 4.3** (Section 4.2): Contracting a pre-terminal `p ∈ PT(G, T)` of out-degree one
along its unique outgoing edge `(p, t)` preserves essentiality for every vertex `v ≠ p` and
every terminal `t' ∈ T`. -/
theorem lemma_4_3 [DecidableEq V] (G : Digraph V) (T : Finset V) {p t : V}
    (hp : p ∈ preTerminals G T T) (hpt : G.Adj p t) (hd : outDegree G p = 1)
    {v t' : {y // y ≠ p}} (hess : IsEssential G T t'.1 v.1) :
    IsEssential (contract G p t) (T.subtype (· ≠ p)) t' v :=
  (isEssential_contract_iff hp hpt hd).mpr hess

/-! ### Lemma 4.4: Contracting a pre-terminal of out-degree one -/

/-- The capacities after contracting a pre-terminal `p` into `t` (Lemma 4.4): `c_t` is lowered
by one and every other capacity is unchanged. -/
@[expose] def contractCap [DecidableEq V] (c : V → ℕ) (p t : V) : {y // y ≠ p} → ℕ :=
  fun x => if x.1 = t then c t - 1 else c x.1

/-- The restricted assignment `σ' = σ \ {p}` on `{y // y ≠ p}` (Lemma 4.4). For every
non-terminal `x` of a flow-essential assignment with `p ∉ T`, `σ x.1 ∈ T` implies `σ x.1 ≠ p`,
so `restrictAssignment σ p x = ⟨σ x.1, _⟩` with no junk value. -/
@[expose] def restrictAssignment [DecidableEq V] (σ : V → V) (p : V) :
    {y // y ≠ p} → {y // y ≠ p} :=
  fun x => if h : σ x.1 ≠ p then ⟨σ x.1, h⟩ else x

/-- Extending a partition `part'` of `contract G p t` back to `G` by putting `p` into the part
of `t` (Lemma 4.4). -/
@[expose] def extendPartition [DecidableEq V] (p t : V)
    (part' : {y // y ≠ p} → {y // y ≠ p}) : V → V :=
  fun v => if h : v = p then t else (part' ⟨v, h⟩).1

private theorem restrictAssignment_of_ne [DecidableEq V] {σ : V → V} {p : V}
    {x : {y // y ≠ p}} (h : σ x.1 ≠ p) :
    restrictAssignment σ p x = ⟨σ x.1, h⟩ := by
  simp only [restrictAssignment, dite_eq_left_of_eq_true (eq_true h)]

private theorem extendPartition_self [DecidableEq V] {p t : V}
    (part' : {y // y ≠ p} → {y // y ≠ p}) :
    extendPartition p t part' p = t := by
  rw [extendPartition, dite_eq_left_of_eq_true (eq_true rfl)]

private theorem extendPartition_ne [DecidableEq V] {p t v : V}
    (part' : {y // y ≠ p} → {y // y ≠ p}) (h : v ≠ p) :
    extendPartition p t part' v = (part' ⟨v, h⟩).1 := by
  simp only [extendPartition, dite_eq_right_of_eq_false (eq_false h)]

/-- Relating `assignedTo` for the restricted assignment on `{y // y ≠ p}` to `assignedTo` on `V`. -/
private theorem card_assignedTo_restrictAssignment [Fintype V] [DecidableEq V]
    {G : Digraph V} {T : Finset V} {c : V → ℕ} {σ : V → V} {p : V}
    (hσ : IsFlowEssentialAssignment G T c σ) (hpT : p ∉ T) (u : {y // y ≠ p}) :
    (assignedTo (T.subtype (· ≠ p)) (restrictAssignment σ p) u).card =
      ((assignedTo T σ u.1).erase p).card := by
  have hmap :
      (assignedTo (T.subtype (· ≠ p)) (restrictAssignment σ p) u).map
        ⟨Subtype.val, Subtype.val_injective⟩ = (assignedTo T σ u.1).erase p := by
    ext x
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, assignedTo, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_subtype, Finset.mem_erase]
    constructor
    · rintro ⟨a, ⟨haT, ha_eq⟩, rfl⟩
      have hσ_ne : σ a.1 ≠ p := fun h => hpT (h ▸ (hσ.left a.1 haT).mem)
      rw [restrictAssignment_of_ne hσ_ne] at ha_eq
      exact ⟨a.2, haT, congrArg Subtype.val ha_eq⟩
    · rintro ⟨hxp, hxT, hσx⟩
      refine ⟨⟨x, hxp⟩, ⟨hxT, ?_⟩, rfl⟩
      rw [restrictAssignment_of_ne (hσx ▸ u.2)]
      exact Subtype.ext hσx
  rw [← hmap, Finset.card_map]

/-- **Lemma 4.4 (part 1, assignment)**: Contracting a pre-terminal `p ∈ PT(G, T)` of out-degree
one into `t` preserves the Flow-Essential Assignment Condition with `c_t` lowered by one and
witness `restrictAssignment σ p`. -/
theorem lemma_4_4_assignment [Fintype V] [DecidableEq V]
    (G : Digraph V) (T : Finset V) (c : V → ℕ) (σ : V → V) {p t : V}
    (hσ : IsFlowEssentialAssignment G T c σ)
    (hp : p ∈ preTerminals G T T) (hpt : G.Adj p t) (hd : outDegree G p = 1) :
    IsFlowEssentialAssignment (contract G p t) (T.subtype (· ≠ p))
      (contractCap c p t) (restrictAssignment σ p) := by
  have hpT : p ∉ T := hp.left
  have hσp : σ p = t :=
    (isEssential_iff_eq_of_outDegree_one hp hpt hd).mp (hσ.left p hpT)
  refine ⟨?_, ?_⟩
  · intro v hv
    have hvT : v.1 ∉ T := fun h => hv (Finset.mem_subtype.mpr h)
    have hess : IsEssential G T (σ v.1) v.1 := hσ.left v.1 hvT
    have hσv_ne : σ v.1 ≠ p := fun h => hpT (h ▸ hess.mem)
    rw [restrictAssignment_of_ne hσv_ne]
    exact lemma_4_3 G T hp hpt hd hess
  · intro u hu
    have huT : u.1 ∈ T := Finset.mem_subtype.mp hu
    rw [card_assignedTo_restrictAssignment hσ hpT u, contractCap]
    by_cases hut : u.1 = t
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hut)]
      have hp_mem : p ∈ assignedTo T σ u.1 := by
        simp only [assignedTo, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hpT, hσp.trans hut.symm⟩
      rw [Finset.card_erase_of_mem hp_mem, hσ.right u.1 huT, hut]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hut)]
      have hp_not : p ∉ assignedTo T σ u.1 := by
        simp only [assignedTo, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        intro _
        exact hσp ▸ Ne.symm hut
      rw [Finset.erase_eq_of_notMem hp_not, hσ.right u.1 huT]

/-- A dipath inside part `u` of a connected partition of `contract G p t` avoids `t` in its
`dropLast`. -/
private theorem dropLast_avoids_t_of_part [DecidableEq V]
    {G : Digraph V} {T : Finset V} {p t : V} {part' : {y // y ≠ p} → {y // y ≠ p}}
    {v u : {y // y ≠ p}} {q : List {y // y ≠ p}}
    (htT : t ∈ T) (hconn : IsConnectedPartition (contract G p t) (T.subtype (· ≠ p)) part')
    (hq_dip : (contract G p t).IsDipath v u q) (hq_in : ∀ x ∈ q, part' x = u) :
    ∀ x ∈ q.dropLast, x.1 ≠ t := by
  intro x hx hxt
  have hx_eq : part' x = u := hq_in x (List.mem_of_mem_dropLast hx)
  by_cases hut : u.1 = t
  · have hxu : x = u := Subtype.ext (hxt.trans hut.symm)
    rw [hxu] at hx
    obtain ⟨hnd, _, hlast, _⟩ := hq_dip
    have hne_q : q ≠ [] := ne_nil_of_getLast?_eq_some hlast
    have hsplit : q.dropLast ++ [u] = q := by
      rw [← (List.getLast_eq_iff_getLast?_eq_some hne_q).mpr hlast]
      exact List.dropLast_append_getLast hne_q
    rw [← hsplit, List.nodup_append] at hnd
    obtain ⟨_, _, hdisj⟩ := hnd
    exact hdisj u hx u (List.mem_singleton_self u) rfl
  · have hxt_mem : x ∈ T.subtype (· ≠ p) := Finset.mem_subtype.mpr (hxt ▸ htT)
    exact hut ((congrArg Subtype.val (hx_eq.symm.trans (hconn.self x hxt_mem))).trans hxt)

/-- `extendPartition` preserves `IsConnectedTo` for every terminal `u ∈ T`. -/
private theorem isConnectedTo_extendPartition [DecidableEq V]
    {G : Digraph V} {T : Finset V} {p t u : V} {part' : {y // y ≠ p} → {y // y ≠ p}}
    (hpT : p ∉ T) (htT : t ∈ T) (hpt : G.Adj p t)
    (hconn : IsConnectedPartition (contract G p t) (T.subtype (· ≠ p)) part') (huT : u ∈ T) :
    IsConnectedTo G {v | extendPartition p t part' v = u} u := by
  have hu_ne : u ≠ p := fun h => hpT (h ▸ huT)
  have hne_pt : p ≠ t := fun h => hpT (h ▸ htT)
  intro v hv
  simp only [Set.mem_ofPred_eq] at hv
  by_cases hvp : v = p
  · rw [hvp, extendPartition_self] at hv
    rw [hvp, ← hv]
    refine ⟨[p, t], ⟨?_, rfl, rfl, List.isChain_pair.mpr hpt⟩, ?_⟩
    · rw [List.nodup_cons, List.mem_singleton]
      exact ⟨hne_pt, List.nodup_singleton t⟩
    · intro x hx
      rw [List.mem_cons, List.mem_singleton] at hx
      rcases hx with hxp | hxt
      · rw [hxp, Set.mem_ofPred_eq, extendPartition_self]
      · rw [hxt, Set.mem_ofPred_eq, extendPartition_ne part' (Ne.symm hne_pt),
          hconn.self ⟨t, Ne.symm hne_pt⟩ (Finset.mem_subtype.mpr htT)]
  · rw [extendPartition_ne part' hvp] at hv
    obtain ⟨q, hq_dip, hq_in⟩ :=
      hconn.connected ⟨u, hu_ne⟩ (Finset.mem_subtype.mpr huT) ⟨v, hvp⟩ (Subtype.ext hv)
    have havoid_t := dropLast_avoids_t_of_part htT hconn hq_dip hq_in
    rcases expand_dipath_contract hpt hne_pt hq_dip havoid_t with hdir | ⟨hut, hexp⟩
    · refine ⟨q.map Subtype.val, hdir, ?_⟩
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      rw [Set.mem_ofPred_eq, extendPartition_ne part' x.2]
      exact congrArg Subtype.val (hq_in x hx)
    · refine ⟨q.dropLast.map Subtype.val ++ [p, t], hut.symm ▸ hexp, ?_⟩
      intro y hy
      rw [List.mem_append, List.mem_map, List.mem_cons, List.mem_singleton] at hy
      rcases hy with ⟨x, hx, rfl⟩ | hyp | hyt
      · rw [Set.mem_ofPred_eq, extendPartition_ne part' x.2]
        exact congrArg Subtype.val (hq_in x (List.mem_of_mem_dropLast hx))
      · rw [hyp, Set.mem_ofPred_eq, extendPartition_self]; exact hut.symm
      · rw [hyt, Set.mem_ofPred_eq, extendPartition_ne part' (Ne.symm hne_pt),
          hconn.self ⟨t, Ne.symm hne_pt⟩ (Finset.mem_subtype.mpr htT)]
        exact hut.symm

/-- Cardinality of each part in `extendPartition p t part'`. -/
private theorem card_partOf_extendPartition [Fintype V] [DecidableEq V]
    {G : Digraph V} {T : Finset V} {c : V → ℕ} {p t u : V}
    {part' : {y // y ≠ p} → {y // y ≠ p}} (hpT : p ∉ T) (hct : 1 ≤ c t) (hu : u ∈ T)
    (hpart' : IsGLPartition (contract G p t) (T.subtype (· ≠ p)) (contractCap c p t) part') :
    (partOf (extendPartition p t part') u).card = c u + 1 := by
  have hu_ne : u ≠ p := fun h => hpT (h ▸ hu)
  have hcard' := hpart'.card_partOf ⟨u, hu_ne⟩ (Finset.mem_subtype.mpr hu)
  have hmap : (partOf part' ⟨u, hu_ne⟩).map ⟨Subtype.val, Subtype.val_injective⟩ =
      (partOf (extendPartition p t part') u).erase p := by
    ext x
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, partOf, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.2, by rw [extendPartition_ne part' a.2]; exact congrArg Subtype.val ha⟩
    · rintro ⟨hxp, hxu⟩
      refine ⟨⟨x, hxp⟩, Subtype.ext ?_, rfl⟩
      rwa [extendPartition_ne part' hxp] at hxu
  have hcard_er : ((partOf (extendPartition p t part') u).erase p).card =
      contractCap c p t ⟨u, hu_ne⟩ + 1 := by
    rw [← hmap, Finset.card_map, hcard']
  rw [contractCap] at hcard_er
  by_cases hut : u = t
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hut)] at hcard_er
    have hp_mem : p ∈ partOf (extendPartition p t part') u := by
      rw [partOf, Finset.mem_filter]
      exact ⟨Finset.mem_univ p, by rw [extendPartition_self, hut]⟩
    have h1 := Finset.card_erase_add_one hp_mem
    rw [hut] at hcard_er h1 ⊢
    omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hut)] at hcard_er
    have hp_not : p ∉ partOf (extendPartition p t part') u := by
      rw [partOf, Finset.mem_filter]
      intro ⟨_, hpeq⟩
      rw [extendPartition_self] at hpeq
      exact hut hpeq.symm
    rwa [Finset.erase_eq_of_notMem hp_not] at hcard_er

/-- **Lemma 4.4 (part 2, partition extension)**: Any valid partition of `contract G p t` with
capacities `contractCap c p t` extends to a valid partition of `G` with capacities `c` by adding
`p` to the part of `t`. -/
theorem lemma_4_4_partition [Fintype V] [DecidableEq V]
    (G : Digraph V) (T : Finset V) (c : V → ℕ) {p t : V}
    (hpT : p ∉ T) (htT : t ∈ T) (hpt : G.Adj p t) (hct : 1 ≤ c t)
    {part' : {y // y ≠ p} → {y // y ≠ p}}
    (hpart' : IsGLPartition (contract G p t) (T.subtype (· ≠ p)) (contractCap c p t) part') :
    IsGLPartition G T c (extendPartition p t part') := by
  have hconn' := hpart'.isConnectedPartition
  refine ⟨⟨?_, ?_, ?_⟩, fun u hu => card_partOf_extendPartition hpT hct hu hpart'⟩
  · intro v
    by_cases hvp : v = p
    · rw [hvp, extendPartition_self]; exact htT
    · rw [extendPartition_ne part' hvp]
      exact Finset.mem_subtype.mp (hconn'.mem ⟨v, hvp⟩)
  · intro u hu
    have hu_ne : u ≠ p := fun h => hpT (h ▸ hu)
    rw [extendPartition_ne part' hu_ne, hconn'.self ⟨u, hu_ne⟩ (Finset.mem_subtype.mpr hu)]
  · intro u hu
    exact isConnectedTo_extendPartition hpT htT hpt hconn' hu

/-- **Lemma 4.4** (Section 4.2, Contracting a pre-terminal of out-degree one):
If `(G, T, c, σ)` satisfies the Flow-Essential Assignment Condition and `p ∈ PT(G, T)` has
out-degree one with edge `(p, t)`, then:
1. `(contract G p t, T.subtype (· ≠ p), contractCap c p t, restrictAssignment σ p)` satisfies
   the Flow-Essential Assignment Condition; and
2. any valid partition of the contracted instance extends to a valid partition of `(G, T, c)`
   by putting `p` in the part of `t`. -/
theorem lemma_4_4 [Fintype V] [DecidableEq V]
    (G : Digraph V) (T : Finset V) (c : V → ℕ) (σ : V → V) {p t : V}
    (hσ : IsFlowEssentialAssignment G T c σ)
    (hp : p ∈ preTerminals G T T) (hpt : G.Adj p t) (hd : outDegree G p = 1) :
    IsFlowEssentialAssignment (contract G p t) (T.subtype (· ≠ p))
      (contractCap c p t) (restrictAssignment σ p) ∧
    ∀ part', IsGLPartition (contract G p t) (T.subtype (· ≠ p)) (contractCap c p t) part' →
      IsGLPartition G T c (extendPartition p t part') := by
  have htT : t ∈ T := mem_terminals_of_preTerminal_outDegree_one hp hpt hd
  have hσp : σ p = t :=
    (isEssential_iff_eq_of_outDegree_one hp hpt hd).mp (hσ.left p hp.left)
  have hct : 1 ≤ c t := by
    have hp_mem : p ∈ assignedTo T σ t := by
      simp only [assignedTo, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hp.left, hσp⟩
    have hpos : 0 < (assignedTo T σ t).card := Finset.card_pos.mpr ⟨p, hp_mem⟩
    rw [hσ.right t htT] at hpos
    omega
  exact ⟨lemma_4_4_assignment G T c σ hσ hp hpt hd,
    fun _ hpart' => lemma_4_4_partition G T c hp.left htT hpt hct hpart'⟩

end Papers.arxiv_2608_30945

end
