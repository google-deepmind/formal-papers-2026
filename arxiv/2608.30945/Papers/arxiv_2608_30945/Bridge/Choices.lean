/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Bridge.LiveGraph

/-!
# Choice operations: `findLeaf` and `secondaryEdges`

Correctness specifications for the two choice helpers of
`Papers.arxiv_2608_30945.Algorithm.GraphOps`:

* `Algorithm.findLeaf`: on normalized adjacency rows, returns a pre-terminal of out-degree one
  (together with its unique out-neighbour, a terminal) if and only if one exists; when it returns
  `none`, every pre-terminal has out-degree at least two. Stated for both `graphOf` and `liveGraph`.
* `Algorithm.secondaryEdges`: returns a list of edges `(p_i, q_i)` with `q_i ≠ t_i` matching the
  input pairs `(p_i, t_i)` entry by entry, and returns `some` whenever every `p_i` has out-degree
  at least two (in `graphOf` or `liveGraph`).
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

section FindLeaf

/-- `p` is a pre-terminal of out-degree one in `G` whose unique outgoing edge goes to the terminal
`t ∈ T`. -/
structure IsLeafChoice {V : Type*} (G : Digraph V) (T : Finset V) (p t : V) : Prop where
  /-- `p` is a pre-terminal of `T`. -/
  isPreTerminal : p ∈ preTerminals G T T
  /-- `p` has out-degree one. -/
  outDegree_eq_one : outDegree G p = 1
  /-- `t` is a terminal. -/
  target_mem : t ∈ T
  /-- `(p, t)` is an arc of `G`. -/
  adj : G.Adj p t

private def leafPred (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) : Bool :=
  match adj.getD v [] with
  | [t] => decide (t ∈ ts)
  | _ => false

private lemma findLeaf_eq_find? (adj : List (List ℕ)) (ts vs : List ℕ) :
    Algorithm.findLeaf adj ts vs = vs.find? (leafPred adj ts) := rfl

private lemma leafPred_eq_true_iff (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) :
    leafPred adj ts v = true ↔ ∃ t, adj.getD v [] = [t] ∧ t ∈ ts := by
  unfold leafPred
  cases h : adj.getD v [] with
  | nil => simp only [Bool.false_eq_true, false_iff, not_exists, not_and, reduceCtorEq,
      false_implies, implies_true]
  | cons a rest =>
    cases rest with
    | nil =>
      simp only [decide_eq_true_eq, List.cons.injEq, and_true]
      exact ⟨fun ha => ⟨a, rfl, ha⟩, fun ⟨t, ht, hts⟩ => ht ▸ hts⟩
    | cons b tail =>
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and, List.cons.injEq, reduceCtorEq,
        and_false, false_implies, implies_true]

private lemma leafPred_graphOf_iff {adj : List (List ℕ)} {ts : List ℕ}
    (hnorm : IsNormalized adj ts) (v : Fin adj.length) :
    leafPred adj ts v = true ↔
      (∃ t ∈ terminalSetOf adj.length ts, (graphOf adj).Adj v t) ∧
        outDegree (graphOf adj) v = 1 := by
  rw [leafPred_eq_true_iff, hnorm.outDegree_eq_length v]
  constructor
  · rintro ⟨t, hrow, ht⟩
    have hrow_mem : adj.getD v [] ∈ adj := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem v.2, Option.getD_some]
      exact List.getElem_mem v.2
    have htlt : t < adj.length := hnorm.adj_lt _ hrow_mem t (hrow ▸ List.mem_singleton_self t)
    refine ⟨⟨⟨t, htlt⟩, mem_filter.mpr ⟨mem_univ _, ht⟩, ?_⟩, ?_⟩
    · simp only [graphOf, hrow, List.mem_singleton]
    · rw [hrow]
      rfl
  · rintro ⟨⟨t, ht, hadj⟩, hlen⟩
    obtain ⟨x, hrow⟩ := List.length_eq_one_iff.mp hlen
    have htx : (t : ℕ) = x := List.mem_singleton.mp (hrow ▸ hadj)
    exact ⟨x, hrow, htx ▸ (mem_filter.mp ht).right⟩

private lemma one_le_outDegree_of_preTerminal {V : Type*} {G : Digraph V} {T : Finset V}
    [Finite V] {p : V} (hp : p ∈ preTerminals G T T) : 1 ≤ outDegree G p := by
  obtain ⟨_, t, _, hadj⟩ := hp
  unfold outDegree
  exact Set.ncard_pos (Set.toFinite _) |>.mpr ⟨t, hadj⟩

/-- If `Algorithm.findLeaf adj ts vs = some v`, then `v ∈ vs` and `v`'s row is the singleton
`[(adj.getD v []).headD 0]` whose unique entry lies in `ts`. -/
theorem findLeaf_eq_some_mem {adj : List (List ℕ)} {ts vs : List ℕ} {v : ℕ}
    (h : Algorithm.findLeaf adj ts vs = some v) :
    v ∈ vs ∧ adj.getD v [] = [(adj.getD v []).headD 0] ∧ (adj.getD v []).headD 0 ∈ ts := by
  have hmem : v ∈ vs := List.mem_of_find?_eq_some h
  have hpred : leafPred adj ts v = true := List.find?_some h
  obtain ⟨t, hrow, ht⟩ := (leafPred_eq_true_iff adj ts v).mp hpred
  have hhead : (adj.getD v []).headD 0 = t := by
    rw [hrow]
    rfl
  exact ⟨hmem, hhead ▸ hrow, hhead ▸ ht⟩

/-- On normalized rows, if `Algorithm.findLeaf adj ts vs = some v` (with `vs` consisting of
non-terminal vertices), then `v` and its unique out-neighbour satisfy `IsLeafChoice` in
`graphOf adj`. -/
theorem findLeaf_eq_some_graphOf {adj : List (List ℕ)} {ts vs : List ℕ}
    (hnorm : IsNormalized adj ts) (hvs : ∀ u ∈ vs, u < adj.length ∧ u ∉ ts) {v : ℕ}
    (h : Algorithm.findLeaf adj ts vs = some v) :
    ∃ (hv : v < adj.length) (ht : (adj.getD v []).headD 0 < adj.length),
      IsLeafChoice (graphOf adj) (terminalSetOf adj.length ts)
        ⟨v, hv⟩ ⟨(adj.getD v []).headD 0, ht⟩ := by
  obtain ⟨hmem, hrow, ht⟩ := findLeaf_eq_some_mem h
  obtain ⟨hv, hvnot⟩ := hvs v hmem
  have hrow_mem : adj.getD v [] ∈ adj := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]
    exact List.getElem_mem hv
  set t := (adj.getD v []).headD 0
  have htlt : t < adj.length := hnorm.adj_lt _ hrow_mem t (hrow ▸ List.mem_singleton_self t)
  have htT : ⟨t, htlt⟩ ∈ terminalSetOf adj.length ts := mem_filter.mpr ⟨mem_univ _, ht⟩
  have hadj : (graphOf adj).Adj ⟨v, hv⟩ ⟨t, htlt⟩ := by
    simp only [graphOf, hrow, List.mem_singleton]
  refine ⟨hv, htlt, ⟨?_, ?_, htT, hadj⟩⟩
  · exact ⟨by simpa only [terminalSetOf, mem_filter, mem_univ, true_and] using hvnot,
      ⟨t, htlt⟩, htT, hadj⟩
  · rw [hnorm.outDegree_eq_length ⟨v, hv⟩, hrow]
    rfl

/-- On normalized rows, `Algorithm.findLeaf adj ts vs` is `some` iff `graphOf adj` has a
pre-terminal of out-degree one (when `vs` enumerates the non-terminals). -/
theorem findLeaf_isSome_iff_graphOf {adj : List (List ℕ)} {ts vs : List ℕ}
    (hnorm : IsNormalized adj ts) (hvs : ∀ u, u ∈ vs ↔ u < adj.length ∧ u ∉ ts) :
    (Algorithm.findLeaf adj ts vs).isSome ↔
      ∃ p : Fin adj.length,
        p ∈ preTerminals (graphOf adj) (terminalSetOf adj.length ts)
          (terminalSetOf adj.length ts) ∧ outDegree (graphOf adj) p = 1 := by
  rw [findLeaf_eq_find?, List.find?_isSome]
  constructor
  · rintro ⟨v, hmem, hpred⟩
    obtain ⟨hv, hvnot⟩ := (hvs v).mp hmem
    obtain ⟨hex, hdeg⟩ := (leafPred_graphOf_iff hnorm ⟨v, hv⟩).mp hpred
    refine ⟨⟨v, hv⟩, ⟨?_, hex⟩, hdeg⟩
    simpa only [terminalSetOf, mem_filter, mem_univ, true_and] using hvnot
  · rintro ⟨p, hp, hdeg⟩
    have hpnot : (p : ℕ) ∉ ts := by
      simpa only [terminalSetOf, mem_filter, mem_univ, true_and] using hp.left
    refine ⟨p, (hvs p).mpr ⟨p.2, hpnot⟩, ?_⟩
    exact (leafPred_graphOf_iff hnorm p).mpr ⟨hp.right, hdeg⟩

/-- On normalized rows, `Algorithm.findLeaf adj ts vs = none` iff every pre-terminal of
`graphOf adj` has out-degree at least two. -/
theorem findLeaf_eq_none_iff_graphOf {adj : List (List ℕ)} {ts vs : List ℕ}
    (hnorm : IsNormalized adj ts) (hvs : ∀ u, u ∈ vs ↔ u < adj.length ∧ u ∉ ts) :
    Algorithm.findLeaf adj ts vs = none ↔
      ∀ p : Fin adj.length,
        p ∈ preTerminals (graphOf adj) (terminalSetOf adj.length ts)
          (terminalSetOf adj.length ts) → 2 ≤ outDegree (graphOf adj) p := by
  rw [← Option.not_isSome_iff_eq_none, findLeaf_isSome_iff_graphOf hnorm hvs]
  push Not
  constructor
  · intro h p hp
    have h1 := one_le_outDegree_of_preTerminal hp
    have hne := h p hp
    omega
  · intro h p hp
    have h2 := h p hp
    omega

/-- On normalized live rows, if `Algorithm.findLeaf adj ts (live.filter (· ∉ ts)) = some v`, then
`v` and its unique out-neighbour satisfy `IsLeafChoice` in `liveGraph adj live`. -/
theorem findLeaf_eq_some_liveGraph {adj : List (List ℕ)} {live ts : List ℕ}
    (hnorm : IsNormalized adj ts) (hlive : IsLiveAdj adj live)
    (hlt : ∀ u ∈ live, u < adj.length) {v : ℕ}
    (h : Algorithm.findLeaf adj ts (live.filter (· ∉ ts)) = some v) :
    ∃ (hv : v < adj.length) (hvl : v ∈ live)
      (ht : (adj.getD v []).headD 0 < adj.length) (htl : (adj.getD v []).headD 0 ∈ live),
      IsLeafChoice (liveGraph adj live) (liveTerminalSet adj live ts)
        ⟨⟨v, hv⟩, hvl⟩ ⟨⟨(adj.getD v []).headD 0, ht⟩, htl⟩ := by
  obtain ⟨hmem, hrow, ht⟩ := findLeaf_eq_some_mem h
  have hvl : v ∈ live := (List.mem_filter.mp hmem).left
  have hvnot : v ∉ ts := decide_eq_true_iff.mp (List.mem_filter.mp hmem).right
  have hv : v < adj.length := hlt v hvl
  set t := (adj.getD v []).headD 0
  have htmem : t ∈ adj.getD v [] := hrow ▸ List.mem_singleton_self t
  have htl : t ∈ live := hlive.mem_live_getD htmem
  have htlt : t < adj.length := hlt t htl
  have htT : ⟨⟨t, htlt⟩, htl⟩ ∈ liveTerminalSet adj live ts := mem_filter.mpr ⟨mem_univ _, ht⟩
  have hadj : (liveGraph adj live).Adj ⟨⟨v, hv⟩, hvl⟩ ⟨⟨t, htlt⟩, htl⟩ := htmem
  refine ⟨hv, hvl, htlt, htl, ⟨?_, ?_, htT, hadj⟩⟩
  · exact ⟨by simpa only [liveTerminalSet, mem_filter, mem_univ, true_and] using hvnot,
      ⟨⟨t, htlt⟩, htl⟩, htT, hadj⟩
  · rw [outDegree_liveGraph hlive, hnorm.outDegree_eq_length ⟨v, hv⟩, hrow]
    rfl

/-- On normalized live rows, `Algorithm.findLeaf adj ts (live.filter (· ∉ ts))` is `some` iff
`liveGraph adj live` has a pre-terminal of out-degree one. -/
theorem findLeaf_isSome_iff_liveGraph {adj : List (List ℕ)} {live ts : List ℕ}
    (hnorm : IsNormalized adj ts) (hlive : IsLiveAdj adj live)
    (hlt : ∀ u ∈ live, u < adj.length) :
    (Algorithm.findLeaf adj ts (live.filter (· ∉ ts))).isSome ↔
      ∃ p : {v : Fin adj.length // (v : ℕ) ∈ live},
        p ∈ preTerminals (liveGraph adj live) (liveTerminalSet adj live ts)
          (liveTerminalSet adj live ts) ∧ outDegree (liveGraph adj live) p = 1 := by
  rw [findLeaf_eq_find?, List.find?_isSome]
  constructor
  · rintro ⟨v, hmem, hpred⟩
    have hvl : v ∈ live := (List.mem_filter.mp hmem).left
    have hvnot : v ∉ ts := decide_eq_true_iff.mp (List.mem_filter.mp hmem).right
    have hv : v < adj.length := hlt v hvl
    obtain ⟨hex, hdeg⟩ := (leafPred_graphOf_iff hnorm ⟨v, hv⟩).mp hpred
    refine ⟨⟨⟨v, hv⟩, hvl⟩, ?_, by rw [outDegree_liveGraph hlive]; exact hdeg⟩
    rw [mem_preTerminals_liveGraph_iff hlive]
    exact ⟨by simpa only [terminalSetOf, mem_filter, mem_univ, true_and] using hvnot, hex⟩
  · rintro ⟨p, hp, hdeg⟩
    rw [mem_preTerminals_liveGraph_iff hlive] at hp
    rw [outDegree_liveGraph hlive] at hdeg
    have hpnot : (p.1 : ℕ) ∉ ts := by
      simpa only [terminalSetOf, mem_filter, mem_univ, true_and] using hp.left
    refine ⟨p.1, List.mem_filter.mpr ⟨p.2, decide_eq_true hpnot⟩, ?_⟩
    exact (leafPred_graphOf_iff hnorm p.1).mpr ⟨hp.right, hdeg⟩

/-- On normalized live rows, `Algorithm.findLeaf adj ts (live.filter (· ∉ ts)) = none` iff every
pre-terminal of `liveGraph adj live` has out-degree at least two. -/
theorem findLeaf_eq_none_iff_liveGraph {adj : List (List ℕ)} {live ts : List ℕ}
    (hnorm : IsNormalized adj ts) (hlive : IsLiveAdj adj live)
    (hlt : ∀ u ∈ live, u < adj.length) :
    Algorithm.findLeaf adj ts (live.filter (· ∉ ts)) = none ↔
      ∀ p : {v : Fin adj.length // (v : ℕ) ∈ live},
        p ∈ preTerminals (liveGraph adj live) (liveTerminalSet adj live ts)
          (liveTerminalSet adj live ts) → 2 ≤ outDegree (liveGraph adj live) p := by
  rw [← Option.not_isSome_iff_eq_none, findLeaf_isSome_iff_liveGraph hnorm hlive hlt]
  push Not
  constructor
  · intro h p hp
    have h1 := one_le_outDegree_of_preTerminal hp
    have hne := h p hp
    omega
  · intro h p hp
    have h2 := h p hp
    omega

end FindLeaf

section SecondaryEdges

/-- `e = (p, q)` is a valid secondary edge for the matched pair `pt = (p, t)`: it leaves `p`,
is listed in `adj.getD p []`, and its target `q` differs from `t`. -/
structure IsSecondaryEdge (adj : List (List ℕ)) (pt e : ℕ × ℕ) : Prop where
  /-- The edge starts at the matched pre-terminal. -/
  fst_eq : e.1 = pt.1
  /-- The edge is present in the adjacency list. -/
  mem_adj : e.2 ∈ adj.getD pt.1 []
  /-- The target differs from the matched terminal. -/
  snd_ne : e.2 ≠ pt.2

private lemma mapM_option_eq_some_iff {α β : Type*} (f : α → Option β) :
    ∀ (xs : List α) (ys : List β),
      xs.mapM f = some ys ↔ List.Forall₂ (fun x y => f x = some y) xs ys
  | [], ys => by
    cases ys with
    | nil => simp only [List.mapM_nil, pure, List.Forall₂.nil]
    | cons _ _ => simp only [List.mapM_nil, pure, Option.some.injEq, reduceCtorEq,
        List.forall₂_nil_left_iff]
  | x :: xs, ys => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq]
    constructor
    · rintro ⟨y, hy, zs, hzs, rfl⟩
      exact List.Forall₂.cons hy ((mapM_option_eq_some_iff f xs zs).mp hzs)
    · intro h
      cases h with
      | cons hy hzs =>
        exact ⟨_, hy, _, (mapM_option_eq_some_iff f xs _).mpr hzs, rfl⟩

private lemma mapM_option_isSome_iff {α β : Type*} (f : α → Option β) :
    ∀ xs : List α, (xs.mapM f).isSome ↔ ∀ x ∈ xs, (f x).isSome
  | [] => by simp only [List.mapM_nil, pure, Option.isSome_some, List.not_mem_nil, false_implies,
      implies_true]
  | x :: xs => by
    simp only [List.mapM_cons, bind, pure, List.mem_cons, forall_eq_or_imp]
    cases hx : f x with
    | none => simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_and]
    | some y =>
      simp only [Option.bind_some, Option.isSome_some, true_and]
      have hbind : ((xs.mapM f).bind fun ys => some (y :: ys)).isSome = (xs.mapM f).isSome := by
        cases xs.mapM f <;> rfl
      rw [hbind]
      exact mapM_option_isSome_iff f xs

private lemma forall₂_getElem {α β : Type*} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
      ∀ {i : ℕ} (hx : i < xs.length) (hy : i < ys.length), R xs[i] ys[i]
  | _, _, List.Forall₂.nil, _, hx, _ => absurd hx (Nat.not_lt_zero _)
  | _, _, List.Forall₂.cons hxy _, 0, _, _ => hxy
  | _, _, List.Forall₂.cons _ htail, _ + 1, hx, hy =>
    forall₂_getElem htail (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

/-- If `Algorithm.secondaryEdges adj M = some E`, then `E` matches `M` entry by entry with
`IsSecondaryEdge adj`. -/
theorem secondaryEdges_eq_some_forall₂ {adj : List (List ℕ)} {M E : List (ℕ × ℕ)}
    (h : Algorithm.secondaryEdges adj M = some E) :
    List.Forall₂ (IsSecondaryEdge adj) M E := by
  have h' := (mapM_option_eq_some_iff _ M E).mp h
  refine h'.imp ?_
  intro pt e he
  simp only [Option.map_eq_some_iff] at he
  obtain ⟨q, hq, rfl⟩ := he
  have hqdec := List.find?_some hq
  exact ⟨rfl, List.mem_of_find?_eq_some hq, decide_eq_true_iff.mp hqdec⟩

/-- If `Algorithm.secondaryEdges adj M = some E`, then `E.length = M.length`. -/
theorem secondaryEdges_eq_some_length {adj : List (List ℕ)} {M E : List (ℕ × ℕ)}
    (h : Algorithm.secondaryEdges adj M = some E) : E.length = M.length :=
  (secondaryEdges_eq_some_forall₂ h).length_eq.symm

/-- Indexed specification of `Algorithm.secondaryEdges adj M = some E`. -/
theorem secondaryEdges_eq_some_getElem {adj : List (List ℕ)} {M E : List (ℕ × ℕ)}
    (h : Algorithm.secondaryEdges adj M = some E) {i : ℕ} (hi : i < M.length) :
    IsSecondaryEdge adj M[i] (E[i]'(secondaryEdges_eq_some_length h ▸ hi)) :=
  forall₂_getElem (secondaryEdges_eq_some_forall₂ h) hi (secondaryEdges_eq_some_length h ▸ hi)

/-- Graph-level edge produced by `Algorithm.secondaryEdges` in `graphOf adj`. -/
theorem secondaryEdges_eq_some_graphOf {adj : List (List ℕ)} {M E : List (ℕ × ℕ)}
    (hlt : ∀ l ∈ adj, ∀ w ∈ l, w < adj.length)
    (h : Algorithm.secondaryEdges adj M = some E) {i : ℕ} (hi : i < M.length)
    (hp : M[i].1 < adj.length) :
    ∃ hq : (E[i]'(secondaryEdges_eq_some_length h ▸ hi)).2 < adj.length,
      (graphOf adj).Adj ⟨M[i].1, hp⟩ ⟨(E[i]'(secondaryEdges_eq_some_length h ▸ hi)).2, hq⟩ ∧
        (E[i]'(secondaryEdges_eq_some_length h ▸ hi)).2 ≠ M[i].2 := by
  have hspec := secondaryEdges_eq_some_getElem h hi
  have hrow_mem : adj.getD M[i].1 [] ∈ adj := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
    exact List.getElem_mem hp
  exact ⟨hlt _ hrow_mem _ hspec.mem_adj, hspec.mem_adj, hspec.snd_ne⟩

/-- Graph-level edge produced by `Algorithm.secondaryEdges` in `liveGraph adj live`. -/
theorem secondaryEdges_eq_some_liveGraph {adj : List (List ℕ)} {live : List ℕ} {M E : List (ℕ × ℕ)}
    (hlt : ∀ l ∈ adj, ∀ w ∈ l, w < adj.length) (hlive : IsLiveAdj adj live)
    (h : Algorithm.secondaryEdges adj M = some E) {i : ℕ} (hi : i < M.length)
    (hp : M[i].1 < adj.length) (hpl : M[i].1 ∈ live) :
    ∃ (hq : (E[i]'(secondaryEdges_eq_some_length h ▸ hi)).2 < adj.length)
      (hql : (E[i]'(secondaryEdges_eq_some_length h ▸ hi)).2 ∈ live),
      (liveGraph adj live).Adj ⟨⟨M[i].1, hp⟩, hpl⟩
        ⟨⟨(E[i]'(secondaryEdges_eq_some_length h ▸ hi)).2, hq⟩, hql⟩ ∧
        (E[i]'(secondaryEdges_eq_some_length h ▸ hi)).2 ≠ M[i].2 := by
  have hspec := secondaryEdges_eq_some_getElem h hi
  have hrow_mem : adj.getD M[i].1 [] ∈ adj := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
    exact List.getElem_mem hp
  exact ⟨hlt _ hrow_mem _ hspec.mem_adj, hlive.mem_live_getD hspec.mem_adj, hspec.mem_adj,
    hspec.snd_ne⟩

/-- `Algorithm.secondaryEdges adj M` is `some` iff every pair `(p, t) ∈ M` has an out-neighbour
of `p` different from `t`. -/
theorem secondaryEdges_isSome_iff (adj : List (List ℕ)) (M : List (ℕ × ℕ)) :
    (Algorithm.secondaryEdges adj M).isSome ↔ ∀ pt ∈ M, ∃ q ∈ adj.getD pt.1 [], q ≠ pt.2 := by
  unfold Algorithm.secondaryEdges
  rw [mapM_option_isSome_iff]
  refine forall₂_congr fun pt _ => ?_
  simp only [Option.isSome_map, List.find?_isSome, decide_eq_true_eq]

private lemma exists_adj_ne_of_two_le_outDegree {adj : List (List ℕ)} {p : Fin adj.length}
    (hdeg : 2 ≤ outDegree (graphOf adj) p) (t : ℕ) :
    ∃ q ∈ adj.getD p [], q ≠ t := by
  by_contra h
  push Not at h
  have hsub : {w : Fin adj.length | (graphOf adj).Adj p w} ⊆
      {w : Fin adj.length | (w : ℕ) = t} := fun w hw => h w hw
  have hle : outDegree (graphOf adj) p ≤ 1 := by
    unfold outDegree
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_le_one_iff (Set.toFinite _)).mpr fun ha hb => Fin.ext (ha.trans hb.symm))
  omega

/-- `Algorithm.secondaryEdges adj M` is `some` whenever every matched `p_i` has out-degree at
least two in `graphOf adj`. -/
theorem secondaryEdges_isSome_of_two_le_outDegree {adj : List (List ℕ)} {M : List (ℕ × ℕ)}
    (hdeg : ∀ pt ∈ M, ∃ hp : pt.1 < adj.length, 2 ≤ outDegree (graphOf adj) ⟨pt.1, hp⟩) :
    (Algorithm.secondaryEdges adj M).isSome := by
  rw [secondaryEdges_isSome_iff]
  intro pt hpt
  obtain ⟨hp, h2⟩ := hdeg pt hpt
  exact exists_adj_ne_of_two_le_outDegree h2 pt.2

/-- `Algorithm.secondaryEdges adj M` is `some` whenever every matched `p_i` has out-degree at
least two in `liveGraph adj live`. -/
theorem secondaryEdges_isSome_of_two_le_outDegree_liveGraph {adj : List (List ℕ)} {live : List ℕ}
    {M : List (ℕ × ℕ)} (hlive : IsLiveAdj adj live)
    (hdeg : ∀ pt ∈ M, ∃ (hp : pt.1 < adj.length) (hpl : pt.1 ∈ live),
      2 ≤ outDegree (liveGraph adj live) ⟨⟨pt.1, hp⟩, hpl⟩) :
    (Algorithm.secondaryEdges adj M).isSome := by
  apply secondaryEdges_isSome_of_two_le_outDegree
  intro pt hpt
  obtain ⟨hp, hpl, h2⟩ := hdeg pt hpt
  rw [outDegree_liveGraph hlive] at h2
  exact ⟨hp, h2⟩

end SecondaryEdges

end Papers.arxiv_2608_30945

end
