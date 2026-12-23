/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Algorithm.GraphOps
public import Papers.arxiv_2608_30945.Bridge.Iso
public import Papers.arxiv_2608_30945.Statement.Instance

/-!
# Graph normalization invariance

Removing self-loops, duplicate out-neighbours, out-of-range entries, and outgoing edges of
terminals (`Algorithm.normalize`) preserves all graph-theoretic notions of Sections 1–5:
terminal connectivity `κ_G(v)`, `k`-`T`-connectivity, essential terminals, flow-essential
assignments, split-assignments, connected partitions, Győri–Lovász partitions, and weighted
partition bounds.

The file first proves invariance on a single vertex type for any two digraphs that agree on
non-loop edges out of non-terminals, then characterizes normalized adjacency lists (`IsNormalized`)
and connects `graphOf (Algorithm.normalize adj ts)` to `graphOf adj`.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

section SameVertexType

variable {V : Type*} {G G' : Digraph V} {T : Finset V}

private lemma mem_dropLast_of_mem_zip_tail :
    ∀ {p : List V} {a b : V}, (a, b) ∈ p.zip p.tail → a ∈ p.dropLast
  | [], _, _, h => by simp only [List.tail_nil, List.zip_nil_right, List.not_mem_nil] at h
  | [_], _, _, h => by simp only [List.tail_cons, List.zip_nil_right, List.not_mem_nil] at h
  | x :: y :: rest, a, b, h => by
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.mem_cons]
    rcases h with ⟨rfl, rfl⟩ | h
    · exact Or.inl rfl
    · exact Or.inr (mem_dropLast_of_mem_zip_tail h)

private lemma ne_of_mem_zip_tail_of_nodup :
    ∀ {p : List V} {a b : V}, p.Nodup → (a, b) ∈ p.zip p.tail → a ≠ b
  | [], _, _, _, h => by simp only [List.tail_nil, List.zip_nil_right, List.not_mem_nil] at h
  | [_], _, _, _, h => by simp only [List.tail_cons, List.zip_nil_right, List.not_mem_nil] at h
  | x :: y :: rest, a, b, hnd, h => by
    rw [List.nodup_cons] at hnd
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact fun heq => hnd.left (heq ▸ List.mem_cons_self)
    · exact ne_of_mem_zip_tail_of_nodup hnd.right h

private lemma ne_last_of_mem_dropLast_of_nodup :
    ∀ {p : List V} {a t : V}, p.Nodup → p.getLast? = some t → a ∈ p.dropLast → a ≠ t
  | [], _, _, _, _, h => by simp only [List.dropLast_nil, List.not_mem_nil] at h
  | [_], _, _, _, _, h => by simp only [List.dropLast_singleton, List.not_mem_nil] at h
  | x :: y :: rest, a, t, hnd, hlast, hmem => by
    rw [List.nodup_cons] at hnd
    rw [List.getLast?_cons_cons] at hlast
    rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · exact fun heq => hnd.left (heq ▸ List.mem_of_getLast? hlast)
    · exact ne_last_of_mem_dropLast_of_nodup hnd.right hlast hmem

/-- Two digraphs agreeing on non-loop arcs leaving non-terminals have the same terminal paths. -/
theorem isTerminalPath_iff_of_adj_nonterm_ne
    (hadj : ∀ u v, u ∉ T → u ≠ v → (G'.Adj u v ↔ G.Adj u v)) {v t : V} {p : List V} :
    IsTerminalPath G' T v t p ↔ IsTerminalPath G T v t p := by
  simp only [IsTerminalPath, Digraph.IsDipath, Digraph.isChain_iff_forall_mem_zip_tail]
  constructor
  · rintro ⟨ht, ⟨hnd, hhead, hlast, hchain⟩, hdrop⟩
    refine ⟨ht, ⟨hnd, hhead, hlast, fun e he => ?_⟩, hdrop⟩
    have h1 : e.1 ∉ T := hdrop e.1 (mem_dropLast_of_mem_zip_tail he)
    have h2 : e.1 ≠ e.2 := ne_of_mem_zip_tail_of_nodup hnd he
    exact (hadj e.1 e.2 h1 h2).mp (hchain e he)
  · rintro ⟨ht, ⟨hnd, hhead, hlast, hchain⟩, hdrop⟩
    refine ⟨ht, ⟨hnd, hhead, hlast, fun e he => ?_⟩, hdrop⟩
    have h1 : e.1 ∉ T := hdrop e.1 (mem_dropLast_of_mem_zip_tail he)
    have h2 : e.1 ≠ e.2 := ne_of_mem_zip_tail_of_nodup hnd he
    exact (hadj e.1 e.2 h1 h2).mpr (hchain e he)

/-- Two digraphs agreeing on non-loop arcs leaving non-terminals have the same disjoint terminal
path families. -/
theorem isDisjointTerminalPaths_iff_of_adj_nonterm_ne
    (hadj : ∀ u v, u ∉ T → u ≠ v → (G'.Adj u v ↔ G.Adj u v)) {v : V} {r : ℕ}
    {P : Fin r → List V} :
    IsDisjointTerminalPaths G' T v P ↔ IsDisjointTerminalPaths G T v P := by
  constructor
  · intro h
    refine ⟨fun i => ?_, h.ends_ne, h.eq_of_mem⟩
    obtain ⟨t, ht⟩ := h.isTerminalPath i
    exact ⟨t, (isTerminalPath_iff_of_adj_nonterm_ne hadj).mp ht⟩
  · intro h
    refine ⟨fun i => ?_, h.ends_ne, h.eq_of_mem⟩
    obtain ⟨t, ht⟩ := h.isTerminalPath i
    exact ⟨t, (isTerminalPath_iff_of_adj_nonterm_ne hadj).mpr ht⟩

/-- Two digraphs agreeing on non-loop arcs leaving non-terminals have the same terminal
connectivity at every vertex. -/
theorem terminalConnectivity_eq_of_adj_nonterm_ne
    (hadj : ∀ u v, u ∉ T → u ≠ v → (G'.Adj u v ↔ G.Adj u v)) (v : V) :
    terminalConnectivity G' T v = terminalConnectivity G T v := by
  unfold terminalConnectivity
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, isDisjointTerminalPaths_iff_of_adj_nonterm_ne hadj]

/-- Two digraphs agreeing on non-loop arcs leaving non-terminals have the same `k`-`T`-connectivity
property. -/
theorem isKTConnected_iff_of_adj_nonterm_ne
    (hadj : ∀ u v, u ∉ T → u ≠ v → (G'.Adj u v ↔ G.Adj u v)) (k : ℕ) :
    IsKTConnected G' T k ↔ IsKTConnected G T k := by
  simp only [IsKTConnected, terminalConnectivity_eq_of_adj_nonterm_ne hadj]

/-- Two digraphs agreeing on non-loop arcs leaving non-terminals have the same essential
terminals. -/
theorem isEssential_iff_of_adj_nonterm_ne [DecidableEq V]
    (hadj : ∀ u v, u ∉ T → u ≠ v → (G'.Adj u v ↔ G.Adj u v)) (t v : V) :
    IsEssential G' T t v ↔ IsEssential G T t v := by
  have hrem : ∀ u w, u ∉ T.erase t → u ≠ w →
      ((removeVertex G' t).Adj u w ↔ (removeVertex G t).Adj u w) := by
    intro u w hu hne
    simp only [removeVertex]
    by_cases hut : u = t
    · simp only [hut, ne_eq, not_true_eq_false, false_and, and_false]
    · have huT : u ∉ T := fun h => hu (mem_erase.mpr ⟨hut, h⟩)
      exact and_congr_left fun _ => hadj u w huT hne
  have h1 := terminalConnectivity_eq_of_adj_nonterm_ne hrem v
  have h2 := terminalConnectivity_eq_of_adj_nonterm_ne hadj v
  constructor
  · intro h
    exact ⟨h.not_mem, h.mem, by rw [← h1, ← h2]; exact h.connectivity_eq⟩
  · intro h
    exact ⟨h.not_mem, h.mem, by rw [h1, h2]; exact h.connectivity_eq⟩

private lemma isConnectedTo_part_iff_of_adj_nonterm_ne
    (hadj : ∀ u v, u ∉ T → u ≠ v → (G'.Adj u v ↔ G.Adj u v))
    {part : V → V} (hself : ∀ t ∈ T, part t = t) {t : V} :
    IsConnectedTo G' {v | part v = t} t ↔ IsConnectedTo G {v | part v = t} t := by
  have step : ∀ {H₁ H₂ : Digraph V},
      (∀ u v, u ∉ T → u ≠ v → (H₁.Adj u v → H₂.Adj u v)) →
      IsConnectedTo H₁ {v | part v = t} t → IsConnectedTo H₂ {v | part v = t} t := by
    intro H₁ H₂ himp hconn u hu
    obtain ⟨p, hp, hpS⟩ := hconn u hu
    obtain ⟨hnd, hhead, hlast, hchain⟩ := hp
    refine ⟨p, ⟨hnd, hhead, hlast, ?_⟩, hpS⟩
    rw [Digraph.isChain_iff_forall_mem_zip_tail] at hchain ⊢
    intro e he
    have hdrop : e.1 ∈ p.dropLast := mem_dropLast_of_mem_zip_tail he
    have hne : e.1 ≠ e.2 := ne_of_mem_zip_tail_of_nodup hnd he
    have hnotT : e.1 ∉ T := by
      intro heT
      have hpart : part e.1 = t := hpS e.1 (List.dropLast_subset p hdrop)
      have heqt : e.1 = t := by rw [← hself e.1 heT, hpart]
      exact ne_last_of_mem_dropLast_of_nodup hnd hlast hdrop heqt
    exact himp e.1 e.2 hnotT hne (hchain e he)
  exact ⟨step fun u v hu hne => (hadj u v hu hne).mp,
    step fun u v hu hne => (hadj u v hu hne).mpr⟩

/-- Two digraphs agreeing on non-loop arcs leaving non-terminals have the same connected
partitions: any path inside a part `V_t` to `t` only uses non-terminal, non-loop arcs. -/
theorem isConnectedPartition_iff_of_adj_nonterm_ne
    (hadj : ∀ u v, u ∉ T → u ≠ v → (G'.Adj u v ↔ G.Adj u v)) (part : V → V) :
    IsConnectedPartition G' T part ↔ IsConnectedPartition G T part := by
  constructor
  · intro h
    exact ⟨h.mem, h.self, fun t ht =>
      (isConnectedTo_part_iff_of_adj_nonterm_ne hadj h.self).mp (h.connected t ht)⟩
  · intro h
    exact ⟨h.mem, h.self, fun t ht =>
      (isConnectedTo_part_iff_of_adj_nonterm_ne hadj h.self).mpr (h.connected t ht)⟩

section Finite

variable [Fintype V] [DecidableEq V]

/-- Two digraphs agreeing on non-loop arcs leaving non-terminals have the same flow-essential
assignments. -/
theorem isFlowEssentialAssignment_iff_of_adj_nonterm_ne
    (hadj : ∀ u v, u ∉ T → u ≠ v → (G'.Adj u v ↔ G.Adj u v)) (c : V → ℕ) (σ : V → V) :
    IsFlowEssentialAssignment G' T c σ ↔ IsFlowEssentialAssignment G T c σ := by
  simp only [IsFlowEssentialAssignment, isEssential_iff_of_adj_nonterm_ne hadj]

/-- Two digraphs agreeing on non-loop arcs leaving non-terminals satisfy the Flow-Essential
Assignment Condition simultaneously. -/
theorem satisfiesFlowEssentialAssignmentCondition_iff_of_adj_nonterm_ne
    (hadj : ∀ u v, u ∉ T → u ≠ v → (G'.Adj u v ↔ G.Adj u v)) (c : V → ℕ) :
    SatisfiesFlowEssentialAssignmentCondition G' T c ↔
      SatisfiesFlowEssentialAssignmentCondition G T c := by
  simp only [SatisfiesFlowEssentialAssignmentCondition,
    isFlowEssentialAssignment_iff_of_adj_nonterm_ne hadj]

/-- Two digraphs agreeing on non-loop arcs leaving non-terminals have the same split-assignment
witnesses. -/
theorem isSplitAssignmentWitness_iff_of_adj_nonterm_ne
    (hadj : ∀ u v, u ∉ T → u ≠ v → (G'.Adj u v ↔ G.Adj u v)) (c w : V → ℕ) (α : V → V → ℕ) :
    IsSplitAssignmentWitness G' T c w α ↔ IsSplitAssignmentWitness G T c w α := by
  constructor
  · intro h
    exact ⟨h.isSplitAssignment, fun v hv t ht hpos =>
      (isEssential_iff_of_adj_nonterm_ne hadj t v).mp (h.isEssential v hv t ht hpos), h.sum_le⟩
  · intro h
    exact ⟨h.isSplitAssignment, fun v hv t ht hpos =>
      (isEssential_iff_of_adj_nonterm_ne hadj t v).mpr (h.isEssential v hv t ht hpos), h.sum_le⟩

/-- Two digraphs agreeing on non-loop arcs leaving non-terminals satisfy the Flow-Essential
Split-Assignment Condition simultaneously. -/
theorem satisfiesSplitAssignmentCondition_iff_of_adj_nonterm_ne
    (hadj : ∀ u v, u ∉ T → u ≠ v → (G'.Adj u v ↔ G.Adj u v)) (c w : V → ℕ) :
    SatisfiesSplitAssignmentCondition G' T c w ↔ SatisfiesSplitAssignmentCondition G T c w := by
  simp only [SatisfiesSplitAssignmentCondition,
    isSplitAssignmentWitness_iff_of_adj_nonterm_ne hadj]

/-- Two digraphs agreeing on non-loop arcs leaving non-terminals have the same Győri–Lovász
partitions. -/
theorem isGLPartition_iff_of_adj_nonterm_ne
    (hadj : ∀ u v, u ∉ T → u ≠ v → (G'.Adj u v ↔ G.Adj u v)) (c : V → ℕ) (part : V → V) :
    IsGLPartition G' T c part ↔ IsGLPartition G T c part := by
  constructor
  · intro h
    exact ⟨(isConnectedPartition_iff_of_adj_nonterm_ne hadj part).mp h.isConnectedPartition,
      h.card_partOf⟩
  · intro h
    exact ⟨(isConnectedPartition_iff_of_adj_nonterm_ne hadj part).mpr h.isConnectedPartition,
      h.card_partOf⟩

/-- Two digraphs agreeing on non-loop arcs leaving non-terminals have the same weighted
partitions satisfying the `c_t + w_max - 1` bound. -/
theorem isWeightedPartition_iff_of_adj_nonterm_ne
    (hadj : ∀ u v, u ∉ T → u ≠ v → (G'.Adj u v ↔ G.Adj u v)) (c w : V → ℕ) (part : V → V) :
    (IsConnectedPartition G' T part ∧
        ∀ t ∈ T, partWeight T w part t ≤ c t + maxWeight T w - 1) ↔
      (IsConnectedPartition G T part ∧
        ∀ t ∈ T, partWeight T w part t ≤ c t + maxWeight T w - 1) := by
  exact and_congr_left fun _ => isConnectedPartition_iff_of_adj_nonterm_ne hadj part

end Finite

end SameVertexType

section NormalizedAdj

/-- An adjacency list `adj` is normalized with respect to the terminal list `ts` (Section 2):
every out-neighbour is a valid vertex `< adj.length`, rows are duplicate-free, there are no
self-loops, and terminals have empty out-neighbour lists. -/
structure IsNormalized (adj : List (List ℕ)) (ts : List ℕ) : Prop where
  /-- Every listed out-neighbour is a valid vertex index. -/
  adj_lt : ∀ l ∈ adj, ∀ w ∈ l, w < adj.length
  /-- Every out-neighbour row is duplicate-free. -/
  nodup : ∀ l ∈ adj, l.Nodup
  /-- No vertex lists itself as an out-neighbour. -/
  loopless : ∀ u < adj.length, u ∉ adj.getD u []
  /-- Terminals have no outgoing edges. -/
  terminals_empty : ∀ t ∈ ts, adj.getD t [] = []

/-- `List.eraseDups` always produces a duplicate-free list. -/
theorem nodup_eraseDups {α : Type*} [BEq α] [LawfulBEq α] : ∀ l : List α, l.eraseDups.Nodup
  | [] => List.nodup_nil
  | a :: as => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · rw [List.mem_eraseDups, List.mem_filter]
      intro h
      simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true] at h
      exact h.right
    · exact nodup_eraseDups (as.filter fun b => !b == a)
termination_by l => l.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ as)

/-- `Algorithm.normalize` preserves the number of vertices. -/
theorem normalize_length (adj : List (List ℕ)) (ts : List ℕ) :
    (Algorithm.normalize adj ts).length = adj.length := by
  simp only [Algorithm.normalize, List.length_mapIdx]

/-- Row `u` of `Algorithm.normalize adj ts` for `u < adj.length`. -/
theorem normalize_getD (adj : List (List ℕ)) (ts : List ℕ) {u : ℕ} (hu : u < adj.length) :
    (Algorithm.normalize adj ts).getD u [] =
      if u ∈ ts then []
      else ((adj.getD u []).filter fun w => w < adj.length ∧ w ≠ u).eraseDups := by
  have hu' : u < (Algorithm.normalize adj ts).length := (normalize_length adj ts).symm ▸ hu
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hu', List.getElem?_eq_getElem hu, Option.getD_some, Option.getD_some]
  simp only [Algorithm.normalize, List.getElem_mapIdx]

/-- `Algorithm.normalize adj ts` satisfies `IsNormalized`. -/
theorem isNormalized_normalize (adj : List (List ℕ)) (ts : List ℕ) :
    IsNormalized (Algorithm.normalize adj ts) ts := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l hl w hw
    rw [normalize_length]
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hl
    have hu' : u < adj.length := (normalize_length adj ts) ▸ hu
    have hrow : (Algorithm.normalize adj ts)[u] = (Algorithm.normalize adj ts).getD u [] := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
    rw [hrow, normalize_getD adj ts hu'] at hw
    split_ifs at hw with hmem
    · simp only [List.not_mem_nil] at hw
    · rw [List.mem_eraseDups, List.mem_filter] at hw
      exact (decide_eq_true_iff.mp hw.right).left
  · intro l hl
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hl
    have hu' : u < adj.length := (normalize_length adj ts) ▸ hu
    have hrow : (Algorithm.normalize adj ts)[u] = (Algorithm.normalize adj ts).getD u [] := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
    rw [hrow, normalize_getD adj ts hu']
    split_ifs
    · exact List.nodup_nil
    · exact nodup_eraseDups _
  · intro u hu
    rw [normalize_length] at hu
    rw [normalize_getD adj ts hu]
    split_ifs
    · exact List.not_mem_nil
    · rw [List.mem_eraseDups, List.mem_filter]
      intro h
      exact (decide_eq_true_iff.mp h.right).right rfl
  · intro t ht
    by_cases hlt : t < adj.length
    · rw [normalize_getD adj ts hlt]
      simp only [ht, ↓reduceIte]
    · rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by rw [normalize_length]; omega)]
      rfl

/-- On a row whose entries are duplicate-free and in range `< adj.length`, the out-degree in
`graphOf adj` equals the row length. -/
theorem outDegree_graphOf_eq_length (adj : List (List ℕ)) (v : Fin adj.length)
    (hlt : ∀ w ∈ adj.getD v [], w < adj.length) (hnodup : (adj.getD v []).Nodup) :
    outDegree (graphOf adj) v = (adj.getD v []).length := by
  unfold outDegree
  have hfin : {w : Fin adj.length | (graphOf adj).Adj v w} =
      (Finset.univ.filter fun w : Fin adj.length => (w : ℕ) ∈ adj.getD v [] :
        Set (Fin adj.length)) := by
    ext w
    simp only [Set.mem_ofPred_eq, graphOf, mem_coe, mem_filter, mem_univ, true_and]
  rw [hfin, Set.ncard_coe_finset]
  have hbij : (Finset.univ.filter fun w : Fin adj.length => (w : ℕ) ∈ adj.getD v []).card =
      (adj.getD v []).toFinset.card := by
    refine Finset.card_bij (fun w _ => (w : ℕ)) ?_ ?_ ?_
    · intro w hw
      rw [mem_filter] at hw
      exact List.mem_toFinset.mpr hw.right
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro w hw
      have hwm : w ∈ adj.getD v [] := List.mem_toFinset.mp hw
      exact ⟨⟨w, hlt w hwm⟩, mem_filter.mpr ⟨mem_univ _, hwm⟩, rfl⟩
  rw [hbij, List.toFinset_card_of_nodup hnodup]

/-- In a normalized adjacency list, `outDegree (graphOf adj) v` equals the length of row `v`. -/
theorem IsNormalized.outDegree_eq_length {adj : List (List ℕ)} {ts : List ℕ}
    (h : IsNormalized adj ts) (v : Fin adj.length) :
    outDegree (graphOf adj) v = (adj.getD v []).length := by
  have hmem : adj.getD v [] ∈ adj := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem v.2, Option.getD_some]
    exact List.getElem_mem v.2
  exact outDegree_graphOf_eq_length adj v (h.adj_lt _ hmem) (h.nodup _ hmem)

/-- The normalized digraph on the same vertex type `Fin adj.length` as `graphOf adj`. -/
@[expose] def normalizedGraph (adj : List (List ℕ)) (ts : List ℕ) : Digraph (Fin adj.length) where
  Adj u v := (v : ℕ) ∈ (Algorithm.normalize adj ts).getD u []

/-- Adjacency in `normalizedGraph adj ts`: non-loop arcs of `graphOf adj` leaving non-terminals. -/
theorem normalizedGraph_adj_iff (adj : List (List ℕ)) (ts : List ℕ) (u v : Fin adj.length) :
    (normalizedGraph adj ts).Adj u v ↔
      u ∉ terminalSetOf adj.length ts ∧ u ≠ v ∧ (graphOf adj).Adj u v := by
  simp only [normalizedGraph, normalize_getD adj ts u.2, terminalSetOf, mem_filter, mem_univ,
    true_and, graphOf]
  split_ifs with hu
  · simp only [List.not_mem_nil, hu, not_true_eq_false, false_and]
  · simp only [List.mem_eraseDups, List.mem_filter, decide_eq_true_eq, v.2, true_and, hu,
      not_false_eq_true, ne_eq, Fin.ext_iff]
    exact ⟨fun ⟨hmem, hne⟩ => ⟨Ne.symm hne, hmem⟩, fun ⟨hne, hmem⟩ => ⟨hmem, Ne.symm hne⟩⟩

/-- Canonical digraph isomorphism between `graphOf (Algorithm.normalize adj ts)` and
`normalizedGraph adj ts`, induced by `finCongr (normalize_length adj ts)`. -/
@[expose] def graphOfNormalizeIso (adj : List (List ℕ)) (ts : List ℕ) :
    (graphOf (Algorithm.normalize adj ts)).Iso (normalizedGraph adj ts) where
  toEquiv := finCongr (normalize_length adj ts)
  map_rel_iff' := by
    intro a b
    rfl

private lemma terminalSetOf_map_finCongr (adj : List (List ℕ)) (ts : List ℕ) :
    (terminalSetOf (Algorithm.normalize adj ts).length ts).map
      (graphOfNormalizeIso adj ts).toEquiv.toEmbedding = terminalSetOf adj.length ts := by
  ext v
  simp only [mem_map_equiv, terminalSetOf, mem_filter, mem_univ, true_and, graphOfNormalizeIso,
    finCongr_symm, finCongr_apply, Fin.val_cast]

private lemma normalizedGraph_adj_nonterm_ne (adj : List (List ℕ)) (ts : List ℕ) :
    ∀ u v : Fin adj.length, u ∉ terminalSetOf adj.length ts → u ≠ v →
      ((normalizedGraph adj ts).Adj u v ↔ (graphOf adj).Adj u v) := by
  intro u v hu hne
  rw [normalizedGraph_adj_iff]
  exact ⟨fun ⟨_, _, hadj⟩ => hadj, fun hadj => ⟨hu, hne, hadj⟩⟩

/-- `graphOf (Algorithm.normalize adj ts)` and `graphOf adj` have the same terminal connectivity
at every vertex (in particular at every non-terminal). -/
theorem terminalConnectivity_graphOf_normalize (adj : List (List ℕ)) (ts : List ℕ)
    (v : Fin (Algorithm.normalize adj ts).length) :
    terminalConnectivity (graphOf (Algorithm.normalize adj ts))
      (terminalSetOf (Algorithm.normalize adj ts).length ts) v =
      terminalConnectivity (graphOf adj) (terminalSetOf adj.length ts)
        (v.cast (normalize_length adj ts)) := by
  have h1 := terminalConnectivity_map (graphOfNormalizeIso adj ts)
    (terminalSetOf (Algorithm.normalize adj ts).length ts) v
  rw [terminalSetOf_map_finCongr] at h1
  rw [← h1]
  exact terminalConnectivity_eq_of_adj_nonterm_ne (normalizedGraph_adj_nonterm_ne adj ts) _

/-- `graphOf (Algorithm.normalize adj ts)` and `graphOf adj` have the same `k`-`T`-connectivity. -/
theorem isKTConnected_graphOf_normalize_iff (adj : List (List ℕ)) (ts : List ℕ) (k : ℕ) :
    IsKTConnected (graphOf (Algorithm.normalize adj ts))
      (terminalSetOf (Algorithm.normalize adj ts).length ts) k ↔
      IsKTConnected (graphOf adj) (terminalSetOf adj.length ts) k := by
  rw [← isKTConnected_map_iff (graphOfNormalizeIso adj ts), terminalSetOf_map_finCongr]
  exact isKTConnected_iff_of_adj_nonterm_ne (normalizedGraph_adj_nonterm_ne adj ts) k

/-- `graphOf (Algorithm.normalize adj ts)` and `graphOf adj` have the same essential terminals. -/
theorem isEssential_graphOf_normalize_iff (adj : List (List ℕ)) (ts : List ℕ)
    (t v : Fin (Algorithm.normalize adj ts).length) :
    IsEssential (graphOf (Algorithm.normalize adj ts))
      (terminalSetOf (Algorithm.normalize adj ts).length ts) t v ↔
      IsEssential (graphOf adj) (terminalSetOf adj.length ts)
        (t.cast (normalize_length adj ts)) (v.cast (normalize_length adj ts)) := by
  rw [← isEssential_map_iff (graphOfNormalizeIso adj ts), terminalSetOf_map_finCongr]
  exact isEssential_iff_of_adj_nonterm_ne (normalizedGraph_adj_nonterm_ne adj ts) _ _

/-- `graphOf (Algorithm.normalize adj ts)` and `graphOf adj` have the same flow-essential
assignments. -/
theorem isFlowEssentialAssignment_graphOf_normalize_iff (adj : List (List ℕ)) (ts : List ℕ)
    (c : Fin adj.length → ℕ) (σ : Fin adj.length → Fin adj.length) :
    IsFlowEssentialAssignment (graphOf (Algorithm.normalize adj ts))
      (terminalSetOf (Algorithm.normalize adj ts).length ts)
      (fun v => c (v.cast (normalize_length adj ts)))
      (fun v => (σ (v.cast (normalize_length adj ts))).cast (normalize_length adj ts).symm) ↔
      IsFlowEssentialAssignment (graphOf adj) (terminalSetOf adj.length ts) c σ := by
  rw [← isFlowEssentialAssignment_map_iff (graphOfNormalizeIso adj ts), terminalSetOf_map_finCongr]
  have hc : (fun v => c (v.cast (normalize_length adj ts))) ∘
      (graphOfNormalizeIso adj ts).symm = c := by
    funext v
    rfl
  have hσ : (fun x => (graphOfNormalizeIso adj ts)
      ((σ (((graphOfNormalizeIso adj ts).symm x).cast (normalize_length adj ts))).cast
        (normalize_length adj ts).symm)) = σ := by
    funext x
    rfl
  rw [hc, hσ]
  exact isFlowEssentialAssignment_iff_of_adj_nonterm_ne (normalizedGraph_adj_nonterm_ne adj ts) c σ

/-- `graphOf (Algorithm.normalize adj ts)` and `graphOf adj` have the same split-assignment
witnesses. -/
theorem isSplitAssignmentWitness_graphOf_normalize_iff (adj : List (List ℕ)) (ts : List ℕ)
    (c w : Fin adj.length → ℕ) (α : Fin adj.length → Fin adj.length → ℕ) :
    IsSplitAssignmentWitness (graphOf (Algorithm.normalize adj ts))
      (terminalSetOf (Algorithm.normalize adj ts).length ts)
      (fun v => c (v.cast (normalize_length adj ts)))
      (fun v => w (v.cast (normalize_length adj ts)))
      (fun u v => α (u.cast (normalize_length adj ts)) (v.cast (normalize_length adj ts))) ↔
      IsSplitAssignmentWitness (graphOf adj) (terminalSetOf adj.length ts) c w α := by
  rw [← isSplitAssignmentWitness_map_iff (graphOfNormalizeIso adj ts), terminalSetOf_map_finCongr]
  have hc : (fun v => c (v.cast (normalize_length adj ts))) ∘
      (graphOfNormalizeIso adj ts).symm = c := by funext v; rfl
  have hw : (fun v => w (v.cast (normalize_length adj ts))) ∘
      (graphOfNormalizeIso adj ts).symm = w := by funext v; rfl
  have hα : (fun x y => α (((graphOfNormalizeIso adj ts).symm x).cast (normalize_length adj ts))
      (((graphOfNormalizeIso adj ts).symm y).cast (normalize_length adj ts))) = α := by
    funext x y; rfl
  rw [hc, hw, hα]
  exact isSplitAssignmentWitness_iff_of_adj_nonterm_ne (normalizedGraph_adj_nonterm_ne adj ts) c w α

/-- `graphOf (Algorithm.normalize adj ts)` and `graphOf adj` have the same connected partitions. -/
theorem isConnectedPartition_graphOf_normalize_iff (adj : List (List ℕ)) (ts : List ℕ)
    (part : Fin adj.length → Fin adj.length) :
    IsConnectedPartition (graphOf (Algorithm.normalize adj ts))
      (terminalSetOf (Algorithm.normalize adj ts).length ts)
      (fun v => (part (v.cast (normalize_length adj ts))).cast (normalize_length adj ts).symm) ↔
      IsConnectedPartition (graphOf adj) (terminalSetOf adj.length ts) part := by
  rw [← isConnectedPartition_map_iff (graphOfNormalizeIso adj ts), terminalSetOf_map_finCongr]
  have hp : (fun x => (graphOfNormalizeIso adj ts)
      ((part (((graphOfNormalizeIso adj ts).symm x).cast (normalize_length adj ts))).cast
        (normalize_length adj ts).symm)) = part := by funext x; rfl
  rw [hp]
  exact isConnectedPartition_iff_of_adj_nonterm_ne (normalizedGraph_adj_nonterm_ne adj ts) part

/-- `graphOf (Algorithm.normalize adj ts)` and `graphOf adj` have the same Győri–Lovász
partitions. -/
theorem isGLPartition_graphOf_normalize_iff (adj : List (List ℕ)) (ts : List ℕ)
    (c : Fin adj.length → ℕ) (part : Fin adj.length → Fin adj.length) :
    IsGLPartition (graphOf (Algorithm.normalize adj ts))
      (terminalSetOf (Algorithm.normalize adj ts).length ts)
      (fun v => c (v.cast (normalize_length adj ts)))
      (fun v => (part (v.cast (normalize_length adj ts))).cast (normalize_length adj ts).symm) ↔
      IsGLPartition (graphOf adj) (terminalSetOf adj.length ts) c part := by
  rw [← isGLPartition_map_iff (graphOfNormalizeIso adj ts), terminalSetOf_map_finCongr]
  have hc : (fun v => c (v.cast (normalize_length adj ts))) ∘
      (graphOfNormalizeIso adj ts).symm = c := by funext v; rfl
  have hp : (fun x => (graphOfNormalizeIso adj ts)
      ((part (((graphOfNormalizeIso adj ts).symm x).cast (normalize_length adj ts))).cast
        (normalize_length adj ts).symm)) = part := by funext x; rfl
  rw [hc, hp]
  exact isGLPartition_iff_of_adj_nonterm_ne (normalizedGraph_adj_nonterm_ne adj ts) c part

/-- `graphOf (Algorithm.normalize adj ts)` and `graphOf adj` have the same partitions satisfying
the weighted bound `partWeight ≤ c_t + w_max - 1`. -/
theorem isWeightedPartition_graphOf_normalize_iff (adj : List (List ℕ)) (ts : List ℕ)
    (c w : Fin adj.length → ℕ) (part : Fin adj.length → Fin adj.length) :
    (IsConnectedPartition (graphOf (Algorithm.normalize adj ts))
        (terminalSetOf (Algorithm.normalize adj ts).length ts)
        (fun v => (part (v.cast (normalize_length adj ts))).cast (normalize_length adj ts).symm) ∧
      ∀ t ∈ terminalSetOf (Algorithm.normalize adj ts).length ts,
        partWeight (terminalSetOf (Algorithm.normalize adj ts).length ts)
          (fun v => w (v.cast (normalize_length adj ts)))
          (fun v => (part (v.cast (normalize_length adj ts))).cast (normalize_length adj ts).symm)
          t ≤ c (t.cast (normalize_length adj ts)) +
            maxWeight (terminalSetOf (Algorithm.normalize adj ts).length ts)
              (fun v => w (v.cast (normalize_length adj ts))) - 1) ↔
      (IsConnectedPartition (graphOf adj) (terminalSetOf adj.length ts) part ∧
        ∀ t ∈ terminalSetOf adj.length ts,
          partWeight (terminalSetOf adj.length ts) w part t ≤
            c t + maxWeight (terminalSetOf adj.length ts) w - 1) := by
  let he := graphOfNormalizeIso adj ts
  have hT := terminalSetOf_map_finCongr adj ts
  have hmax : maxWeight (terminalSetOf (Algorithm.normalize adj ts).length ts)
      (fun v => w (v.cast (normalize_length adj ts))) =
      maxWeight (terminalSetOf adj.length ts) w := by
    rw [← maxWeight_map he.toEquiv, hT]
    rfl
  have hpw : ∀ t : Fin (Algorithm.normalize adj ts).length,
      partWeight (terminalSetOf (Algorithm.normalize adj ts).length ts)
        (fun v => w (v.cast (normalize_length adj ts)))
        (fun v => (part (v.cast (normalize_length adj ts))).cast (normalize_length adj ts).symm) t =
        partWeight (terminalSetOf adj.length ts) w part (t.cast (normalize_length adj ts)) := by
    intro t
    rw [← partWeight_map he.toEquiv, hT]
    rfl
  rw [isConnectedPartition_graphOf_normalize_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h t ht
    have ht' : t.cast (normalize_length adj ts).symm ∈
        terminalSetOf (Algorithm.normalize adj ts).length ts := by
      simpa only [terminalSetOf, mem_filter, mem_univ, true_and, Fin.val_cast] using ht
    have h1 := h (t.cast (normalize_length adj ts).symm) ht'
    have hcast : (t.cast (normalize_length adj ts).symm).cast (normalize_length adj ts) = t := by
      ext
      rfl
    rw [hpw, hmax, hcast] at h1
    exact h1
  · intro h t ht
    rw [hpw, hmax]
    exact h (t.cast (normalize_length adj ts)) (by
      simpa only [terminalSetOf, mem_filter, mem_univ, true_and, Fin.val_cast] using ht)

end NormalizedAdj

end Papers.arxiv_2608_30945

end
