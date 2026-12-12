/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Papers.arxiv_2608_30945.Basic.Graph
public import Papers.arxiv_2608_30945.Statement.Relaxed

import CslibFrontier.Algorithms.Lean.MaxFlow.Menger
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Chain
import Mathlib.Data.Set.Card
import Mathlib.Order.Sum.Order

/-!
# Structural properties of `k`-`T`-connected DAGs (Section 6)

This file formalizes the graph-theoretic definitions and structural lemmas of Section 6 of
Hajiaghayi, JafariRaviz, Kaviani and Mohammadkhani (arXiv:2608.30945v1):

* **Definition 6.2** (`IsTopoOrder`, `IsCanonicalTopoOrder`): topological orders and canonical
  topological orders `(V \ T) ≺ t_1 ≺ … ≺ t_k` of a DAG, together with existence
  (`exists_isCanonicalTopoOrder`) when terminals have no outgoing edges.
* **Lemma 6.4** (`lemma_6_4`): a DAG `D` with `|T| = k` is `k`-`T`-connected if and only if every
  non-terminal vertex has out-degree at least `k`.
* **Definition 6.5** (`IsCommonPredecessor`): common predecessors of a pre-terminal and a terminal.
* **Lemma 6.6** (`lemma_6_6`): contracting a pre-terminal `p` into a terminal `t` with `(p, t) ∈ E`
  and no common predecessor preserves acyclicity and `k`-`T`-connectivity.
* **Lemma 6.7** (`lemma_6_7`): in a `k`-`T`-connected DAG with `V \ T ≠ ∅`, every terminal `t`
  has an earliest pre-terminal `p` in a canonical topological order, and contracting `p` into `t`
  preserves acyclicity and `k`-`T`-connectivity.

It also provides small transport lemmas for `removeTerminalOutEdges` and `Digraph.Iso` used by the
correctness proof of `GLDAGPartition` (Lemma 6.8).

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

variable {V : Type*}

/-! ### Definition 6.2: Canonical topological order -/

/-- A linear order `ord` on `V` is a topological order of `G` if every directed arc `(v, u)`
satisfies `v ≺ u` (Definition 6.2). -/
@[expose] def IsTopoOrder (G : Digraph V) (ord : LinearOrder V) : Prop :=
  ∀ ⦃v u : V⦄, G.Adj v u → @LT.lt V ord.toLT v u

/-- A canonical topological order of a DAG `G` with indexed terminals `ts` representing `T`
(Definition 6.2): `ord` is a topological order of `G`, every non-terminal precedes every terminal,
and the terminals appear in the order `ts`. -/
structure IsCanonicalTopoOrder (G : Digraph V) (T : Finset V) (ts : List V)
    (ord : LinearOrder V) : Prop where
  /-- `ord` is a topological order of `G`: `(v, u) ∈ E` implies `v ≺ u`. -/
  isTopoOrder : IsTopoOrder G ord
  /-- Every non-terminal precedes every terminal: `(V \ T) ≺ T`. -/
  nonTerminal_lt_terminal : ∀ ⦃v t : V⦄, v ∉ T → t ∈ T → @LT.lt V ord.toLT v t
  /-- The terminals appear in the order `ts`: `t_1 ≺ t_2 ≺ … ≺ t_k`. -/
  terminals_mono : ∀ ⦃i j : ℕ⦄ (hi : i < ts.length) (hj : j < ts.length),
    i < j → @LT.lt V ord.toLT ts[i] ts[j]

/-- Definition 6.2 (existence): if `G` is acyclic and terminals have no outgoing edges, then a
canonical topological order exists for any duplicate-free listing `ts` of `T`. -/
theorem exists_isCanonicalTopoOrder {G : Digraph V} {T : Finset V} {ts : List V}
    (hacyc : G.IsAcyclic) (hno : ∀ t ∈ T, ∀ w, ¬ G.Adj t w)
    (hnodup : ts.Nodup) (hts : ∀ x, x ∈ ts ↔ x ∈ T) :
    ∃ ord : LinearOrder V, IsCanonicalTopoOrder G T ts ord := by
  classical
  have hsub : (G.induce ({v : V | v ∉ T})).IsAcyclic := hacyc.induce _
  obtain ⟨ordN, hordN⟩ := Digraph.isAcyclic_iff_exists_linearOrder.mp hsub
  let rank : V → ({v : V // v ∉ T} ⊕ₗ ℕ) := fun v =>
    if hv : v ∉ T then toLex (Sum.inl ⟨v, hv⟩) else toLex (Sum.inr (ts.idxOf v))
  have hrank_inj : Function.Injective rank := by
    intro a b hab
    by_cases ha : a ∈ T <;> by_cases hb : b ∈ T
    · simp only [rank, ha, hb, not_true_eq_false, ↓reduceDIte, EmbeddingLike.apply_eq_iff_eq,
        Sum.inr.injEq] at hab
      exact (List.idxOf_inj (l := ts) ((hts a).mpr ha)).mp hab
    · simp only [rank, ha, hb, not_true_eq_false, not_false_eq_true, ↓reduceDIte,
        EmbeddingLike.apply_eq_iff_eq, reduceCtorEq] at hab
    · simp only [rank, ha, hb, not_true_eq_false, not_false_eq_true, ↓reduceDIte,
        EmbeddingLike.apply_eq_iff_eq, reduceCtorEq] at hab
    · simp only [rank, ha, hb, not_false_eq_true, ↓reduceDIte, EmbeddingLike.apply_eq_iff_eq,
        Sum.inl.injEq, Subtype.mk.injEq] at hab
      exact hab
  have hidx : ∀ (i : ℕ) (hi : i < ts.length), ts.idxOf ts[i] = i :=
    fun i hi => hnodup.idxOf_getElem i hi
  let _ : LinearOrder {v : V // v ∉ T} := ordN
  refine ⟨LinearOrder.lift' rank hrank_inj, ?_, ?_, ?_⟩
  · intro v u hvu
    have hv : v ∉ T := fun hvT => hno v hvT u hvu
    -- Unfold the lifted strict order to `Sum.Lex` on `rank`.
    change Sum.Lex (· < ·) (· < ·) (ofLex (rank v)) (ofLex (rank u))
    by_cases hu : u ∈ T
    · simp only [rank, hv, hu, not_false_eq_true, not_true_eq_false, ↓reduceDIte, ofLex_toLex]
      exact Sum.Lex.sep _ _
    · simp only [rank, hv, hu, not_false_eq_true, ↓reduceDIte, ofLex_toLex]
      exact Sum.Lex.inl (hordN (Digraph.induce_adj.mpr hvu))
  · intro v t hv ht
    -- Unfold the lifted strict order to `Sum.Lex` on `rank`.
    change Sum.Lex (· < ·) (· < ·) (ofLex (rank v)) (ofLex (rank t))
    simp only [rank, hv, ht, not_false_eq_true, not_true_eq_false, ↓reduceDIte, ofLex_toLex]
    exact Sum.Lex.sep _ _
  · intro i j hi hj hij
    have hti : ts[i] ∈ T := (hts _).mp (List.getElem_mem hi)
    have htj : ts[j] ∈ T := (hts _).mp (List.getElem_mem hj)
    -- Unfold the lifted strict order to `Sum.Lex` on `rank`.
    change Sum.Lex (· < ·) (· < ·) (ofLex (rank ts[i])) (ofLex (rank ts[j]))
    simp only [rank, hti, htj, not_true_eq_false, ↓reduceDIte, ofLex_toLex]
    refine Sum.Lex.inr ?_
    rw [hidx i hi, hidx j hj]
    exact hij

/-! ### Removing outgoing edges of terminals and isomorphism transport -/

/-- The digraph obtained from `G` by deleting all edges leaving terminals in `T` (Section 2). -/
@[expose] def removeTerminalOutEdges (G : Digraph V) (T : Finset V) : Digraph V where
  Adj a b := a ∉ T ∧ G.Adj a b

/-- `removeTerminalOutEdges G T` is a spanning subdigraph of `G`. -/
theorem removeTerminalOutEdges_le (G : Digraph V) (T : Finset V) :
    removeTerminalOutEdges G T ≤ G :=
  fun _ _ h => h.right

/-- Removing edges out of terminals preserves acyclicity. -/
theorem isAcyclic_removeTerminalOutEdges {G : Digraph V} (h : G.IsAcyclic) (T : Finset V) :
    (removeTerminalOutEdges G T).IsAcyclic :=
  h.anti (removeTerminalOutEdges_le G T)

/-- Every vertex in a chain except possibly the last has an outgoing edge to the next vertex. -/
private theorem isChain_dropLast_adj {r : V → V → Prop} :
    ∀ {p : List V}, p.IsChain r → ∀ x ∈ p.dropLast, ∃ y ∈ p, r x y
  | [], _, _, hx => by simp only [List.dropLast_nil, List.not_mem_nil] at hx
  | [_], _, _, hx => by simp only [List.dropLast_singleton, List.not_mem_nil] at hx
  | a :: b :: t, hchain, x, hx => by
    rw [List.isChain_cons_cons] at hchain
    simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b t), List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact ⟨b, List.mem_cons_of_mem x List.mem_cons_self, hchain.left⟩
    · obtain ⟨y, hy, hxy⟩ := isChain_dropLast_adj hchain.right x hx'
      exact ⟨y, List.mem_cons_of_mem a hy, hxy⟩

/-- A chain whose non-final vertices avoid `T` is a chain in `removeTerminalOutEdges G T`. -/
private theorem isChain_removeTerminalOutEdges {G : Digraph V} {T : Finset V} :
    ∀ {p : List V}, p.IsChain G.Adj → (∀ x ∈ p.dropLast, x ∉ T) →
      p.IsChain (removeTerminalOutEdges G T).Adj
  | [], _, _ => List.IsChain.nil
  | [_], _, _ => List.isChain_singleton _
  | a :: b :: t, hchain, havoid => by
    rw [List.isChain_cons_cons] at hchain ⊢
    have ha : a ∉ T := by
      apply havoid a
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b t), List.mem_cons, true_or]
    have havoid' : ∀ x ∈ (b :: t).dropLast, x ∉ T := fun x hx => by
      apply havoid x
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b t), List.mem_cons]
      exact Or.inr hx
    exact ⟨⟨ha, hchain.left⟩, isChain_removeTerminalOutEdges hchain.right havoid'⟩

/-- Monotonicity of `Digraph.IsDipath` under spanning subdigraph inclusion. -/
private theorem isDipath_mono {G₁ G₂ : Digraph V} (hle : G₁ ≤ G₂) {s t : V} {p : List V}
    (hp : G₁.IsDipath s t p) : G₂.IsDipath s t p := by
  obtain ⟨hnodup, hhead, hlast, hchain⟩ := hp
  exact ⟨hnodup, hhead, hlast, hchain.imp fun _ _ h => hle h⟩

/-- Removing edges out of terminals does not change terminal paths. -/
theorem isTerminalPath_removeTerminalOutEdges_iff (G : Digraph V) (T : Finset V)
    (v t : V) (p : List V) :
    IsTerminalPath (removeTerminalOutEdges G T) T v t p ↔ IsTerminalPath G T v t p := by
  constructor
  · rintro ⟨ht, hp, havoid⟩
    exact ⟨ht, isDipath_mono (removeTerminalOutEdges_le G T) hp, havoid⟩
  · rintro ⟨ht, ⟨hnodup, hhead, hlast, hchain⟩, havoid⟩
    exact ⟨ht, ⟨hnodup, hhead, hlast, isChain_removeTerminalOutEdges hchain havoid⟩, havoid⟩

/-- Removing edges out of terminals does not change terminal connectivity. -/
theorem terminalConnectivity_removeTerminalOutEdges (G : Digraph V) (T : Finset V) (v : V) :
    terminalConnectivity (removeTerminalOutEdges G T) T v = terminalConnectivity G T v := by
  simp only [terminalConnectivity]
  congr 1
  ext r
  constructor <;> rintro ⟨P, hP⟩ <;> refine ⟨P, ?_, hP.ends_ne, hP.eq_of_mem⟩ <;> intro i <;>
    obtain ⟨t, ht⟩ := hP.isTerminalPath i
  · exact ⟨t, (isTerminalPath_removeTerminalOutEdges_iff G T v t (P i)).mp ht⟩
  · exact ⟨t, (isTerminalPath_removeTerminalOutEdges_iff G T v t (P i)).mpr ht⟩

/-- Removing edges out of terminals preserves and reflects `k`-`T`-connectivity. -/
theorem isKTConnected_removeTerminalOutEdges_iff (G : Digraph V) (T : Finset V) (k : ℕ) :
    IsKTConnected (removeTerminalOutEdges G T) T k ↔ IsKTConnected G T k := by
  simp only [IsKTConnected, terminalConnectivity_removeTerminalOutEdges]

/-- Pushing a dipath along a digraph isomorphism produces a dipath. -/
private theorem isDipath_map_of_iso {W : Type*} {G : Digraph V} {H : Digraph W}
    (φ : G.Iso H) {s t : V} {p : List V} (hp : G.IsDipath s t p) :
    H.IsDipath (φ s) (φ t) (p.map φ) := by
  obtain ⟨hnodup, hhead, hlast, hchain⟩ := hp
  refine ⟨hnodup.map φ.injective, ?_, ?_, ?_⟩
  · rw [List.head?_map, hhead, Option.map_some]
  · rw [List.getLast?_map, hlast, Option.map_some]
  · rw [List.isChain_map]
    exact hchain.imp fun _ _ h => φ.map_rel_iff.mpr h

/-- Transporting `IsDisjointTerminalPaths` along a digraph isomorphism. -/
private theorem isDisjointTerminalPaths_map_of_iso {W : Type*} {G : Digraph V} {H : Digraph W}
    (φ : G.Iso H) {T : Finset V} {T' : Finset W}
    (hT : ∀ v, φ v ∈ T' ↔ v ∈ T) {v : V} {r : ℕ} {P : Fin r → List V}
    (hP : IsDisjointTerminalPaths G T v P) :
    IsDisjointTerminalPaths H T' (φ v) (fun i => (P i).map φ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    obtain ⟨t, ht, hdip, havoid⟩ := hP.isTerminalPath i
    refine ⟨φ t, (hT t).mpr ht, isDipath_map_of_iso φ hdip, ?_⟩
    intro x hx
    rw [← List.map_dropLast] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact fun hmem => havoid y hy ((hT y).mp hmem)
  · intro i j hij heq
    rw [List.getLast?_map, List.getLast?_map] at heq
    obtain ⟨ti, _, ⟨_, _, hlasti, _⟩, _⟩ := hP.isTerminalPath i
    obtain ⟨tj, _, ⟨_, _, hlastj, _⟩, _⟩ := hP.isTerminalPath j
    rw [hlasti, hlastj] at heq
    simp only [Option.map_some, Option.some.injEq] at heq
    have hEq := φ.injective heq
    exact hP.ends_ne hij (by rw [hlasti, hlastj, hEq])
  · intro i j hij x hxi hxj
    obtain ⟨a, hai, rfl⟩ := List.mem_map.mp hxi
    obtain ⟨b, hbj, hba⟩ := List.mem_map.mp hxj
    have hab : a = b := φ.injective hba.symm
    subst hab
    exact congrArg φ (hP.eq_of_mem hij a hai hbj)

/-- A digraph isomorphism preserves terminal connectivity. -/
theorem terminalConnectivity_of_iso {W : Type*} {G : Digraph V} {H : Digraph W}
    (φ : G.Iso H) {T : Finset V} {T' : Finset W}
    (hT : ∀ v, φ v ∈ T' ↔ v ∈ T) (v : V) :
    terminalConnectivity H T' (φ v) = terminalConnectivity G T v := by
  simp only [terminalConnectivity]
  congr 1
  ext r
  constructor
  · rintro ⟨P, hP⟩
    have hT_symm : ∀ w, φ.symm w ∈ T ↔ w ∈ T' := fun w => by
      simpa only [RelIso.apply_symm_apply] using (hT (φ.symm w)).symm
    have h := isDisjointTerminalPaths_map_of_iso φ.symm hT_symm hP
    rw [RelIso.symm_apply_apply] at h
    exact ⟨_, h⟩
  · rintro ⟨P, hP⟩
    exact ⟨_, isDisjointTerminalPaths_map_of_iso φ hT hP⟩

/-- A digraph isomorphism mapping `T` onto `T'` preserves `k`-`T`-connectivity. -/
theorem IsKTConnected.of_iso {W : Type*} {G : Digraph V} {H : Digraph W}
    (φ : G.Iso H) {T : Finset V} {T' : Finset W} {k : ℕ}
    (hT : ∀ v, φ v ∈ T' ↔ v ∈ T) (hcard : T'.card = T.card)
    (hconn : IsKTConnected G T k) : IsKTConnected H T' k := by
  refine ⟨hcard.trans hconn.left, ?_⟩
  intro w hw
  have hpre : φ.symm w ∉ T := by
    intro h
    have hw' : φ (φ.symm w) ∈ T' := (hT (φ.symm w)).mpr h
    rw [RelIso.apply_symm_apply] at hw'
    exact hw hw'
  have h1 := terminalConnectivity_of_iso φ hT (φ.symm w)
  rw [RelIso.apply_symm_apply] at h1
  exact h1.trans (hconn.right (φ.symm w) hpre)

/-! ### Helper lemmas on `terminalConnectivity` and dipaths -/

/-- Every vertex-disjoint family of terminal paths has cardinality at most `|T|`. -/
private theorem card_le_of_isDisjointTerminalPaths {G : Digraph V} {T : Finset V} {v : V} {r : ℕ}
    {P : Fin r → List V} (hP : IsDisjointTerminalPaths G T v P) : r ≤ T.card := by
  classical
  have hend : ∀ i : Fin r, ∃ t ∈ T, (P i).getLast? = some t := fun i => by
    obtain ⟨t, ht, ⟨_, _, hlast, _⟩, _⟩ := hP.isTerminalPath i
    exact ⟨t, ht, hlast⟩
  choose f hfT hflast using hend
  have hinj : Function.Injective (fun i : Fin r => (⟨f i, hfT i⟩ : {t // t ∈ T})) := by
    intro i j hij
    by_contra hne
    have hfij : f i = f j := congrArg Subtype.val hij
    exact hP.ends_ne hne (by rw [hflast i, hflast j, hfij])
  simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective _ hinj

/-- The set of cardinalities of vertex-disjoint terminal-path families is bounded above by `|T|`. -/
private theorem bddAbove_terminalPaths (G : Digraph V) (T : Finset V) (v : V) :
    BddAbove {r | ∃ P : Fin r → List V, IsDisjointTerminalPaths G T v P} :=
  ⟨T.card, fun _ ⟨_, hP⟩ => card_le_of_isDisjointTerminalPaths hP⟩

/-- The set of cardinalities of vertex-disjoint terminal-path families is nonempty. -/
private theorem nonempty_terminalPaths (G : Digraph V) (T : Finset V) (v : V) :
    ({r | ∃ P : Fin r → List V, IsDisjointTerminalPaths G T v P}).Nonempty :=
  ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- If `terminalConnectivity G T v = k`, there is an actual family of `k` vertex-disjoint terminal
paths from `v`. -/
private theorem exists_disjointTerminalPaths_of_eq {G : Digraph V} {T : Finset V} {v : V} {k : ℕ}
    (h : terminalConnectivity G T v = k) :
    ∃ P : Fin k → List V, IsDisjointTerminalPaths G T v P := by
  have hmem : terminalConnectivity G T v ∈
      {r | ∃ P : Fin r → List V, IsDisjointTerminalPaths G T v P} :=
    Nat.sSup_mem (nonempty_terminalPaths G T v) (bddAbove_terminalPaths G T v)
  rwa [h] at hmem

/-- `terminalConnectivity G T v ≤ T.card`. -/
private theorem terminalConnectivity_le_card (G : Digraph V) (T : Finset V) (v : V) :
    terminalConnectivity G T v ≤ T.card :=
  csSup_le (nonempty_terminalPaths G T v) (fun _ ⟨_, hP⟩ => card_le_of_isDisjointTerminalPaths hP)

/-- If `x ∈ p` and `p` is an `r`-chain ending at `b`, then `x` reaches `b`. -/
private theorem reflTransGen_of_mem_isChain {r : V → V → Prop} :
    ∀ {p : List V} {x b : V}, x ∈ p → p.getLast? = some b → p.IsChain r →
      Relation.ReflTransGen r x b
  | [], _, _, hx, _, _ => by simp only [List.not_mem_nil] at hx
  | [a], x, b, hx, hlast, _ => by
    simp only [List.mem_singleton] at hx
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hx; subst hlast
    exact Relation.ReflTransGen.refl
  | a :: c :: t, x, b, hx, hlast, hchain => by
    rw [List.isChain_cons_cons] at hchain
    rw [List.getLast?_cons_cons] at hlast
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Relation.ReflTransGen.head hchain.left
        (reflTransGen_of_mem_isChain List.mem_cons_self hlast hchain.right)
    · exact reflTransGen_of_mem_isChain hx' hlast hchain.right

/-- If `x ∈ p` and `p` is an `r`-chain starting at `a`, then `a` reaches `x`. -/
private theorem reflTransGen_head_of_mem_isChain {r : V → V → Prop} :
    ∀ {p : List V} {a x : V}, p.head? = some a → x ∈ p → p.IsChain r →
      Relation.ReflTransGen r a x
  | [], _, _, hhead, _, _ => by simp only [List.head?_nil, reduceCtorEq] at hhead
  | [y], a, x, hhead, hx, _ => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.mem_singleton] at hx
    subst hhead; subst hx
    exact Relation.ReflTransGen.refl
  | y :: z :: t, a, x, hhead, hx, hchain => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    rw [List.isChain_cons_cons] at hchain
    subst hhead
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head hchain.left
        (reflTransGen_head_of_mem_isChain rfl hx' hchain.right)

/-- Appending a vertex `w` adjacent from the end `v` of a dipath in an acyclic digraph gives a
dipath. -/
private theorem isDipath_append_singleton {G : Digraph V} (hacyc : G.IsAcyclic) {u v w : V}
    {p : List V} (hp : G.IsDipath u v p) (hvw : G.Adj v w) :
    G.IsDipath u w (p ++ [w]) := by
  obtain ⟨hnodup, hhead, hlast, hchain⟩ := hp
  have hw_not_mem : w ∉ p := by
    intro hmem
    have hreach : Relation.ReflTransGen G.Adj w v :=
      reflTransGen_of_mem_isChain hmem hlast hchain
    exact hacyc w (Relation.TransGen.tail' hreach hvw)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hnodup, List.nodup_singleton w, fun x hx y hy hxy => ?_⟩
    simp only [List.mem_singleton] at hy
    subst hy; subst hxy
    exact hw_not_mem hx
  · cases p with
    | nil => simp only [List.head?_nil, reduceCtorEq] at hhead
    | cons a t => simpa only [List.cons_append, List.head?_cons] using hhead
  · simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil w []), List.getLast?_singleton]
  · rw [List.isChain_append]
    refine ⟨hchain, List.isChain_singleton w, fun x hx y hy => ?_⟩
    rw [hlast, Option.mem_some_iff] at hx
    simp only [List.head?_cons, Option.mem_some_iff] at hy
    subst hx; subst hy
    exact hvw

/-- Prepending `u` with an arc `G.Adj u a` to a dipath from `a` to `b` in an acyclic digraph gives
a dipath from `u` to `b`. -/
private theorem isDipath_cons_of_acyclic {G : Digraph V} (hacyc : G.IsAcyclic) {u a b : V}
    {q : List V} (hua : G.Adj u a) (hq : G.IsDipath a b q) :
    G.IsDipath u b (u :: q) := by
  obtain ⟨hnodup, hhead, hlast, hchain⟩ := hq
  have hu_not_mem : u ∉ q := by
    intro hmem
    have hreach : Relation.ReflTransGen G.Adj a u :=
      reflTransGen_head_of_mem_isChain hhead hmem hchain
    exact hacyc u (Relation.TransGen.head' hua hreach)
  cases q with
  | nil => simp only [List.head?_nil, reduceCtorEq] at hhead
  | cons x t =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    refine ⟨List.nodup_cons.mpr ⟨hu_not_mem, hnodup⟩, rfl, ?_, ?_⟩
    · rw [List.getLast?_cons_cons]
      exact hlast
    · exact List.isChain_cons_cons.mpr ⟨hua, hchain⟩

/-! ### Lemma 6.4: `k`-`T`-connected DAG -/

/-- Necessity direction of Lemma 6.4: `k` vertex-disjoint terminal paths from a non-terminal `v`
use `k` distinct out-neighbours of `v`. -/
private theorem le_outDegree_of_isKTConnected [Finite V]
    {G : Digraph V} {T : Finset V} {k : ℕ}
    (hconn : IsKTConnected G T k) {v : V} (hv : v ∉ T) : k ≤ outDegree G v := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨P, hP⟩ := exists_disjointTerminalPaths_of_eq (hconn.right v hv)
  have hsecond : ∀ i : Fin k, ∃ w, G.Adj v w ∧ w ∈ P i ∧ w ≠ v := by
    intro i
    obtain ⟨t, ht, ⟨hnodup, hhead, hlast, hchain⟩, _⟩ := hP.isTerminalPath i
    cases hpi : P i with
    | nil => simp only [hpi, List.head?_nil, reduceCtorEq] at hhead
    | cons a rest =>
      simp only [hpi, List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases rest with
      | nil =>
        simp only [hpi, List.getLast?_singleton, Option.some.injEq] at hlast
        exact absurd (hlast ▸ ht) hv
      | cons w tail =>
        rw [hpi, List.isChain_cons_cons] at hchain
        rw [hpi, List.nodup_cons] at hnodup
        refine ⟨w, hchain.left, List.mem_cons_of_mem a List.mem_cons_self,
          fun h => hnodup.left (h ▸ List.mem_cons_self)⟩
  choose f hfadj hfmem hfne using hsecond
  have hinj : Function.Injective (fun i : Fin k => (⟨f i, hfadj i⟩ : {w // G.Adj v w})) := by
    intro i j hij
    by_contra hne
    have hfij : f i = f j := congrArg Subtype.val hij
    exact hfne i (hP.eq_of_mem hne (f i) (hfmem i) (hfij ▸ hfmem j))
  have hle : k ≤ Fintype.card {w // G.Adj v w} := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  rw [outDegree, Set.ncard_eq_toFinset_card', Set.toFinset_card]
  exact hle.trans_eq (Fintype.card_congr (Equiv.refl _))

/-- In a DAG, the maximum vertex of a nonempty finite set `R` under a topological order has no
outgoing edge into `R`. -/
private theorem exists_max_no_adj_of_acyclic {G : Digraph V} (hacyc : G.IsAcyclic)
    {R : Finset V} (hR : R.Nonempty) : ∃ v ∈ R, ∀ w ∈ R, ¬ G.Adj v w := by
  obtain ⟨ord, hord⟩ := Digraph.isAcyclic_iff_exists_linearOrder.mp hacyc
  refine ⟨R.max' hR, max'_mem R hR, fun w hw hvw => ?_⟩
  exact not_lt_of_ge (le_max' R w hw) (hord hvw)

/-- If `Y` separates the out-neighbours of `u ∉ T` from `T` in `G'`, then no dipath from `u` to
`T` avoids `Y.erase u`. -/
private theorem not_mem_T_of_dipath_avoiding_sep [DecidableEq V] {G' : Digraph V} {T Y : Finset V}
    {u v : V} {p : List V} (hu : u ∉ T)
    (hY : G'.IsSeparator {w | G'.Adj u w} (T : Set V) (Y : Set V))
    (hp : G'.IsDipath u v p) (hpS : ∀ z ∈ p, z ∉ Y.erase u) : v ∉ T := by
  intro hvT
  cases hpeq : p with
  | nil =>
    have hhead := hp.right.left
    simp only [hpeq, List.head?_nil, reduceCtorEq] at hhead
  | cons a rest =>
    have hhead := hp.right.left
    simp only [hpeq, List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases rest with
    | nil =>
      have hlast := hp.right.right.left
      simp only [hpeq, List.getLast?_singleton, Option.some.injEq] at hlast
      exact hu (hlast ▸ hvT)
    | cons b tail =>
      have hnodup := hp.left
      have hlast := hp.right.right.left
      have hchain := hp.right.right.right
      rw [hpeq, List.nodup_cons] at hnodup
      rw [hpeq, List.isChain_cons_cons] at hchain
      rw [hpeq, List.getLast?_cons_cons] at hlast
      have hq : G'.IsDipath b v (b :: tail) := ⟨hnodup.right, rfl, hlast, hchain.right⟩
      obtain ⟨z, hz_mem, hzY⟩ := hY hchain.left hvT (b :: tail) hq
      have hzu : z ≠ a := fun h => hnodup.left (h ▸ hz_mem)
      exact hpS z (hpeq ▸ List.mem_cons_of_mem a hz_mem) (mem_erase.mpr ⟨hzu, hzY⟩)

/-- Every separator between the out-neighbours of `u ∉ T` and `T` in `removeTerminalOutEdges G T`
has size at least `k`, following the paper's proof of Lemma 6.4 (take the maximum vertex `v` of the
reachable side `R` in a topological order; all out-neighbours of `v` lie in the separator). -/
private theorem card_ge_of_isSeparator_dag [Finite V]
    {G : Digraph V} {T : Finset V} {k : ℕ}
    (hacyc : G.IsAcyclic) (hdeg : ∀ v, v ∉ T → k ≤ outDegree G v)
    {u : V} (hu : u ∉ T) {Y : Finset V}
    (hY : (removeTerminalOutEdges G T).IsSeparator
      {w | (removeTerminalOutEdges G T).Adj u w} (T : Set V) (Y : Set V)) :
    k ≤ Y.card := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let G' := removeTerminalOutEdges G T
  have hacyc' : G'.IsAcyclic := isAcyclic_removeTerminalOutEdges hacyc T
  let S : Finset V := Y.erase u
  let R : Finset V := univ.filter fun x => ∃ p, G'.IsDipath u x p ∧ ∀ z ∈ p, z ∉ S
  have huR : u ∈ R := by
    refine mem_filter.mpr ⟨mem_univ u, [u], ⟨List.nodup_singleton u, rfl, rfl,
      List.isChain_singleton u⟩, ?_⟩
    intro z hz
    rw [List.mem_singleton.mp hz]
    exact notMem_erase u Y
  obtain ⟨v, hvR, hv_max⟩ := exists_max_no_adj_of_acyclic hacyc' ⟨u, huR⟩
  obtain ⟨p, hp, hpS⟩ := (mem_filter.mp hvR).right
  have hv_not_T : v ∉ T := not_mem_T_of_dipath_avoiding_sep hu hY hp hpS
  have hsub : {w | G.Adj v w} ⊆ (S : Set V) := by
    intro w hvw
    have hvw' : G'.Adj v w := ⟨hv_not_T, hvw⟩
    have hw_not_R : w ∉ R := fun hwR => hv_max w hwR hvw'
    by_contra hwS
    have hpw : G'.IsDipath u w (p ++ [w]) := isDipath_append_singleton hacyc' hp hvw'
    have hpwS : ∀ z ∈ p ++ [w], z ∉ S := fun z hz => by
      rcases List.mem_append.mp hz with hzp | hzw
      · exact hpS z hzp
      · rw [List.mem_singleton.mp hzw]
        exact hwS
    exact hw_not_R (mem_filter.mpr ⟨mem_univ w, p ++ [w], hpw, hpwS⟩)
  calc k ≤ outDegree G v := hdeg v hv_not_T
    _ = {w | G.Adj v w}.ncard := rfl
    _ ≤ (S : Set V).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = S.card := Set.ncard_coe_finset S
    _ ≤ Y.card := card_erase_le

/-- **Lemma 6.4 (`k`-`T`-connected DAG).** Let `D = (V, E)` be a simple DAG with terminals `T`
of cardinality `k`. Then `D` is `k`-`T`-connected if and only if every non-terminal vertex has
out-degree at least `k`. -/
theorem lemma_6_4 [Finite V] (G : Digraph V) (T : Finset V) (k : ℕ)
    (hacyc : G.IsAcyclic) (hT : T.card = k) :
    IsKTConnected G T k ↔ ∀ v, v ∉ T → k ≤ outDegree G v := by
  constructor
  · intro hconn v hv
    exact le_outDegree_of_isKTConnected hconn hv
  · intro hdeg
    refine ⟨hT, fun u hu => le_antisymm ?_ ?_⟩
    · exact (terminalConnectivity_le_card G T u).trans (le_of_eq hT)
    · let G' := removeTerminalOutEdges G T
      have hacyc' : G'.IsAcyclic := isAcyclic_removeTerminalOutEdges hacyc T
      have hsep : ∀ Y : Finset V,
          G'.IsSeparator {w | G'.Adj u w} (T : Set V) (Y : Set V) → k ≤ Y.card :=
        fun _ hY => card_ge_of_isSeparator_dag hacyc hdeg hu hY
      obtain ⟨Q, hQpath, hQdisj⟩ :=
        (Cslib.Algorithms.Lean.MaxFlow.exists_vertexDisjoint_iff_forall_isSeparator
          G' {w | G'.Adj u w} (T : Set V) k).mpr hsep
      have hP : IsDisjointTerminalPaths G T u (fun i => u :: Q i) := by
        refine ⟨?_, ?_, ?_⟩
        · intro i
          obtain ⟨a, ha, b, hb, hq⟩ := hQpath i
          have hdip' : G'.IsDipath u b (u :: Q i) := isDipath_cons_of_acyclic hacyc' ha hq
          have havoid : ∀ x ∈ (u :: Q i).dropLast, x ∉ T := by
            intro x hx
            obtain ⟨y, _, hxy⟩ := isChain_dropLast_adj hdip'.right.right.right x hx
            exact hxy.left
          exact ⟨b, hb, isDipath_mono (removeTerminalOutEdges_le G T) hdip', havoid⟩
        · intro i j hij heq
          obtain ⟨_, _, bi, _, hqi⟩ := hQpath i
          obtain ⟨_, _, bj, _, hqj⟩ := hQpath j
          have hne_i : Q i ≠ [] := fun h => by
            have := hqi.right.left; simp only [h, List.head?_nil, reduceCtorEq] at this
          have hne_j : Q j ≠ [] := fun h => by
            have := hqj.right.left; simp only [h, List.head?_nil, reduceCtorEq] at this
          rw [List.getLast?_cons_of_ne_nil hne_i, List.getLast?_cons_of_ne_nil hne_j,
            hqi.right.right.left, hqj.right.right.left, Option.some.injEq] at heq
          have hbi : bi ∈ Q i := List.mem_of_getLast? hqi.right.right.left
          have hbj : bi ∈ Q j := heq ▸ List.mem_of_getLast? hqj.right.right.left
          exact hQdisj hij hbi hbj
        · intro i j hij x hxi hxj
          rcases List.mem_cons.mp hxi with rfl | hxi'
          · rfl
          · rcases List.mem_cons.mp hxj with rfl | hxj'
            · rfl
            · exact absurd hxj' (hQdisj hij hxi')
      exact le_csSup (bddAbove_terminalPaths G T u) ⟨fun i => u :: Q i, hP⟩

/-! ### Definition 6.5 and Lemma 6.6: Contractibility without a common predecessor -/

/-- A vertex `u` is a common predecessor of a pre-terminal `p` and a terminal `t` in `G` if
`(u, p) ∈ E` and `(u, t) ∈ E` (Definition 6.5). -/
@[expose] def IsCommonPredecessor (G : Digraph V) (p t u : V) : Prop :=
  G.Adj u p ∧ G.Adj u t

/-- Contracting `p` into `t` along an edge `(p, t) ∈ E` preserves acyclicity. -/
private theorem isAcyclic_contract {G : Digraph V} {p t : V}
    (hacyc : G.IsAcyclic) (hpt : G.Adj p t) : (contract G p t).IsAcyclic := by
  obtain ⟨ord, hord⟩ := Digraph.isAcyclic_iff_exists_linearOrder.mp hacyc
  let _ : LinearOrder V := ord
  refine Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, ?_⟩
  intro a b hab
  rcases hab with h | ⟨hbt, hap⟩
  · exact hord h
  · exact Subtype.mk_lt_mk.mpr (lt_trans (hord hap) (hbt ▸ hord hpt))

/-- Contracting `p` into `t` preserves the out-degree of every remaining vertex when `p` and `t`
have no common predecessor. -/
private theorem outDegree_contract_eq [Finite V] {G : Digraph V} {p t : V}
    (htp : t ≠ p) (hno : ∀ u, ¬ IsCommonPredecessor G p t u) (u : {y : V // y ≠ p}) :
    outDegree (contract G p t) u = outDegree G u.1 := by
  classical
  have himg : Subtype.val '' {b : {y : V // y ≠ p} | (contract G p t).Adj u b} =
      if G.Adj u.1 p then insert t ({w : V | G.Adj u.1 w} \ {p}) else {w : V | G.Adj u.1 w} := by
    by_cases hup : G.Adj u.1 p
    · simp only [hup, ↓reduceIte]
      ext w
      constructor
      · rintro ⟨⟨b, hbp⟩, hb, rfl⟩
        rcases hb with h | ⟨rfl, _⟩
        · exact Or.inr ⟨h, hbp⟩
        · exact Or.inl rfl
      · rintro (hwt | ⟨huw, hwp⟩)
        · exact ⟨⟨t, htp⟩, Or.inr ⟨rfl, hup⟩, hwt.symm⟩
        · exact ⟨⟨w, hwp⟩, Or.inl huw, rfl⟩
    · simp only [hup, ↓reduceIte]
      ext w
      constructor
      · rintro ⟨⟨b, _⟩, hb, rfl⟩
        rcases hb with h | ⟨_, hap⟩
        · exact h
        · exact absurd hap hup
      · intro huw
        have hwp : w ≠ p := fun h => hup (h ▸ huw)
        exact ⟨⟨w, hwp⟩, Or.inl huw, rfl⟩
  have hcard : outDegree (contract G p t) u =
      (Subtype.val '' {b : {y : V // y ≠ p} | (contract G p t).Adj u b}).ncard := by
    rw [Set.ncard_image_of_injective _ Subtype.val_injective]
    rfl
  rw [hcard, himg]
  by_cases hup : G.Adj u.1 p
  · simp only [hup, ↓reduceIte]
    have hut : ¬ G.Adj u.1 t := fun h => hno u.1 ⟨hup, h⟩
    have ht_not_mem : t ∉ {w : V | G.Adj u.1 w} \ {p} := fun h => hut h.left
    rw [Set.ncard_insert_of_notMem ht_not_mem (Set.toFinite _),
      Set.ncard_sdiff_singleton_add_one hup (Set.toFinite _)]
    rfl
  · simp only [hup, ↓reduceIte]
    rfl

/-- **Lemma 6.6 (Contractibility of a pre-terminal and a terminal without a common predecessor).**
Let `D = (V, E)` with terminals `T` be a `k`-`T`-connected DAG. If `p ∈ V \ T` and `t ∈ T` satisfy
`(p, t) ∈ E` and `p` and `t` have no common predecessor, then contracting `p` into `t` results in a
`k`-`T`-connected DAG. -/
theorem lemma_6_6 [Finite V] [DecidableEq V] (G : Digraph V) (T : Finset V) (k : ℕ)
    {p t : V} (hacyc : G.IsAcyclic) (hconn : IsKTConnected G T k)
    (hp : p ∉ T) (ht : t ∈ T) (hpt : G.Adj p t)
    (hno : ∀ u, ¬ IsCommonPredecessor G p t u) :
    (contract G p t).IsAcyclic ∧ IsKTConnected (contract G p t) (T.subtype (· ≠ p)) k := by
  have hacyc' : (contract G p t).IsAcyclic := isAcyclic_contract hacyc hpt
  have hcard' : (T.subtype (· ≠ p)).card = k := by
    have hbij : (T.subtype (· ≠ p)).card = T.card := by
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx; exact mem_subtype.mp hx
      · intro a _ b _ hab; exact Subtype.ext hab
      · intro y hy
        exact ⟨⟨y, fun h => hp (h ▸ hy)⟩, mem_subtype.mpr hy, rfl⟩
    exact hbij.trans hconn.left
  refine ⟨hacyc', (lemma_6_4 (contract G p t) (T.subtype (· ≠ p)) k hacyc' hcard').mpr ?_⟩
  intro u hu
  have hu' : u.1 ∉ T := fun h => hu (mem_subtype.mpr h)
  have htp : t ≠ p := fun h => hp (h ▸ ht)
  rw [outDegree_contract_eq htp hno u]
  exact (lemma_6_4 G T k hacyc hconn.left).mp hconn u.1 hu'

/-! ### Lemma 6.7: Existence of a contractible edge for each terminal -/

/-- `p` is the earliest pre-terminal of `t` in `G` with respect to the linear order `ord`. -/
structure IsEarliestPreTerminal (G : Digraph V) (T : Finset V) (ord : LinearOrder V)
    (t p : V) : Prop where
  /-- `p` is a non-terminal. -/
  not_mem : p ∉ T
  /-- `p` has an edge to `t`. -/
  adj : G.Adj p t
  /-- `p` precedes every pre-terminal of `t` under `ord`. -/
  le_of_adj : ∀ q, q ∉ T → G.Adj q t → @LE.le V ord.toLE p q

/-- The penultimate vertex of a terminal path from a non-terminal `x` to a terminal `t` is a
pre-terminal of `t`. -/
private theorem exists_preTerminal_of_isTerminalPath {G : Digraph V} {T : Finset V} {x t : V}
    {q : List V} (hx : x ∉ T) (hq : IsTerminalPath G T x t q) :
    ∃ p, p ∉ T ∧ G.Adj p t := by
  obtain ⟨ht, ⟨_, hhead, hlast, hchain⟩, havoid⟩ := hq
  have hne : q ≠ [] := fun h => by simp only [h, List.head?_nil, reduceCtorEq] at hhead
  have hdrop_ne : q.dropLast ≠ [] := by
    intro hdrop
    have hlen : q.length ≤ 1 := by
      have := congrArg List.length hdrop
      simp only [List.length_dropLast, List.length_nil] at this
      omega
    cases hqeq : q with
    | nil => exact hne hqeq
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [hqeq, List.head?_cons, Option.some.injEq] at hhead
        simp only [hqeq, List.getLast?_singleton, Option.some.injEq] at hlast
        exact hx (hhead ▸ hlast ▸ ht)
      | cons _ _ =>
        simp only [hqeq, List.length_cons] at hlen
        omega
  let p := q.dropLast.getLast hdrop_ne
  have hsplit : q = q.dropLast.dropLast ++ [p, t] := by
    have h1 : q = q.dropLast ++ [t] := by
      have hget : q.getLast hne = t := by
        rw [List.getLast?_eq_some_getLast hne] at hlast
        exact Option.some.inj hlast
      conv_lhs => rw [← List.dropLast_append_getLast hne, hget]
    have h2 : q.dropLast = q.dropLast.dropLast ++ [p] :=
      (List.dropLast_append_getLast hdrop_ne).symm
    conv_lhs => rw [h1, h2, List.append_assoc]
    rfl
  rw [hsplit, List.isChain_append] at hchain
  exact ⟨p, havoid p (List.getLast_mem hdrop_ne),
    (List.isChain_cons_cons.mp hchain.right.left).left⟩

/-- In a `k`-`T`-connected graph with a non-terminal vertex, every terminal `t ∈ T` has an
incoming edge from a non-terminal (first paragraph of Lemma 6.7's proof). -/
private theorem exists_preTerminal_of_isKTConnected
    {G : Digraph V} {T : Finset V} {k : ℕ}
    (hconn : IsKTConnected G T k) (hnon : ∃ x, x ∉ T) {t : V} (ht : t ∈ T) :
    ∃ p, p ∉ T ∧ G.Adj p t := by
  classical
  obtain ⟨x, hx⟩ := hnon
  obtain ⟨P, hP⟩ := exists_disjointTerminalPaths_of_eq (hconn.right x hx)
  have hend : ∀ i : Fin k, ∃ ti ∈ T, (P i).getLast? = some ti := fun i => by
    obtain ⟨ti, hti, ⟨_, _, hlast, _⟩, _⟩ := hP.isTerminalPath i
    exact ⟨ti, hti, hlast⟩
  choose f hfT hflast using hend
  have hinj : Function.Injective (fun i : Fin k => (⟨f i, hfT i⟩ : {y // y ∈ T})) := by
    intro i j hij
    by_contra hne
    have hfij : f i = f j := congrArg Subtype.val hij
    exact hP.ends_ne hne (by rw [hflast i, hflast j, hfij])
  have hbij : Function.Bijective (fun i : Fin k => (⟨f i, hfT i⟩ : {y // y ∈ T})) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj, by simp only [Fintype.card_fin, Fintype.card_coe, hconn.left]⟩
  obtain ⟨i, hi⟩ := hbij.right ⟨t, ht⟩
  obtain ⟨ti, hti, hdip, havoid⟩ := hP.isTerminalPath i
  have hti_eq : ti = t := by
    have := hdip.right.right.left.symm.trans (hflast i)
    simp only [Option.some.injEq] at this
    exact this.trans (congrArg Subtype.val hi)
  rw [hti_eq] at hti hdip
  exact exists_preTerminal_of_isTerminalPath hx ⟨hti, hdip, havoid⟩

/-- **Lemma 6.7 (Existence of a contractible edge for each terminal).** Let `D = (V, E)` be a
`k`-`T`-connected DAG with `V \ T ≠ ∅`, and let `ord` be a canonical topological order. For every
terminal `t ∈ T`, the earliest pre-terminal `p` of `t` exists, and contracting `p` into `t`
preserves acyclicity and `k`-`T`-connectivity. -/
theorem lemma_6_7 [Finite V] [DecidableEq V] (G : Digraph V) (T : Finset V) (ts : List V)
    (ord : LinearOrder V) (k : ℕ)
    (hacyc : G.IsAcyclic) (hconn : IsKTConnected G T k)
    (hord : IsCanonicalTopoOrder G T ts ord) (hnon : ∃ x, x ∉ T) {t : V} (ht : t ∈ T) :
    (∃ p, IsEarliestPreTerminal G T ord t p) ∧
      ∀ p, IsEarliestPreTerminal G T ord t p →
        (contract G p t).IsAcyclic ∧ IsKTConnected (contract G p t) (T.subtype (· ≠ p)) k := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : LinearOrder V := ord
  constructor
  · obtain ⟨p₀, hp₀_not_T, hp₀_adj⟩ := exists_preTerminal_of_isKTConnected hconn hnon ht
    let Pset : Finset V := univ.filter fun q => q ∉ T ∧ G.Adj q t
    have hPne : Pset.Nonempty := ⟨p₀, mem_filter.mpr ⟨mem_univ p₀, hp₀_not_T, hp₀_adj⟩⟩
    let p := Pset.min' hPne
    have hp_mem : p ∈ Pset := min'_mem Pset hPne
    obtain ⟨hp_not_T, hp_adj⟩ := (mem_filter.mp hp_mem).right
    refine ⟨p, hp_not_T, hp_adj, fun q hq hqt => ?_⟩
    exact min'_le Pset q (mem_filter.mpr ⟨mem_univ q, hq, hqt⟩)
  · intro p hp
    have hno : ∀ u, ¬ IsCommonPredecessor G p t u := by
      intro u ⟨hup, hut⟩
      have hult : u < p := hord.isTopoOrder hup
      have hu_not_T : u ∉ T := fun huT =>
        not_lt_of_gt hult (hord.nonTerminal_lt_terminal hp.not_mem huT)
      exact not_lt_of_ge (hp.le_of_adj u hu_not_T hut) hult
    exact lemma_6_6 G T k hacyc hconn hp.not_mem ht hp.adj hno

end Papers.arxiv_2608_30945

end
