/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Structured
public import Papers.arxiv_2608_30945.Algorithm.GLWeightedPartition
public import Papers.arxiv_2608_30945.Assign.MinCostSplit
public import Papers.arxiv_2608_30945.RAM.Bridge.AsymptoticsFlow
public import Papers.arxiv_2608_30945.RAM.Bridge.SplitCost
public import Papers.arxiv_2608_30945.RAM.Essential.Layout
public import Papers.arxiv_2608_30945.RAM.Lib.NumDefs
public import Papers.arxiv_2608_30945.RAM.Weighted.Layout

import Mathlib.Data.Finset.Card
import Papers.arxiv_2608_30945.Bridge.Iso
import Papers.arxiv_2608_30945.Bridge.LiveGraph
import Papers.arxiv_2608_30945.Flow.EssentialSpec
import Papers.arxiv_2608_30945.RAM.Bridge.Essential
import Papers.arxiv_2608_30945.RAM.Ops.AliveFlags

/-!
# Shared definitions, compacted live graphs, and callee interfaces for safe-edge removal

This file supplies the mathematical definitions, memory predicates, and subroutine interfaces used
by `RAM/SafeEdge/Compact.lean`, `RAM/SafeEdge/Criticality.lean`, `RAM/SafeEdge/StateOps.lean`, and
`RAM/SafeEdge/Routine.lean` to implement Algorithm 4, lines 15–21 (`GLWState.removeSafeEdgeWith`)
on the word RAM.

## Main contents

* **Compacted live graph (`compactAdj`, `compactTerminals`)**: renumbers the live vertices
  `S.alive` to `0, …, |S.alive| - 1` so that every essential-terminals flow call operates on a
  graph with `n' = |S.alive|` vertices and `m' = numEdges S.adj` edges, meeting
  `CompactEssentialFlowSize` in Proposition 5.9. Proves graph validity, arc-deletion commutation,
  equivalence with `Algorithm.isEssential` and `Algorithm.isCritical`, exact list equality
  `flowEssentialOracle F = Algorithm.essentialTerminals`, and `CompactEssentialFlowSize`.
* **Memory predicates**: `HoldsPairs` (interleaved `(a_i, b_i)` arrays), `HoldsEssTable` (`nt × k`
  essentiality flags), `HoldsEssDelTable` (`eLen × nt × k` post-deletion essentiality flags),
  `HoldsCrtTable` (`nt × k` criticality costs), and `HoldsPosTable` (`nt × k` positivity flags for
  a split-assignment `α`), together with memory frame lemmas.
* **Subroutine interfaces**: `EssCallee` / `EssCalleeSpec` (Proposition 3.2 essential-terminals
  routine) and `SplitCallee` / `SplitCalleeSpec` (Proposition 3.6 minimum-cost split-assignment
  routine), separated into data and `Prop` structures.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.SafeEdge

open Cslib.WordRAM
open Papers.arxiv_2608_30945.RAM
open Papers.arxiv_2608_30945.RAM.Lib
open Papers.arxiv_2608_30945.RAM.Weighted

/-! ## Compacted live graph -/

/-- The live subgraph of `adj` with vertices `alive` renumbered to `0, …, alive.length - 1`:
row `i` lists `alive.idxOf w` for each out-neighbour `w` of `alive[i]`. -/
@[expose] def compactAdj (adj : List (List ℕ)) (alive : List ℕ) : List (List ℕ) :=
  alive.map fun u => (adj.getD u []).map (alive.idxOf ·)

/-- The terminals `ts` renumbered to their positions in `alive`. -/
@[expose] def compactTerminals (alive ts : List ℕ) : List ℕ :=
  ts.map (alive.idxOf ·)

/-- `compactAdj adj alive` has length `alive.length`. -/
theorem compactAdj_length (adj : List (List ℕ)) (alive : List ℕ) :
    (compactAdj adj alive).length = alive.length :=
  List.length_map _

/-- `compactTerminals alive ts` has length `ts.length`. -/
theorem compactTerminals_length (alive ts : List ℕ) :
    (compactTerminals alive ts).length = ts.length :=
  List.length_map _

/-- Row `i` of `compactAdj adj alive` is `(adj.getD alive[i] []).map (alive.idxOf ·)`. -/
theorem compactAdj_getElem {adj : List (List ℕ)} {alive : List ℕ} {i : ℕ} (hi : i < alive.length) :
    (compactAdj adj alive)[i]'(by rw [compactAdj_length]; exact hi) =
      (adj.getD alive[i] []).map (alive.idxOf ·) := by
  simp only [compactAdj, List.getElem_map]

/-- `getD` on `compactAdj adj alive` at `i < alive.length`. -/
theorem compactAdj_getD {adj : List (List ℕ)} {alive : List ℕ} {i : ℕ} (hi : i < alive.length) :
    (compactAdj adj alive).getD i [] = (adj.getD alive[i] []).map (alive.idxOf ·) := by
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [compactAdj_length]; exact hi), Option.getD_some,
    compactAdj_getElem hi]

/-- Helper: summing `f` over a duplicate-free list `l ⊆ Finset.range n` when `f` vanishes outside
`l` equals summing `f` over `List.range n`. -/
private theorem sum_map_eq_sum_range_of_zero_outside {l : List ℕ} {n : ℕ} (hnd : l.Nodup)
    (hlt : ∀ u ∈ l, u < n) (f : ℕ → ℕ) (hzero : ∀ u < n, u ∉ l → f u = 0) :
    (l.map f).sum = ((List.range n).map f).sum := by
  rw [← List.sum_toFinset _ hnd, ← List.sum_toFinset _ List.nodup_range]
  refine Finset.sum_subset ?_ ?_
  · intro u hu
    exact List.mem_toFinset.mpr (List.mem_range.mpr (hlt u (List.mem_toFinset.mp hu)))
  · intro u hu hnot
    exact hzero u (List.mem_range.mp (List.mem_toFinset.mp hu))
      (fun h => hnot (List.mem_toFinset.mpr h))

/-- Under `IsLiveAdj adj alive` with `alive.Nodup` and `alive < adj.length`, the edge count of
`compactAdj adj alive` equals `Algorithm.numEdges adj`. -/
theorem edgeCount_compactAdj {adj : List (List ℕ)} {alive : List ℕ}
    (hlive : IsLiveAdj adj alive) (hnd : alive.Nodup) (hlt : ∀ u ∈ alive, u < adj.length) :
    edgeCount (compactAdj adj alive) = Algorithm.numEdges adj := by
  have h1 : edgeCount (compactAdj adj alive) =
      (alive.map fun u => (adj.getD u []).length).sum := by
    simp only [edgeCount, compactAdj, List.map_map, Function.comp_def, List.length_map]
  have h2 : ((List.range adj.length).map fun u => (adj.getD u []).length).sum =
      Algorithm.numEdges adj := by
    unfold Algorithm.numEdges
    congr 1
    refine List.ext_getElem (by simp only [List.length_map, List.length_range]) fun u hu _ => ?_
    simp only [List.length_map, List.length_range] at hu
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hu, Option.getD_some]
  rw [h1, ← h2]
  exact sum_map_eq_sum_range_of_zero_outside hnd hlt (fun u => (adj.getD u []).length)
    fun u _ hnot => by rw [hlive.dead_empty u hnot]; rfl

/-- `l.idxOf` is injective on elements of `l`. -/
theorem idxOf_inj_on {l : List ℕ} {a b : ℕ} (ha : a ∈ l) (hb : b ∈ l)
    (heq : l.idxOf a = l.idxOf b) : a = b := by
  have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
  have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)
  rw [← h1, ← h2]
  congr 1

/-- Prefix sum of a mapped list is at most the total sum. -/
theorem sum_map_take_le {α : Type*} (l : List α) (f : α → ℕ) (i : ℕ) :
    ((l.take i).map f).sum ≤ (l.map f).sum := by
  have hsp := (List.take_append_drop i l).symm
  conv_rhs => rw [hsp]
  rw [List.map_append, List.sum_append]
  omega

/-- Row/column decomposition of a flattened matrix index `c < ntLen * k`. -/
theorem cell_div_mod {ntLen k c : ℕ} (hc : c < ntLen * k) :
    c / k < ntLen ∧ c % k < k ∧ (c / k) * k + c % k = c := by
  have hk : 0 < k := by
    by_contra h
    have h0 : k = 0 := by omega
    rw [h0, Nat.mul_zero] at hc; omega
  refine ⟨Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]), Nat.mod_lt c hk, ?_⟩
  rw [Nat.mul_comm]; exact Nat.div_add_mod c k

/-- `(compactAdj adj alive, compactTerminals alive ts)` satisfies `GraphValid` whenever
`(adj, alive, ts)` meets the live-graph invariants. -/
theorem graphValid_compactAdj {adj : List (List ℕ)} {alive ts : List ℕ}
    (hlive : IsLiveAdj adj alive)
    (hts_nd : ts.Nodup) (hts_sub : ∀ t ∈ ts, t ∈ alive)
    (hts_empty : ∀ t ∈ ts, adj.getD t [] = []) :
    GraphValid (compactAdj adj alive) (compactTerminals alive ts) where
  adj_lt := by
    intro row hrow x hx
    rw [compactAdj_length]
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hrow
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    exact List.idxOf_lt_length_of_mem (hlive.mem_live_getD hw)
  terminals_nodup := by
    refine List.Nodup.map_on (fun a ha b hb heq =>
      idxOf_inj_on (hts_sub a ha) (hts_sub b hb) heq) hts_nd
  terminals_lt := by
    intro x hx
    rw [compactAdj_length]
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    exact List.idxOf_lt_length_of_mem (hts_sub t ht)
  terminals_sink := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    have hi : alive.idxOf t < alive.length := List.idxOf_lt_length_of_mem (hts_sub t ht)
    rw [compactAdj_getD hi, List.getElem_idxOf hi, hts_empty t ht, List.map_nil]

/-- Deleting an arc `(a, b)` commutes with `compactAdj` when `a, b ∈ alive` and `IsLiveAdj`. -/
theorem compactAdj_deleteArc_eq {adj : List (List ℕ)} {alive : List ℕ} {a b : ℕ}
    (hlive : IsLiveAdj adj alive) (hnd : alive.Nodup) (hlt : ∀ u ∈ alive, u < adj.length)
    (ha : a ∈ alive) (hb : b ∈ alive) :
    compactAdj (Algorithm.deleteArc adj a b) alive =
      Algorithm.deleteArc (compactAdj adj alive) (alive.idxOf a) (alive.idxOf b) := by
  have hlen : (compactAdj (Algorithm.deleteArc adj a b) alive).length =
      (Algorithm.deleteArc (compactAdj adj alive) (alive.idxOf a) (alive.idxOf b)).length := by
    rw [compactAdj_length, Algorithm.length_deleteArc, compactAdj_length]
  dsimp only [Algorithm.deleteArc] at hlen ⊢
  refine List.ext_getElem hlen fun i hi _ => ?_
  have hi' : i < alive.length := by rw [compactAdj_length] at hi; exact hi
  rw [compactAdj_getElem hi', List.getElem_modify, compactAdj_getElem hi']
  have hu_lt : alive[i] < adj.length := hlt alive[i] (List.getElem_mem hi')
  have hu_mod : alive[i] < (adj.modify a fun row => row.filter (· ≠ b)).length := by
    rw [List.length_modify]; exact hu_lt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_mod, Option.getD_some,
    List.getElem_modify]
  have hiff : alive.idxOf a = i ↔ a = alive[i] := by
    constructor
    · intro h
      have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
      simp only [h] at h1
      exact h1.symm
    · intro h; rw [h, List.Nodup.idxOf_getElem hnd i hi']
  by_cases h : a = alive[i]
  · have h' : alive.idxOf a = i := hiff.mpr h
    have h1 : (adj[alive[i]].filter (· ≠ b)).map (alive.idxOf ·) =
        ((adj.getD alive[i] []).map (alive.idxOf ·)).filter (· ≠ alive.idxOf b) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_lt, Option.getD_some,
        List.filter_map]
      congr 1
      refine List.filter_congr fun w hw => ?_
      have hw_live : w ∈ alive := hlive.mem_live adj[alive[i]] (List.getElem_mem hu_lt) w hw
      simp only [Function.comp_def, decide_eq_decide]
      exact ⟨fun hne heq => hne (idxOf_inj_on hw_live hb heq),
        fun hne heq => hne (heq ▸ rfl)⟩
    rw [ite_eq_left h, ite_eq_left h']
    exact h1
  · have h' : alive.idxOf a ≠ i := fun heq => h (hiff.mp heq)
    simp only [h, h', ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_lt,
      Option.getD_some]

/-- Explicit digraph isomorphism between `graphOf (compactAdj adj alive)` and
`liveGraph adj alive`. -/
private def compactGraphIso {adj : List (List ℕ)} {alive : List ℕ}
    (hlive : IsLiveAdj adj alive) (hnd : alive.Nodup) (hlt : ∀ u ∈ alive, u < adj.length) :
    (graphOf (compactAdj adj alive)).Iso (liveGraph adj alive) where
  toFun i :=
    let hi : i.1 < alive.length := Nat.lt_of_lt_of_eq i.isLt (compactAdj_length adj alive)
    ⟨⟨alive[i.1]'hi, hlt _ (List.getElem_mem hi)⟩, List.getElem_mem hi⟩
  invFun x :=
    ⟨alive.idxOf x.val.val, by rw [compactAdj_length]; exact List.idxOf_lt_length_of_mem x.property⟩
  left_inv i := by
    have hi : i.1 < alive.length := Nat.lt_of_lt_of_eq i.isLt (compactAdj_length adj alive)
    exact Fin.ext (List.Nodup.idxOf_getElem hnd i.1 hi)
  right_inv x := Subtype.ext (Fin.ext (List.getElem_idxOf (List.idxOf_lt_length_of_mem x.2)))
  map_rel_iff' := by
    intro i j
    have hi : i.1 < alive.length := Nat.lt_of_lt_of_eq i.isLt (compactAdj_length adj alive)
    have hj : j.1 < alive.length := Nat.lt_of_lt_of_eq j.isLt (compactAdj_length adj alive)
    dsimp only [graphOf, liveGraph, Equiv.coe_fn_mk]
    rw [compactAdj_getD hi]
    constructor
    · intro hmem
      refine List.mem_map.mpr ⟨alive[j.1]'hj, hmem, ?_⟩
      exact List.Nodup.idxOf_getElem hnd j.1 hj
    · intro hmem
      obtain ⟨w, hw, heq⟩ := List.mem_map.mp hmem
      have hw_live : w ∈ alive := hlive.mem_live_getD hw
      have hweq : w = alive[j.1]'hj := idxOf_inj_on hw_live (List.getElem_mem hj)
        (heq.trans (List.Nodup.idxOf_getElem hnd j.1 hj).symm)
      exact hweq ▸ hw

/-- The image of `terminalSetOf (compactAdj adj alive).length (compactTerminals alive ts)` under
`compactGraphIso` is `liveTerminalSet adj alive ts`. -/
private theorem compactGraphIso_map_terminals {adj : List (List ℕ)} {alive ts : List ℕ}
    (hlive : IsLiveAdj adj alive) (hnd : alive.Nodup) (hlt : ∀ u ∈ alive, u < adj.length)
    (hts_sub : ∀ t ∈ ts, t ∈ alive) :
    (terminalSetOf (compactAdj adj alive).length (compactTerminals alive ts)).map
        (compactGraphIso hlive hnd hlt).toEquiv.toEmbedding =
      liveTerminalSet adj alive ts := by
  ext x
  simp only [Finset.mem_map, terminalSetOf, liveTerminalSet, Finset.mem_filter, Finset.mem_univ,
    true_and, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨t, ht, heq⟩ := List.mem_map.mp hi
    have hi' : i.1 < alive.length := Nat.lt_of_lt_of_eq i.isLt (compactAdj_length adj alive)
    have hteq : t = alive[i.1]'hi' := idxOf_inj_on (hts_sub t ht) (List.getElem_mem hi')
      (heq.trans (List.Nodup.idxOf_getElem hnd i.1 hi').symm)
    simpa only [compactGraphIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk, ← hteq] using ht
  · intro hx
    refine ⟨⟨alive.idxOf x.val.val,
        by rw [compactAdj_length]; exact List.idxOf_lt_length_of_mem x.property⟩,
      List.mem_map.mpr ⟨x.val.val, hx, rfl⟩, ?_⟩
    exact Subtype.ext (Fin.ext (List.getElem_idxOf (List.idxOf_lt_length_of_mem x.2)))

/-- Essentiality in `compactAdj adj alive` agrees with `Algorithm.isEssential adj ts`. -/
theorem isEssential_compactAdj_iff {adj : List (List ℕ)} {alive ts : List ℕ}
    (hlive : IsLiveAdj adj alive) (halive_nd : alive.Nodup)
    (halive_lt : ∀ u ∈ alive, u < adj.length)
    (hts_sub : ∀ t ∈ ts, t ∈ alive)
    (hts_empty : ∀ t ∈ ts, adj.getD t [] = [])
    {t v : ℕ} (ht : t ∈ alive) (hv : v ∈ alive) :
    IsEssential (graphOf (compactAdj adj alive))
        (terminalSetOf (compactAdj adj alive).length (compactTerminals alive ts))
        ⟨alive.idxOf t, by rw [compactAdj_length]; exact List.idxOf_lt_length_of_mem ht⟩
        ⟨alive.idxOf v, by rw [compactAdj_length]; exact List.idxOf_lt_length_of_mem hv⟩ ↔
      Algorithm.isEssential adj ts t v = true := by
  let iso := compactGraphIso hlive halive_nd halive_lt
  have hmap := isEssential_map_iff iso
    (terminalSetOf (compactAdj adj alive).length (compactTerminals alive ts))
    ⟨alive.idxOf t, by rw [compactAdj_length]; exact List.idxOf_lt_length_of_mem ht⟩
    ⟨alive.idxOf v, by rw [compactAdj_length]; exact List.idxOf_lt_length_of_mem hv⟩
  rw [compactGraphIso_map_terminals hlive halive_nd halive_lt hts_sub] at hmap
  rw [← hmap, isEssential_liveGraph_iff hlive hts_sub]
  have ht_val :
      (iso ⟨alive.idxOf t, by rw [compactAdj_length]; exact List.idxOf_lt_length_of_mem ht⟩).1 =
        ⟨t, halive_lt t ht⟩ := Fin.ext (List.getElem_idxOf (List.idxOf_lt_length_of_mem ht))
  have hv_val :
      (iso ⟨alive.idxOf v, by rw [compactAdj_length]; exact List.idxOf_lt_length_of_mem hv⟩).1 =
        ⟨v, halive_lt v hv⟩ := Fin.ext (List.getElem_idxOf (List.idxOf_lt_length_of_mem hv))
  rw [ht_val, hv_val]
  have hadj_lt : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length := fun row hrow u hu =>
    halive_lt u (hlive.mem_live row hrow u hu)
  have hts_lt : ∀ u ∈ ts, u < adj.length := fun u hu => halive_lt u (hts_sub u hu)
  exact (Algorithm.isEssential_iff hadj_lt hts_empty hts_lt ⟨t, halive_lt t ht⟩
    ⟨v, halive_lt v hv⟩).symm

/-- Essentiality in `compactAdj (deleteArc adj a b) alive` agrees with
`Algorithm.isEssential (deleteArc adj a b) ts`. -/
theorem isEssential_compactAdj_deleteArc_iff {adj : List (List ℕ)} {alive ts : List ℕ}
    (hlive : IsLiveAdj adj alive) (halive_nd : alive.Nodup)
    (halive_lt : ∀ u ∈ alive, u < adj.length)
    (hts_sub : ∀ t ∈ ts, t ∈ alive)
    (hts_empty : ∀ t ∈ ts, adj.getD t [] = [])
    (a b : ℕ) {t v : ℕ} (ht : t ∈ alive) (hv : v ∈ alive) :
    IsEssential (graphOf (compactAdj (Algorithm.deleteArc adj a b) alive))
        (terminalSetOf (compactAdj (Algorithm.deleteArc adj a b) alive).length
          (compactTerminals alive ts))
        ⟨alive.idxOf t, by rw [compactAdj_length]; exact List.idxOf_lt_length_of_mem ht⟩
        ⟨alive.idxOf v, by rw [compactAdj_length]; exact List.idxOf_lt_length_of_mem hv⟩ ↔
      Algorithm.isEssential (Algorithm.deleteArc adj a b) ts t v = true :=
  isEssential_compactAdj_iff (hlive.deleteArc a b) halive_nd
    (fun u hu => by rw [Algorithm.length_deleteArc]; exact halive_lt u hu)
    hts_sub (Algorithm.deleteArc_term_no_out hts_empty a b) ht hv

/-- `Algorithm.isCritical adj ts (a, b) v t` holds iff `t` is essential for `v` in the compacted
live graph of `adj` and not essential for `v` in the compacted live graph of `deleteArc adj a b`. -/
theorem isCritical_iff_compactAdj {adj : List (List ℕ)} {alive ts : List ℕ}
    (hlive : IsLiveAdj adj alive) (halive_nd : alive.Nodup)
    (halive_lt : ∀ u ∈ alive, u < adj.length)
    (hts_sub : ∀ t ∈ ts, t ∈ alive)
    (hts_empty : ∀ t ∈ ts, adj.getD t [] = [])
    (a b : ℕ) {t v : ℕ} (ht : t ∈ alive) (hv : v ∈ alive) :
    Algorithm.isCritical adj ts (a, b) v t = true ↔
      IsEssential (graphOf (compactAdj adj alive))
          (terminalSetOf (compactAdj adj alive).length (compactTerminals alive ts))
          ⟨alive.idxOf t, by rw [compactAdj_length]; exact List.idxOf_lt_length_of_mem ht⟩
          ⟨alive.idxOf v, by rw [compactAdj_length]; exact List.idxOf_lt_length_of_mem hv⟩ ∧
      ¬ IsEssential (graphOf (compactAdj (Algorithm.deleteArc adj a b) alive))
          (terminalSetOf (compactAdj (Algorithm.deleteArc adj a b) alive).length
            (compactTerminals alive ts))
          ⟨alive.idxOf t, by rw [compactAdj_length]; exact List.idxOf_lt_length_of_mem ht⟩
          ⟨alive.idxOf v, by rw [compactAdj_length]; exact List.idxOf_lt_length_of_mem hv⟩ := by
  unfold Algorithm.isCritical
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
  rw [isEssential_compactAdj_iff hlive halive_nd halive_lt hts_sub hts_empty ht hv,
    isEssential_compactAdj_deleteArc_iff hlive halive_nd halive_lt hts_sub hts_empty a b ht hv]

/-- `Algorithm.essentialTerminals` satisfies `IsEssentialListOracle`. -/
theorem essentialTerminals_isEssentialListOracle :
    IsEssentialListOracle Algorithm.essentialTerminals where
  nodup _ _ _ hts_nd _ _ := hts_nd.filter _
  subset _ _ _ _ _ _ _ ht := (List.mem_filter.mp ht).1
  mem_iff hadj hterm hts_lt _ hv := Algorithm.essentialTerminals_spec hadj hterm hts_lt hv

/-- On every valid graph with no outgoing edges from terminals, `Algorithm.essentialTerminals`
equals `ts.filter (fun t => Algorithm.isEssential adj ts t v)`. -/
theorem essentialTerminals_eq_filter_isEssential
    {adj : List (List ℕ)} {ts : List ℕ} {v : ℕ}
    (hadj : ∀ row ∈ adj, ∀ u ∈ row, u < adj.length)
    (hterm : ∀ u ∈ ts, adj.getD u [] = [])
    (hts_lt : ∀ u ∈ ts, u < adj.length)
    (hv_lt : v < adj.length) (hv_nt : v ∉ ts) :
    Algorithm.essentialTerminals adj ts v =
      ts.filter (fun t => Algorithm.isEssential adj ts t v) := by
  unfold Algorithm.essentialTerminals
  refine List.filter_congr fun t ht => ?_
  have ht_lt : t < adj.length := hts_lt t ht
  rw [Bool.eq_iff_iff]
  have h1 := Algorithm.essentialTerminals_spec (v := ⟨v, hv_lt⟩) (t := ⟨t, ht_lt⟩)
    hadj hterm hts_lt hv_nt
  unfold Algorithm.essentialTerminals at h1
  simp only [List.mem_filter, ht, true_and] at h1
  rw [h1, ← Algorithm.isEssential_iff hadj hterm hts_lt ⟨t, ht_lt⟩ ⟨v, hv_lt⟩]

/-- Deleting an arc does not increase `Algorithm.numEdges`
(delegates to `RAM.Ops.numEdges_deleteArc_le`). -/
theorem numEdges_deleteArc_le (adj : List (List ℕ)) (a b : ℕ) :
    Algorithm.numEdges (Algorithm.deleteArc adj a b) ≤ Algorithm.numEdges adj :=
  RAM.Ops.numEdges_deleteArc_le adj a b

/-- Every essential-terminal flow instance on `compactAdj (deleteArc adj a b) alive` satisfies
`CompactEssentialFlowSize _ mOrig` whenever `alive.length ≤ 2 * mOrig`, `ts.length ≤ mOrig`,
and `Algorithm.numEdges adj ≤ mOrig`. -/
theorem compactEssentialFlowSize_compactAdj {adj : List (List ℕ)} {alive ts : List ℕ}
    {a b v' mOrig : ℕ}
    (hlive : IsLiveAdj adj alive) (halive_nd : alive.Nodup)
    (halive_lt : ∀ u ∈ alive, u < adj.length)
    (hn' : alive.length ≤ 2 * mOrig) (hk' : ts.length ≤ mOrig)
    (hm' : Algorithm.numEdges adj ≤ mOrig) :
    CompactEssentialFlowSize
      (essentialFlowInstance (compactAdj (Algorithm.deleteArc adj a b) alive)
        (compactTerminals alive ts) v') mOrig := by
  have hdel_le := numEdges_deleteArc_le adj a b
  have hec : edgeCount (compactAdj (Algorithm.deleteArc adj a b) alive) ≤ mOrig := by
    rw [edgeCount_compactAdj (hlive.deleteArc a b) halive_nd
      (fun u hu => by rw [Algorithm.length_deleteArc]; exact halive_lt u hu)]
    omega
  have hsz : EssentialFlowSize
      (essentialFlowInstance (compactAdj (Algorithm.deleteArc adj a b) alive)
        (compactTerminals alive ts) v')
      alive.length (edgeCount (compactAdj (Algorithm.deleteArc adj a b) alive)) ts.length := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [essentialFlowInstance, compactAdj_length, le_refl]
    · rw [essentialFlowInstance_m, compactAdj_length, compactTerminals_length]
      dsimp only [edgeCount]; omega
    · simpa only [compactTerminals_length] using
        essentialFlowInstance_maxCapacity_le (compactAdj (Algorithm.deleteArc adj a b) alive)
          (compactTerminals alive ts) v'
    · exact essentialFlowInstance_maxCost_le _ _ _
  exact hsz.toCompact hn' hec hk'

/-! ## Memory predicates for pairs, essentiality tables, criticality costs, and positivity flags -/

/-- Memory at `base` holds a list of pairs `L : List (ℕ × ℕ)` as `2 * L.length` interleaved words:
`mem (base + 2 * i) = L[i].1` and `mem (base + 2 * i + 1) = L[i].2`. -/
structure HoldsPairs (mem : ℕ → ℕ) (base : ℕ) (L : List (ℕ × ℕ)) : Prop where
  /-- First components at even offsets. -/
  fst : ∀ i (hi : i < L.length), mem (base + 2 * i) = L[i].1
  /-- Second components at odd offsets. -/
  snd : ∀ i (hi : i < L.length), mem (base + 2 * i + 1) = L[i].2

/-- Frame lemma for `HoldsPairs`. -/
theorem HoldsPairs.frame {mem mem' : ℕ → ℕ} {base : ℕ} {L : List (ℕ × ℕ)}
    (h : HoldsPairs mem base L)
    (heq : ∀ a, base ≤ a → a < base + 2 * L.length → mem' a = mem a) :
    HoldsPairs mem' base L where
  fst i hi := (heq _ (by omega) (by omega)).trans (h.fst i hi)
  snd i hi := (heq _ (by omega) (by omega)).trans (h.snd i hi)

/-- Framing `HoldsPairs` below a frontier `fr`. -/
theorem HoldsPairs.of_memUnchangedOutside_left {mem₀ mem : ℕ → ℕ} {base lo hi : ℕ}
    {L : List (ℕ × ℕ)} (h : HoldsPairs mem₀ base L)
    (hf : MemUnchangedOutside mem₀ mem lo hi) (hle : base + 2 * L.length ≤ lo) :
    HoldsPairs mem base L :=
  h.frame fun _ _ ha => hf.eq_of_lt (by omega)

/-- Memory at `base` holds an `nt.length × ts.length` row-major `0/1` table for predicate `P`. -/
structure HoldsEssTable (mem : ℕ → ℕ) (base : ℕ) (nt ts : List ℕ) (P : ℕ → ℕ → Bool) : Prop where
  /-- Cell `base + vi * ts.length + ti` is `1` if `P nt[vi] ts[ti]` else `0`. -/
  entry : ∀ vi (hvi : vi < nt.length) ti (hti : ti < ts.length),
    mem (base + vi * ts.length + ti) = if P nt[vi] ts[ti] then 1 else 0

/-- Frame lemma for `HoldsEssTable`. -/
theorem HoldsEssTable.frame {mem mem' : ℕ → ℕ} {base : ℕ} {nt ts : List ℕ} {P : ℕ → ℕ → Bool}
    (h : HoldsEssTable mem base nt ts P)
    (heq : ∀ a, base ≤ a → a < base + nt.length * ts.length → mem' a = mem a) :
    HoldsEssTable mem' base nt ts P where
  entry vi hvi ti hti := by
    have hlt : vi * ts.length + ti < nt.length * ts.length := by
      have h1 : (vi + 1) * ts.length ≤ nt.length * ts.length := Nat.mul_le_mul_right _ hvi
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    exact (heq _ (by omega) (by omega)).trans (h.entry vi hvi ti hti)

/-- Framing `HoldsEssTable` below a frontier. -/
theorem HoldsEssTable.of_memUnchangedOutside_left {mem₀ mem : ℕ → ℕ} {base lo hi : ℕ}
    {nt ts : List ℕ} {P : ℕ → ℕ → Bool} (h : HoldsEssTable mem₀ base nt ts P)
    (hf : MemUnchangedOutside mem₀ mem lo hi) (hle : base + nt.length * ts.length ≤ lo) :
    HoldsEssTable mem base nt ts P :=
  h.frame fun _ _ ha => hf.eq_of_lt (by omega)

/-- Memory at `base` holds `E.length` consecutive `nt.length × ts.length` `0/1` essentiality
tables, one for each edge `e_i = E[i]`, with slice `i` at `base + i * (nt.length * ts.length)`. -/
structure HoldsEssDelTable (mem : ℕ → ℕ) (base : ℕ) (E : List (ℕ × ℕ)) (nt ts : List ℕ)
    (P : (ℕ × ℕ) → ℕ → ℕ → Bool) : Prop where
  /-- Slice `i` holds the essentiality table for `E[i]`. -/
  slice : ∀ i (hi : i < E.length),
    HoldsEssTable mem (base + i * (nt.length * ts.length)) nt ts (P E[i])

/-- Frame lemma for `HoldsEssDelTable`. -/
theorem HoldsEssDelTable.frame {mem mem' : ℕ → ℕ} {base : ℕ} {E : List (ℕ × ℕ)} {nt ts : List ℕ}
    {P : (ℕ × ℕ) → ℕ → ℕ → Bool} (h : HoldsEssDelTable mem base E nt ts P)
    (heq : ∀ a, base ≤ a → a < base + E.length * (nt.length * ts.length) → mem' a = mem a) :
    HoldsEssDelTable mem' base E nt ts P where
  slice i hi := by
    have hle : (i + 1) * (nt.length * ts.length) ≤ E.length * (nt.length * ts.length) :=
      Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, Nat.one_mul] at hle
    exact (h.slice i hi).frame fun a ha1 ha2 => heq a (by omega) (by omega)

/-- Framing `HoldsEssDelTable` below a frontier. -/
theorem HoldsEssDelTable.of_memUnchangedOutside_left {mem₀ mem : ℕ → ℕ} {base lo hi : ℕ}
    {E : List (ℕ × ℕ)} {nt ts : List ℕ} {P : (ℕ × ℕ) → ℕ → ℕ → Bool}
    (h : HoldsEssDelTable mem₀ base E nt ts P)
    (hf : MemUnchangedOutside mem₀ mem lo hi)
    (hle : base + E.length * (nt.length * ts.length) ≤ lo) :
    HoldsEssDelTable mem base E nt ts P :=
  h.frame fun _ _ ha => hf.eq_of_lt (by omega)

/-- Memory at `base` holds an `nt.length × ts.length` row-major table of natural numbers
`crt nt[vi] ts[ti]`. -/
structure HoldsCrtTable (mem : ℕ → ℕ) (base : ℕ) (nt ts : List ℕ) (crt : ℕ → ℕ → ℕ) : Prop where
  /-- Cell `base + vi * ts.length + ti` holds `crt nt[vi] ts[ti]`. -/
  entry : ∀ vi (hvi : vi < nt.length) ti (hti : ti < ts.length),
    mem (base + vi * ts.length + ti) = crt nt[vi] ts[ti]

/-- Frame lemma for `HoldsCrtTable`. -/
theorem HoldsCrtTable.frame {mem mem' : ℕ → ℕ} {base : ℕ} {nt ts : List ℕ} {crt : ℕ → ℕ → ℕ}
    (h : HoldsCrtTable mem base nt ts crt)
    (heq : ∀ a, base ≤ a → a < base + nt.length * ts.length → mem' a = mem a) :
    HoldsCrtTable mem' base nt ts crt where
  entry vi hvi ti hti := by
    have hlt : vi * ts.length + ti < nt.length * ts.length := by
      have h1 : (vi + 1) * ts.length ≤ nt.length * ts.length := Nat.mul_le_mul_right _ hvi
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    exact (heq _ (by omega) (by omega)).trans (h.entry vi hvi ti hti)

/-- Framing `HoldsCrtTable` below a frontier. -/
theorem HoldsCrtTable.of_memUnchangedOutside_left {mem₀ mem : ℕ → ℕ} {base lo hi : ℕ}
    {nt ts : List ℕ} {crt : ℕ → ℕ → ℕ} (h : HoldsCrtTable mem₀ base nt ts crt)
    (hf : MemUnchangedOutside mem₀ mem lo hi) (hle : base + nt.length * ts.length ≤ lo) :
    HoldsCrtTable mem base nt ts crt :=
  h.frame fun _ _ ha => hf.eq_of_lt (by omega)

/-- Memory at `base` holds an `nt.length × ts.length` positivity table for a split-assignment
matrix `α`: cell `base + vi * ts.length + ti` is positive iff `0 < MaxFlow.entry α nt[vi] ts[ti]`.
-/
structure HoldsPosTable (mem : ℕ → ℕ) (base : ℕ) (nt ts : List ℕ)
    (α : List (List ℕ)) : Prop where
  /-- Positivity at `(vi, ti)` matches `0 < MaxFlow.entry α nt[vi] ts[ti]`. -/
  pos_iff : ∀ vi (hvi : vi < nt.length) ti (hti : ti < ts.length),
    0 < mem (base + vi * ts.length + ti) ↔ 0 < MaxFlow.entry α nt[vi] ts[ti]

/-- Frame lemma for `HoldsPosTable`. -/
theorem HoldsPosTable.frame {mem mem' : ℕ → ℕ} {base : ℕ} {nt ts : List ℕ} {α : List (List ℕ)}
    (h : HoldsPosTable mem base nt ts α)
    (heq : ∀ a, base ≤ a → a < base + nt.length * ts.length → mem' a = mem a) :
    HoldsPosTable mem' base nt ts α where
  pos_iff vi hvi ti hti := by
    have hlt : vi * ts.length + ti < nt.length * ts.length := by
      have h1 : (vi + 1) * ts.length ≤ nt.length * ts.length := Nat.mul_le_mul_right _ hvi
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    rw [heq _ (by omega) (by omega)]
    exact h.pos_iff vi hvi ti hti

/-! ## Subroutine interfaces for Proposition 3.2 and Proposition 3.6 -/

/-- Data of an essential-terminals word-RAM routine (Proposition 3.2 interface): takes a held graph
`HoldsGraph` at `rGraph`, a non-terminal query vertex at `rVertex`, and the frontier at `rFr`;
writes the length-prefixed essential-terminals list at `rOut` and advances `rFr`. -/
structure EssCallee where
  /-- Number of registers used by the routine. -/
  regs : ℕ
  /-- Structured word-RAM code. -/
  code : Code .standard regs
  /-- Input register: base address `g` of `HoldsGraph`. -/
  rGraph : Fin regs
  /-- Input register: query non-terminal vertex `v`. -/
  rVertex : Fin regs
  /-- Input/output register: frontier address `fr`. -/
  rFr : Fin regs
  /-- Output register: address `outAddr` where `outputList` holds the essential terminals of `v`. -/
  rOut : Fin regs
  /-- Upper bound on instruction count for `(adj, ts, v)`. -/
  timeBound : List (List ℕ) → List ℕ → ℕ → ℕ
  /-- Upper bound on frontier growth `fr' - fr` for `(adj, ts, v)`. -/
  memBound : List (List ℕ) → List ℕ → ℕ → ℕ

/-- Correctness and resource specification of an `EssCallee`. -/
structure EssCalleeSpec (EC : EssCallee) : Prop where
  /-- The routine contains no `rand` instruction. -/
  isRandFree : EC.code.IsRandFree
  /-- Input registers `rGraph` and `rVertex` are distinct. -/
  rGraph_ne_rVertex : EC.rGraph ≠ EC.rVertex
  /-- Input registers `rGraph` and `rFr` are distinct. -/
  rGraph_ne_rFr : EC.rGraph ≠ EC.rFr
  /-- Input registers `rVertex` and `rFr` are distinct. -/
  rVertex_ne_rFr : EC.rVertex ≠ EC.rFr
  /-- Execution specification on any valid held graph and non-terminal vertex. -/
  exec : ∀ {w g fr : ℕ} {adj : List (List ℕ)} {ts : List ℕ} {v : ℕ} (x : Data EC.regs),
    2 ≤ w →
    GraphValid adj ts →
    (hv : v < adj.length) → v ∉ ts →
    HoldsGraph x.mem g adj ts →
    g + graphSize adj.length ts.length (edgeCount adj) ≤ fr →
    ZeroAbove x.mem fr →
    x.regs EC.rGraph = g → x.regs EC.rVertex = v → x.regs EC.rFr = fr →
    Fits w (fr + EC.memBound adj ts v) →
    ∃ y l, ExecWithin w EC.code x y (EC.timeBound adj ts v) ∧
      outputList y.mem (y.regs EC.rOut) = l ∧
      l.Nodup ∧
      (∀ t ∈ l, t ∈ ts) ∧
      (∀ t : Fin adj.length, (t : ℕ) ∈ l ↔
        IsEssential (graphOf adj) (terminalSetOf adj.length ts) t ⟨v, hv⟩) ∧
      fr ≤ y.regs EC.rFr ∧
      y.regs EC.rFr ≤ fr + EC.memBound adj ts v ∧
      fr ≤ y.regs EC.rOut ∧
      y.regs EC.rOut + 1 + l.length ≤ y.regs EC.rFr ∧
      MemUnchangedOutside x.mem y.mem fr (y.regs EC.rFr) ∧
      ZeroAbove y.mem (y.regs EC.rFr)

/-- Data of a minimum-cost split-assignment word-RAM routine (Proposition 3.6 interface for
Algorithm 4): takes a held `GLWState` at `rSt`, the non-terminal list at `rNonterm` (length
`rNtLen`), the essentiality table `essG` at `rEssG`, the criticality cost table `crt` at `rCrt`,
and the frontier at `rFr`; outputs `rFeas ∈ {0, 1}`, a positivity table `rPos` when feasible,
and advances `rFr`. -/
structure SplitCallee where
  /-- Number of registers used by the routine. -/
  regs : ℕ
  /-- Structured word-RAM code. -/
  code : Code .standard regs
  /-- Input register: header address `st` of `HoldsState`. -/
  rSt : Fin regs
  /-- Input register: base address of `S.nonterminals`. -/
  rNonterm : Fin regs
  /-- Input register: length `S.nonterminals.length`. -/
  rNtLen : Fin regs
  /-- Input register: base address of the `nt × k` essentiality table for `G`. -/
  rEssG : Fin regs
  /-- Input register: base address of the `nt × k` cost table `crt`. -/
  rCrt : Fin regs
  /-- Input/output register: frontier address `fr`. -/
  rFr : Fin regs
  /-- Output register: `0` if infeasible, `1` if feasible. -/
  rFeas : Fin regs
  /-- Output register: base address of the `nt × k` positivity table for `α` when feasible. -/
  rPos : Fin regs
  /-- Upper bound on instruction count for `(S, crt)`. -/
  timeBound : Algorithm.GLWState → (ℕ → ℕ → ℕ) → ℕ
  /-- Upper bound on frontier growth `fr' - fr` for `(S, crt)`. -/
  memBound : Algorithm.GLWState → (ℕ → ℕ → ℕ) → ℕ

/-- Correctness and resource specification of a `SplitCallee` refining a Lean split-assignment
oracle `A : Algorithm.SplitAssignmentOracle` (such as `flowSplitAssignmentOracle F
(flowEssentialOracle F)`). -/
structure SplitCalleeSpec (SP : SplitCallee) (A : Algorithm.SplitAssignmentOracle) : Prop where
  /-- The routine contains no `rand` instruction. -/
  isRandFree : SP.code.IsRandFree
  /-- All six input registers are pairwise distinct. -/
  inputs_nodup : [SP.rSt, SP.rNonterm, SP.rNtLen, SP.rEssG, SP.rCrt, SP.rFr].Nodup
  /-- Execution specification on a held valid state with precomputed `essG` and `crt` tables. -/
  exec : ∀ {w st ℓ capE fr ntBase essBase crtBase : ℕ}
      {S : Algorithm.GLWState} {crt : ℕ → ℕ → ℕ} (x : Data SP.regs),
    2 ≤ w →
    StateWellFormed S →
    IsValidWState S →
    HoldsState x.mem st ℓ capE fr S →
    Block.HoldsList ntBase S.nonterminals x.mem →
    ntBase + S.nonterminals.length ≤ fr →
    HoldsEssTable x.mem essBase S.nonterminals S.terminals
      (fun v t => Algorithm.isEssential S.adj S.terminals t v) →
    essBase + S.nonterminals.length * S.terminals.length ≤ fr →
    HoldsCrtTable x.mem crtBase S.nonterminals S.terminals crt →
    crtBase + S.nonterminals.length * S.terminals.length ≤ fr →
    (∀ v ∈ S.nonterminals, ∀ t ∈ S.terminals, crt v t ≤ S.alive.length) →
    x.regs SP.rSt = st → x.regs SP.rNonterm = ntBase →
    x.regs SP.rNtLen = S.nonterminals.length → x.regs SP.rEssG = essBase →
    x.regs SP.rCrt = crtBase → x.regs SP.rFr = fr →
    Fits w (fr + SP.memBound S crt) →
    ∃ y, ExecWithin w SP.code x y (SP.timeBound S crt) ∧
      fr ≤ y.regs SP.rFr ∧
      y.regs SP.rFr ≤ fr + SP.memBound S crt ∧
      MemUnchangedOutside x.mem y.mem fr (y.regs SP.rFr) ∧
      ZeroAbove y.mem (y.regs SP.rFr) ∧
      ((A S crt = none ∧ y.regs SP.rFeas = 0) ∨
       (∃ α, A S crt = some α ∧ y.regs SP.rFeas = 1 ∧
         y.regs SP.rPos + S.nonterminals.length * S.terminals.length ≤ y.regs SP.rFr ∧
         HoldsPosTable y.mem (y.regs SP.rPos) S.nonterminals S.terminals α))

end Papers.arxiv_2608_30945.RAM.SafeEdge

end
