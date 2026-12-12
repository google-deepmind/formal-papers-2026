/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.DAG.Algorithm
public import Papers.arxiv_2608_30945.DAG.Structure
public import Papers.arxiv_2608_30945.Statement.Main

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Papers.arxiv_2608_30945.DAG.TopoSort

/-!
# Loop invariant of `GLDAGPartition` (Lemma 6.8)

This file defines the contracted graph `contractedGraph` and loop invariant `DAGStateInv`
maintained by `glDAGPartition` (`Papers.arxiv_2608_30945.DAG.Algorithm`), proves the base case
`dagStateInv_init`, and provides the step-preservation lemmas used in
`Papers.arxiv_2608_30945.DAG.Correctness` to prove Lemma 6.8.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

/-! ### Small list-update helpers -/

/-- Reading back a list entry updated in bounds gives the new value. -/
theorem dagGetD_set_self {α : Type*} (l : List α) (i : ℕ) (a d : α) (hi : i < l.length) :
    (l.set i a).getD i d = a := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self hi, Option.getD_some]

/-- Reading back a list entry at a different index from an update is unchanged. -/
theorem dagGetD_set_ne {α : Type*} (l : List α) (i j : ℕ) (a d : α) (hne : i ≠ j) :
    (l.set i a).getD j d = l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

/-! ### Specifications of `firstActiveTerminal` and `extractMinUnused` -/

/-- If `firstActiveTerminal remCap = some i`, then `i < remCap.length` and `0 < remCap[i]`. -/
theorem firstActiveTerminal_eq_some {remCap : List ℕ} {i : ℕ}
    (h : firstActiveTerminal remCap = some i) :
    i < remCap.length ∧ 0 < remCap.getD i 0 := by
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  simp only [List.mem_range] at hmem
  simp only [decide_eq_true_eq] at hpred
  exact ⟨hmem, hpred⟩

/-- If `firstActiveTerminal remCap = none`, then every entry of `remCap` is `0`. -/
theorem firstActiveTerminal_eq_none {remCap : List ℕ}
    (h : firstActiveTerminal remCap = none) :
    ∀ i < remCap.length, remCap.getD i 0 = 0 := by
  intro i hi
  have hfalse := List.find?_eq_none.mp h i (List.mem_range.mpr hi)
  simp only [decide_eq_true_eq, not_lt, Nat.le_zero] at hfalse
  exact hfalse

/-- Folding the minimum-rank selector over `l` from `some b₀` returns `some p` with `p = b₀` or
`p ∈ l` and `rank p ≤ rank q` for all `q ∈ b₀ :: l`. -/
private theorem foldl_minByRank_some (rank : ℕ → ℕ) (l : List ℕ) :
    ∀ b₀ : ℕ,
      ∃ p, l.foldl (fun best v => match best with
          | none => some v
          | some b => if rank v < rank b then some v else some b) (some b₀) = some p ∧
        (p = b₀ ∨ p ∈ l) ∧ rank p ≤ rank b₀ ∧ ∀ q ∈ l, rank p ≤ rank q := by
  induction l with
  | nil =>
    intro b₀
    exact ⟨b₀, rfl, Or.inl rfl, le_rfl, fun _ h => absurd h List.not_mem_nil⟩
  | cons a rest ih =>
    intro b₀
    dsimp only [List.foldl_cons]
    by_cases hlt : rank a < rank b₀
    · simp only [hlt, ↓reduceIte]
      obtain ⟨p, hp_eq, hp_mem, hp_le_a, hp_le_rest⟩ := ih a
      refine ⟨p, hp_eq, ?_, le_trans hp_le_a (le_of_lt hlt), fun q hq => ?_⟩
      · rcases hp_mem with rfl | hmem
        · exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem a hmem)
      · rcases List.mem_cons.mp hq with rfl | hq'
        · exact hp_le_a
        · exact hp_le_rest q hq'
    · simp only [hlt, ↓reduceIte]
      obtain ⟨p, hp_eq, hp_mem, hp_le_b, hp_le_rest⟩ := ih b₀
      refine ⟨p, hp_eq, ?_, hp_le_b, fun q hq => ?_⟩
      · rcases hp_mem with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem a hmem)
      · rcases List.mem_cons.mp hq with rfl | hq'
        · exact le_trans hp_le_b (Nat.le_of_not_lt hlt)
        · exact hp_le_rest q hq'

/-- If `h` contains an unused vertex, `extractMinUnused` returns `some p` where `p ∈ h` is unused
and minimizes `rank` among all unused entries of `h`. -/
theorem extractMinUnused_eq_some_of_exists (rank : ℕ → ℕ) (used : List Bool) (h : List ℕ)
    (hex : ∃ v ∈ h, used.getD v true = false) :
    ∃ p, extractMinUnused rank used h = some p ∧ p ∈ h ∧ used.getD p true = false ∧
      ∀ q ∈ h, used.getD q true = false → rank p ≤ rank q := by
  obtain ⟨v₀, hv₀_mem, hv₀_unused⟩ := hex
  have hfilt_ne : h.filter (fun v => !(used.getD v true)) ≠ [] := by
    intro hemp
    have hv₀_in : v₀ ∈ h.filter (fun v => !(used.getD v true)) :=
      List.mem_filter.mpr ⟨hv₀_mem, by simp only [hv₀_unused, Bool.not_false]⟩
    rw [hemp] at hv₀_in
    exact List.not_mem_nil hv₀_in
  cases hfilt : h.filter (fun v => !(used.getD v true)) with
  | nil => exact absurd hfilt hfilt_ne
  | cons a rest =>
    obtain ⟨p, hp_eq, hp_mem, hp_le_a, hp_le_rest⟩ := foldl_minByRank_some rank rest a
    have hp_in_filt : p ∈ h.filter (fun v => !(used.getD v true)) := by
      rw [hfilt, List.mem_cons]
      exact hp_mem
    have hp_spec := List.mem_filter.mp hp_in_filt
    refine ⟨p, ?_, hp_spec.left, ?_, fun q hq hqu => ?_⟩
    · simp only [extractMinUnused, hfilt, List.foldl_cons]
      exact hp_eq
    · simpa only [Bool.not_eq_true'] using hp_spec.right
    · have hq_in : q ∈ a :: rest := by
        rw [← hfilt]
        exact List.mem_filter.mpr ⟨hq, by simp only [hqu, Bool.not_false]⟩
      rcases List.mem_cons.mp hq_in with rfl | hq'
      · exact hp_le_a
      · exact hp_le_rest q hq'

/-! ### The contracted graph and state invariant -/

/-- The remaining vertices of the contracted graph at state `st`: all terminals and all
uncontracted non-terminals. -/
abbrev RemVert (I : WeightedInstance) (st : DAGState) : Type :=
  {v : Fin I.n // v ∈ I.terminalSet ∨ st.used.getD v.val true = false}

/-- The terminal set inside `RemVert I st`. -/
@[expose] def terminalsInRem (I : WeightedInstance) (st : DAGState) : Finset (RemVert I st) :=
  univ.filter fun v => v.1 ∈ I.terminalSet

/-- The contracted graph at state `st` (Section 6.2): edges between uncontracted non-terminals
remain unchanged, edges from an uncontracted non-terminal `a` to any vertex currently in `V_t`
become edges `(a, t)`, and terminals have no outgoing edges. -/
@[expose] def contractedGraph (I : WeightedInstance) (st : DAGState) : Digraph (RemVert I st) where
  Adj a b :=
    a.1 ∉ I.terminalSet ∧
      ((b.1 ∉ I.terminalSet ∧ I.graph.Adj a.1 b.1) ∨
        (b.1 ∈ I.terminalSet ∧ ∃ x : Fin I.n,
          st.used.getD x.val true = true ∧ st.part.getD x.val 0 = b.1.val ∧ I.graph.Adj a.1 x))

/-- The total weight of non-terminals currently assigned to terminal `t` in state `st`. -/
@[expose] def assignedWeight (I : WeightedInstance) (st : DAGState) (t : Fin I.n) : ℕ :=
  ∑ v ∈ univ.filter (fun v : Fin I.n =>
    v ∉ I.terminalSet ∧ st.used.getD v.val true = true ∧ st.part.getD v.val 0 = t.val),
    I.weight v

/-- The loop invariant maintained after every successful contraction of `GLDAGPartition`
(Lemma 6.8). -/
structure DAGStateInv (I : WeightedInstance) (st : DAGState) : Prop where
  /-- `part` has length `I.n`. -/
  part_length : st.part.length = I.n
  /-- `used` has length `I.n`. -/
  used_length : st.used.length = I.n
  /-- `remCap` has length `k`. -/
  remCap_length : st.remCap.length = I.terminals.length
  /-- `heaps` has length `k`. -/
  heaps_length : st.heaps.length = I.terminals.length
  /-- Every terminal is marked as used. -/
  used_terminal : ∀ t : Fin I.n, t ∈ I.terminalSet → st.used.getD t.val true = true
  /-- Every terminal is in its own part. -/
  part_terminal : ∀ t : Fin I.n, t ∈ I.terminalSet → st.part.getD t.val 0 = t.val
  /-- Every used vertex is assigned to a terminal. -/
  part_mem_terminal : ∀ v : Fin I.n, st.used.getD v.val true = true →
    ∃ t ∈ I.terminalSet, st.part.getD v.val 0 = t.val
  /-- `rem` equals the number of unused vertices. -/
  rem_eq : st.rem = (univ.filter fun v : Fin I.n => st.used.getD v.val true = false).card
  /-- Each current part `V_t` is connected to `t` in `I.graph`. -/
  parts_connected : ∀ t ∈ I.terminalSet,
    IsConnectedTo I.graph
      {v : Fin I.n | st.used.getD v.val true = true ∧ st.part.getD v.val 0 = t.val} t
  /-- Heap `H_i` contains precisely the non-terminals with an edge to the current part `V_i`. -/
  heaps_spec : ∀ (i : ℕ) (hi : i < I.terminals.length) (v : ℕ),
    v ∈ st.heaps.getD i [] ↔
      ∃ hv : v < I.n, (⟨v, hv⟩ : Fin I.n) ∉ I.terminalSet ∧
        ∃ x : Fin I.n, st.used.getD x.val true = true ∧
          st.part.getD x.val 0 = I.terminals[i] ∧ I.graph.Adj ⟨v, hv⟩ x
  /-- Residual capacity equals `c_{t_i} - assignedWeight(t_i)` (saturating in `ℕ`). -/
  remCap_eq : ∀ (i : ℕ) (hi : i < I.terminals.length) (ht : I.terminals[i] < I.n),
    st.remCap.getD i 0 =
      I.capacity ⟨I.terminals[i], ht⟩ - assignedWeight I st ⟨I.terminals[i], ht⟩
  /-- Assigned weight of every terminal satisfies the `c_t + w_max - 1` upper bound. -/
  weight_bound : ∀ t ∈ I.terminalSet,
    assignedWeight I st t ≤ I.capacity t + maxWeight I.terminalSet I.weight - 1
  /-- The current contracted graph is acyclic. -/
  contracted_acyclic : (contractedGraph I st).IsAcyclic
  /-- The current contracted graph is `k`-`T`-connected. -/
  contracted_kTConnected :
    IsKTConnected (contractedGraph I st) (terminalsInRem I st) I.terminals.length

/-! ### Helper lemmas on `WeightedInstance` -/

/-- Membership in `I.terminalSet` is equivalent to membership in `I.terminals`. -/
theorem mem_terminalSet_iff (I : WeightedInstance) (v : Fin I.n) :
    v ∈ I.terminalSet ↔ v.val ∈ I.terminals := by
  simp only [WeightedInstance.terminalSet, terminalSetOf, mem_filter, mem_univ, true_and]

/-- The cardinality of `I.terminalSet` equals `I.terminals.length` on a valid instance. -/
theorem card_terminalSet_eq {I : WeightedInstance} (hvalid : I.IsValid) :
    I.terminalSet.card = I.terminals.length := by
  have hbij : I.terminalSet.card = I.terminals.toFinset.card := by
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx; exact List.mem_toFinset.mpr ((mem_terminalSet_iff I x).mp hx)
    · intro a _ b _ hab; exact Fin.ext hab
    · intro y hy
      have hy_mem := List.mem_toFinset.mp hy
      exact ⟨⟨y, hvalid.data.terminals_lt y hy_mem⟩,
        (mem_terminalSet_iff I _).mpr hy_mem, rfl⟩
  rw [hbij, List.toFinset_card_of_nodup hvalid.data.terminals_nodup]

/-! ### Base case: `initDAGState` satisfies `DAGStateInv` -/

/-- Isomorphism between `removeTerminalOutEdges I.graph I.terminalSet` and
`contractedGraph I (initDAGState I inAdj)`. -/
private def contractedIsoInit (I : WeightedInstance) (inAdj : List (List ℕ)) :
    (removeTerminalOutEdges I.graph I.terminalSet).Iso
      (contractedGraph I (initDAGState I inAdj)) where
  toFun v := ⟨v, by
    by_cases hv : v ∈ I.terminalSet
    · exact Or.inl hv
    · refine Or.inr ?_
      simp only [initDAGState, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range v.isLt, Option.map_some, Option.getD_some]
      cases hc : I.terminals.contains v.val
      · rfl
      · exact absurd ((mem_terminalSet_iff I v).mpr (List.contains_iff_mem.mp hc)) hv⟩
  invFun v := v.1
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := by
    intro a b
    have hused_init : ∀ x : Fin I.n,
        (initDAGState I inAdj).used.getD x.val true = true ↔ x ∈ I.terminalSet := fun x => by
      simp only [initDAGState, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range x.isLt, Option.map_some, Option.getD_some,
        List.contains_iff_mem, mem_terminalSet_iff]
    have hpart_init : ∀ x : Fin I.n, (initDAGState I inAdj).part.getD x.val 0 = x.val := fun x => by
      simp only [initDAGState, List.getD_eq_getElem?_getD, List.getElem?_range x.isLt,
        Option.getD_some]
    dsimp only [contractedGraph, removeTerminalOutEdges]
    constructor
    · rintro ⟨ha, ⟨_, hadj⟩ | ⟨_, x, _, hpx, hadj⟩⟩
      · exact ⟨ha, hadj⟩
      · rw [hpart_init x] at hpx
        have hxb : x = b := Fin.ext hpx
        exact ⟨ha, hxb ▸ hadj⟩
    · rintro ⟨ha, hadj⟩
      refine ⟨ha, ?_⟩
      by_cases hb : b ∈ I.terminalSet
      · exact Or.inr ⟨hb, b, (hused_init b).mpr hb, hpart_init b, hadj⟩
      · exact Or.inl ⟨hb, hadj⟩

/-- Initial `rem` equals the number of unused vertices in `initDAGState`. -/
private theorem initDAGState_rem_eq (I : WeightedInstance) (inAdj : List (List ℕ)) :
    (initDAGState I inAdj).rem =
      (univ.filter fun v : Fin I.n =>
        (initDAGState I inAdj).used.getD v.val true = false).card := by
  have hused_eq : ∀ v : Fin I.n,
      (initDAGState I inAdj).used.getD v.val true = I.terminals.contains v.val := fun v => by
    simp only [initDAGState, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range v.isLt, Option.map_some, Option.getD_some]
  have hcount : (List.range I.n).countP (fun v => !(I.terminals.contains v)) =
      ((List.range I.n).filter (fun v => !(I.terminals.contains v))).length :=
    List.countP_eq_length_filter
  have hnodup : ((List.range I.n).filter (fun v => !(I.terminals.contains v))).Nodup :=
    List.nodup_range.filter _
  have hbij : (univ.filter fun v : Fin I.n =>
        (initDAGState I inAdj).used.getD v.val true = false).card =
      ((List.range I.n).filter (fun v => !(I.terminals.contains v))).toFinset.card := by
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      have hxf := (mem_filter.mp hx).right
      rw [hused_eq x] at hxf
      exact List.mem_toFinset.mpr
        (List.mem_filter.mpr ⟨List.mem_range.mpr x.isLt, by simp only [hxf, Bool.not_false]⟩)
    · intro a _ b _ hab; exact Fin.ext hab
    · intro y hy
      obtain ⟨hy_lt, hy_nt⟩ := List.mem_filter.mp (List.mem_toFinset.mp hy)
      rw [List.mem_range] at hy_lt
      refine ⟨⟨y, hy_lt⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      rw [hused_eq ⟨y, hy_lt⟩]
      simpa only [Bool.not_eq_true'] using hy_nt
  rw [hbij, List.toFinset_card_of_nodup hnodup, ← hcount]
  rfl

/-- Initial `used` and `part` entries of `initDAGState`. -/
private theorem initDAGState_used_part (I : WeightedInstance) (inAdj : List (List ℕ))
    (v : Fin I.n) :
    (initDAGState I inAdj).used.getD v.val true = decide (v ∈ I.terminalSet) ∧
      (initDAGState I inAdj).part.getD v.val 0 = v.val := by
  refine ⟨?_, ?_⟩
  · simp only [initDAGState, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range v.isLt, Option.map_some, Option.getD_some, mem_terminalSet_iff]
    cases hc : I.terminals.contains v.val
    · have hnot : v.val ∉ I.terminals := fun h =>
        Bool.false_ne_true (hc.symm.trans (List.contains_iff_mem.mpr h))
      simp only [decide_eq_false hnot]
    · simp only [List.contains_iff_mem.mp hc, decide_true]
  · simp only [initDAGState, List.getD_eq_getElem?_getD, List.getElem?_range v.isLt,
      Option.getD_some]

/-- Initial `heaps_spec` invariant for `initDAGState`. -/
private theorem initDAGState_heaps_spec {I : WeightedInstance} (hI : Theorem5Hypotheses I) :
    let st := initDAGState I (nonTerminalInNeighbors I.adj I.terminals)
    ∀ (i : ℕ) (hi : i < I.terminals.length) (v : ℕ),
      v ∈ st.heaps.getD i [] ↔
        ∃ hv : v < I.n, (⟨v, hv⟩ : Fin I.n) ∉ I.terminalSet ∧
          ∃ x : Fin I.n, st.used.getD x.val true = true ∧
            st.part.getD x.val 0 = I.terminals[i] ∧ I.graph.Adj ⟨v, hv⟩ x := by
  set inAdj := nonTerminalInNeighbors I.adj I.terminals
  set st := initDAGState I inAdj
  dsimp only
  intro i hi v
  have ht_lt : I.terminals[i] < I.n := hI.isValid.data.terminals_lt _ (List.getElem_mem hi)
  have hheap_i : st.heaps.getD i [] = inAdj.getD I.terminals[i] [] := by
    simp only [st, initDAGState, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
  rw [hheap_i, (nonTerminalInNeighbors_spec I.adj I.terminals).right I.terminals[i] ht_lt v]
  constructor
  · rintro ⟨hv_lt, hv_nt, hadj⟩
    let t : Fin I.n := ⟨I.terminals[i], ht_lt⟩
    have ht_mem : t ∈ I.terminalSet := (mem_terminalSet_iff I t).mpr (List.getElem_mem hi)
    obtain ⟨hused_t, hpart_t⟩ := initDAGState_used_part I inAdj t
    refine ⟨hv_lt, fun h => hv_nt ((mem_terminalSet_iff I _).mp h), t,
      by rw [hused_t, decide_eq_true ht_mem], hpart_t, hadj⟩
  · rintro ⟨hv_lt, hv_nt, x, _, hx_part, hadj⟩
    rw [(initDAGState_used_part I inAdj x).right] at hx_part
    exact ⟨hv_lt, fun h => hv_nt ((mem_terminalSet_iff I _).mpr h), hx_part ▸ hadj⟩

/-- The initial state `initDAGState I (nonTerminalInNeighbors I.adj I.terminals)` satisfies
`DAGStateInv`. -/
theorem dagStateInv_init {I : WeightedInstance} (hI : Theorem5Hypotheses I) :
    DAGStateInv I (initDAGState I (nonTerminalInNeighbors I.adj I.terminals)) := by
  set inAdj := nonTerminalInNeighbors I.adj I.terminals
  set st := initDAGState I inAdj
  have hused_eq := fun v => (initDAGState_used_part I inAdj v).left
  have hpart_eq := fun v => (initDAGState_used_part I inAdj v).right
  have hassign_zero : ∀ t : Fin I.n, assignedWeight I st t = 0 := fun t => by
    refine sum_eq_zero fun v hv => ?_
    obtain ⟨hvT, hvu, _⟩ := (mem_filter.mp hv).right
    rw [hused_eq v, decide_eq_false hvT] at hvu
    exact absurd hvu Bool.false_ne_true
  let φ := contractedIsoInit I inAdj
  have hT_iso : ∀ v : Fin I.n, φ v ∈ terminalsInRem I st ↔ v ∈ I.terminalSet := fun v => by
    simp only [terminalsInRem, mem_filter, mem_univ, true_and]; rfl
  have hcard_T : (terminalsInRem I st).card = I.terminalSet.card :=
    Finset.card_bij (fun x _ => x.1) (fun _ hx => (mem_filter.mp hx).right)
      (fun _ _ _ _ hab => Subtype.ext hab) (fun y hy => ⟨φ y, (hT_iso y).mpr hy, rfl⟩)
  refine ⟨List.length_range, by simp only [st, initDAGState, List.length_map, List.length_range],
    hI.isValid.data.capacities_length, by simp only [st, initDAGState, List.length_map],
    fun t ht => by rw [hused_eq t, decide_eq_true ht], fun t _ => hpart_eq t, ?_,
    initDAGState_rem_eq I inAdj, ?_, initDAGState_heaps_spec hI, ?_,
    fun t _ => by rw [hassign_zero]; exact Nat.zero_le _,
    (φ.isAcyclic_iff).mp (isAcyclic_removeTerminalOutEdges hI.isAcyclic I.terminalSet),
    ((isKTConnected_removeTerminalOutEdges_iff I.graph I.terminalSet I.terminals.length).mpr
      hI.isKTConnected).of_iso φ hT_iso hcard_T⟩
  · intro v hv
    rw [hused_eq v, decide_eq_true_eq] at hv
    exact ⟨v, hv, hpart_eq v⟩
  · intro t _ u ⟨hu_used, hu_part⟩
    have hut : u = t := Fin.ext ((hpart_eq u).symm.trans hu_part)
    subst hut
    exact ⟨[u], ⟨List.nodup_singleton u, rfl, rfl, List.isChain_singleton u⟩,
      fun x hx => by rw [List.mem_singleton.mp hx]; exact ⟨hu_used, hu_part⟩⟩
  · intro i hi ht
    rw [hassign_zero, Nat.sub_zero]
    simp only [st, initDAGState, WeightedInstance.capacity, capacityOf,
      hI.isValid.data.terminals_nodup.idxOf_getElem i hi]

/-! ### Inductive step helpers for `dagStep` -/

/-- The sum of `assignedWeight` over all terminals equals the total weight of all used
non-terminals. -/
private theorem sum_assignedWeight_eq {I : WeightedInstance} {st : DAGState}
    (hinv : DAGStateInv I st) :
    ∑ t ∈ I.terminalSet, assignedWeight I st t =
      ∑ v ∈ univ.filter (fun v : Fin I.n => v ∉ I.terminalSet ∧ st.used.getD v.val true = true),
        I.weight v := by
  simp only [assignedWeight]
  rw [← sum_biUnion]
  · congr 1; ext v
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨t, _, hv1, hv2, _⟩; exact ⟨hv1, hv2⟩
    · rintro ⟨hv1, hv2⟩
      obtain ⟨t, ht, hpt⟩ := hinv.part_mem_terminal v hv2
      exact ⟨t, ht, hv1, hv2, hpt⟩
  · intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have hp₁ := (mem_filter.mp hv₁).right.right.right
    have hp₂ := (mem_filter.mp hv₂).right.right.right
    exact hne (Fin.ext (hp₁.symm.trans hp₂))

/-- If `st.rem > 0`, then `firstActiveTerminal st.remCap` returns some active terminal index
(paragraph 3 of Lemma 6.8's proof). -/
theorem exists_active_terminal_of_rem_pos {I : WeightedInstance} (hI : Theorem5Hypotheses I)
    {st : DAGState} (hinv : DAGStateInv I st) (hrem : 0 < st.rem) :
    ∃ i, firstActiveTerminal st.remCap = some i := by
  cases hact : firstActiveTerminal st.remCap with
  | some i => exact ⟨i, rfl⟩
  | none =>
    exfalso
    have hall_zero := firstActiveTerminal_eq_none hact
    have hcap_le : ∀ t ∈ I.terminalSet, I.capacity t ≤ assignedWeight I st t := fun t ht => by
      have ht_mem : t.val ∈ I.terminals := (mem_terminalSet_iff I t).mp ht
      let i := I.terminals.idxOf t.val
      have hi : i < I.terminals.length := List.idxOf_lt_length_of_mem ht_mem
      have hget : I.terminals[i] = t.val := List.getElem_idxOf hi
      have hzero : st.remCap.getD i 0 = 0 := hall_zero i (hinv.remCap_length ▸ hi)
      have hsub := hinv.remCap_eq i hi (hget ▸ t.isLt)
      have hfin : (⟨I.terminals[i], hget ▸ t.isLt⟩ : Fin I.n) = t := Fin.ext hget
      rw [hzero, hfin] at hsub; omega
    have hsum_cap : ∑ t ∈ I.terminalSet, I.capacity t ≤
        ∑ t ∈ I.terminalSet, assignedWeight I st t := sum_le_sum hcap_le
    let assigned := univ.filter fun v : Fin I.n =>
      v ∉ I.terminalSet ∧ st.used.getD v.val true = true
    have hsum_assigned : ∑ t ∈ I.terminalSet, assignedWeight I st t =
        ∑ v ∈ assigned, I.weight v := sum_assignedWeight_eq hinv
    obtain ⟨u, hu⟩ := card_pos.mp (hinv.rem_eq ▸ hrem)
    have hu_unused : st.used.getD u.val true = false := (mem_filter.mp hu).right
    have hu_not_T : u ∉ I.terminalSet := fun h =>
      Bool.false_ne_true (hu_unused.symm.trans (hinv.used_terminal u h))
    have hu_not_assigned : u ∉ assigned := fun h =>
      Bool.false_ne_true (hu_unused.symm.trans (mem_filter.mp h).right.right)
    have hsub_nonT : assigned ⊆ (univ \ I.terminalSet).erase u := fun v hv =>
      mem_erase.mpr ⟨fun h => hu_not_assigned (h ▸ hv),
        mem_sdiff.mpr ⟨mem_univ v, (mem_filter.mp hv).right.left⟩⟩
    have h1 : ∑ v ∈ assigned, I.weight v ≤ ∑ v ∈ (univ \ I.terminalSet).erase u, I.weight v :=
      sum_le_sum_of_subset hsub_nonT
    have h2 := add_sum_erase (univ \ I.terminalSet) I.weight (mem_sdiff.mpr ⟨mem_univ u, hu_not_T⟩)
    have hw_pos : 0 < I.weight u := hI.hasPositiveWeights u hu_not_T
    have hfits : ∑ v ∈ univ \ I.terminalSet, I.weight v ≤ ∑ t ∈ I.terminalSet, I.capacity t :=
      hI.weightFitsCapacity
    omega

/-- Digraph isomorphism between `contract (contractedGraph I st) p' t'` and
`contractedGraph I st'` after contracting `p` into `t`. -/
@[expose] def contractedIsoStep (I : WeightedInstance) (st st' : DAGState)
    {p t : Fin I.n} (hp_not_T : p ∉ I.terminalSet) (ht_mem : t ∈ I.terminalSet)
    (hp_unused : st.used.getD p.val true = false)
    (hused_len : st.used.length = I.n) (hpart_len : st.part.length = I.n)
    (hused' : st'.used = st.used.set p.val true)
    (hpart' : st'.part = st.part.set p.val t.val) :
    let p' : RemVert I st := ⟨p, Or.inr hp_unused⟩
    let t' : RemVert I st := ⟨t, Or.inl ht_mem⟩
    (contract (contractedGraph I st) p' t').Iso (contractedGraph I st') where
  toFun x := ⟨x.val.val, by
    rcases x.val.property with hT | hun
    · exact Or.inl hT
    · refine Or.inr ?_
      have hne : p.val ≠ x.val.val.val := fun h => x.property (Subtype.ext (Fin.ext h.symm))
      rw [hused', dagGetD_set_ne _ _ _ _ _ hne]
      exact hun⟩
  invFun := fun ⟨yv, hy⟩ =>
    ⟨⟨yv, by
      rcases hy with hT | hun
      · exact Or.inl hT
      · refine Or.inr ?_
        have hne : p.val ≠ yv.val := by
          intro heq
          have hlt : p.val < st.used.length := hused_len.symm ▸ p.isLt
          rw [hused', ← heq, dagGetD_set_self _ _ _ _ hlt] at hun
          exact Bool.noConfusion hun
        rw [hused', dagGetD_set_ne _ _ _ _ _ hne] at hun
        exact hun⟩, by
      intro heq
      have hyp : yv = p := congrArg Subtype.val heq
      rcases hy with hT | hun
      · exact hp_not_T (hyp ▸ hT)
      · have hlt : p.val < st.used.length := hused_len.symm ▸ p.isLt
        rw [hused', hyp, dagGetD_set_self _ _ _ _ hlt] at hun
        exact Bool.noConfusion hun⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := by
    intro a b
    have hp_ul : p.val < st.used.length := hused_len.symm ▸ p.isLt
    have hp_pl : p.val < st.part.length := hpart_len.symm ▸ p.isLt
    have hused'_eq : ∀ x : Fin I.n, st'.used.getD x.val true = true ↔
        x = p ∨ st.used.getD x.val true = true := fun x => by
      by_cases hxp : x = p
      · subst hxp
        rw [hused', dagGetD_set_self _ _ _ _ hp_ul]
        simp only [true_or]
      · have hne : p.val ≠ x.val := fun h => hxp (Fin.ext h.symm)
        rw [hused', dagGetD_set_ne _ _ _ _ _ hne]
        simp only [hxp, false_or]
    have hpart'_p : st'.part.getD p.val 0 = t.val := by
      rw [hpart', dagGetD_set_self _ _ _ _ hp_pl]
    have hpart'_ne : ∀ x : Fin I.n, x ≠ p → st'.part.getD x.val 0 = st.part.getD x.val 0 :=
      fun x hxp => by
        rw [hpart', dagGetD_set_ne _ _ _ _ _ (fun h => hxp (Fin.ext h.symm))]
    dsimp only [contract, contractedGraph]
    constructor
    · rintro ⟨ha, ⟨hb, hadj⟩ | ⟨hb, x, hx_u, hx_p, hadj⟩⟩
      · exact Or.inl ⟨ha, Or.inl ⟨hb, hadj⟩⟩
      · by_cases hxp : x = p
        · subst hxp
          rw [hpart'_p] at hx_p
          exact Or.inr ⟨Subtype.ext (Fin.ext hx_p.symm), ha, Or.inl ⟨hp_not_T, hadj⟩⟩
        · have hx_u' : st.used.getD x.val true = true :=
            ((hused'_eq x).mp hx_u).resolve_left hxp
          rw [hpart'_ne x hxp] at hx_p
          exact Or.inl ⟨ha, Or.inr ⟨hb, x, hx_u', hx_p, hadj⟩⟩
    · rintro (⟨ha, ⟨hb, hadj⟩ | ⟨hb, x, hx_u, hx_p, hadj⟩⟩ | ⟨hbt, ha, ⟨_, hadj⟩ | ⟨hpT, _⟩⟩)
      · exact ⟨ha, Or.inl ⟨hb, hadj⟩⟩
      · have hxp : x ≠ p := fun h => Bool.false_ne_true (hp_unused.symm.trans (h ▸ hx_u))
        refine ⟨ha, Or.inr ⟨hb, x, (hused'_eq x).mpr (Or.inr hx_u), ?_, hadj⟩⟩
        rw [hpart'_ne x hxp]
        exact hx_p
      · have hbt_val : b.val.val = t := congrArg Subtype.val hbt
        refine ⟨ha, Or.inr ⟨hbt_val ▸ ht_mem, p, (hused'_eq p).mpr (Or.inl rfl),
          hpart'_p.trans (congrArg Fin.val hbt_val.symm), hadj⟩⟩
      · exact absurd hpT hp_not_T

/-- Adding a vertex `p` with an edge into a connected part `V_t` preserves connectivity to `t`
(paragraph 4 of Lemma 6.8's proof). -/
private theorem isConnectedTo_insert_of_adj {I : WeightedInstance} {S : Set (Fin I.n)}
    {t p : Fin I.n} (hconn : IsConnectedTo I.graph S t) (hp_not_S : p ∉ S)
    (hadj : ∃ x ∈ S, I.graph.Adj p x) :
    IsConnectedTo I.graph (insert p S) t := by
  intro u hu
  rcases hu with hup | huS
  · subst hup
    obtain ⟨x, hxS, hpx⟩ := hadj
    obtain ⟨q, ⟨hnodup, hhead, hlast, hchain⟩, hqS⟩ := hconn x hxS
    have hp_not_q : u ∉ q := fun h => hp_not_S (hqS u h)
    cases q with
    | nil => simp only [List.head?_nil, reduceCtorEq] at hhead
    | cons a rest =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      refine ⟨u :: a :: rest,
        ⟨List.nodup_cons.mpr ⟨hp_not_q, hnodup⟩, rfl, by rw [List.getLast?_cons_cons]; exact hlast,
          List.isChain_cons_cons.mpr ⟨hpx, hchain⟩⟩, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact Set.mem_insert z S
      · exact Set.mem_insert_of_mem u (hqS z hz')
  · obtain ⟨q, hq, hqS⟩ := hconn u huS
    exact ⟨q, hq, fun z hz => Set.mem_insert_of_mem p (hqS z hz)⟩

/-- Updating `assignedWeight` after contracting an unused non-terminal `p` into terminal `t`. -/
theorem assignedWeight_step {I : WeightedInstance} {st st' : DAGState}
    {p t : Fin I.n} (hp_not_T : p ∉ I.terminalSet)
    (hp_unused : st.used.getD p.val true = false)
    (hused_len : st.used.length = I.n) (hpart_len : st.part.length = I.n)
    (hused' : st'.used = st.used.set p.val true)
    (hpart' : st'.part = st.part.set p.val t.val) (t' : Fin I.n) :
    assignedWeight I st' t' =
      if t' = t then assignedWeight I st t' + I.weight p else assignedWeight I st t' := by
  have hp_ul : p.val < st.used.length := hused_len.symm ▸ p.isLt
  have hp_pl : p.val < st.part.length := hpart_len.symm ▸ p.isLt
  let S := univ.filter fun v : Fin I.n =>
    v ∉ I.terminalSet ∧ st.used.getD v.val true = true ∧ st.part.getD v.val 0 = t'.val
  let S' := univ.filter fun v : Fin I.n =>
    v ∉ I.terminalSet ∧ st'.used.getD v.val true = true ∧ st'.part.getD v.val 0 = t'.val
  have hp_not_S : p ∉ S := fun h =>
    Bool.false_ne_true (hp_unused.symm.trans (mem_filter.mp h).right.right.left)
  have hmem_other : ∀ v : Fin I.n, v ≠ p → (v ∈ S' ↔ v ∈ S) := fun v hvp => by
    have hne : p.val ≠ v.val := fun h => hvp (Fin.ext h.symm)
    simp only [S, S', mem_filter, mem_univ, true_and, hused', hpart',
      dagGetD_set_ne _ _ _ _ _ hne]
  by_cases htt : t' = t
  · subst htt
    have hS' : S' = insert p S := by
      ext v
      by_cases hvp : v = p
      · subst hvp
        refine ⟨fun _ => mem_insert_self v S,
          fun _ => mem_filter.mpr ⟨mem_univ v, hp_not_T, ?_, ?_⟩⟩
        · rw [hused', dagGetD_set_self _ _ _ _ hp_ul]
        · rw [hpart', dagGetD_set_self _ _ _ _ hp_pl]
      · simp only [mem_insert, hvp, false_or, hmem_other v hvp]
    simp only [↓reduceIte]
    -- Expose the underlying `Finset` sums to rewrite with `hS'`.
    change ∑ v ∈ S', I.weight v = ∑ v ∈ S, I.weight v + I.weight p
    rw [hS', sum_insert hp_not_S, Nat.add_comm]
  · have hS' : S' = S := by
      ext v
      by_cases hvp : v = p
      · subst hvp
        simp only [S', mem_filter, mem_univ, true_and, hp_not_S, iff_false, hpart',
          dagGetD_set_self _ _ _ _ hp_pl]
        intro ⟨_, _, heq⟩
        exact htt (Fin.ext heq.symm)
      · exact hmem_other v hvp
    simp only [htt, ↓reduceIte]
    -- Expose the underlying `Finset` sums to rewrite with `hS'`.
    change ∑ v ∈ S', I.weight v = ∑ v ∈ S, I.weight v
    rw [hS']

/-- Preserving `parts_connected` under one contraction of `p` into `t`. -/
theorem step_parts_connected {I : WeightedInstance} {st st' : DAGState}
    (hinv : DAGStateInv I st) {p t x₀ : Fin I.n}
    (hp_un : st.used.getD p.val true = false)
    (hx₀_used : st.used.getD x₀.val true = true) (hx₀_part : st.part.getD x₀.val 0 = t.val)
    (hx₀_adj : I.graph.Adj p x₀)
    (hused' : st'.used = st.used.set p.val true)
    (hpart' : st'.part = st.part.set p.val t.val) :
    ∀ u ∈ I.terminalSet,
      IsConnectedTo I.graph
        {v : Fin I.n | st'.used.getD v.val true = true ∧ st'.part.getD v.val 0 = u.val} u := by
  have hp_ul : p.val < st.used.length := hinv.used_length.symm ▸ p.isLt
  have hp_pl : p.val < st.part.length := hinv.part_length.symm ▸ p.isLt
  intro u hu
  let S_old := {v : Fin I.n | st.used.getD v.val true = true ∧ st.part.getD v.val 0 = u.val}
  let S_new := {v : Fin I.n | st'.used.getD v.val true = true ∧ st'.part.getD v.val 0 = u.val}
  by_cases hut : u = t
  · subst hut
    have hset : S_new = insert p S_old := by
      ext v
      by_cases hvp : v = p
      · subst hvp
        simp only [S_new, Set.mem_ofPred_eq, Set.mem_insert_iff, true_or, iff_true,
          hused', hpart', dagGetD_set_self _ _ _ _ hp_ul, dagGetD_set_self _ _ _ _ hp_pl]
        exact ⟨trivial, trivial⟩
      · have hne : p.val ≠ v.val := fun h => hvp (Fin.ext h.symm)
        simp only [S_new, S_old, Set.mem_ofPred_eq, Set.mem_insert_iff, hvp, false_or,
          hused', hpart', dagGetD_set_ne _ _ _ _ _ hne]
    -- Rewrite the target set to `insert p S_old` via `hset`.
    change IsConnectedTo I.graph S_new u
    rw [hset]
    exact isConnectedTo_insert_of_adj (hinv.parts_connected u hu)
      (fun h => Bool.false_ne_true (hp_un.symm.trans h.left))
      ⟨x₀, ⟨hx₀_used, hx₀_part⟩, hx₀_adj⟩
  · have hset : S_new = S_old := by
      ext v
      by_cases hvp : v = p
      · subst hvp
        simp only [S_new, S_old, Set.mem_ofPred_eq, hused', hpart',
          dagGetD_set_self _ _ _ _ hp_ul, dagGetD_set_self _ _ _ _ hp_pl, true_and,
          hp_un, Bool.false_eq_true, false_and, iff_false]
        intro heq
        exact hut (Fin.ext heq.symm)
      · have hne : p.val ≠ v.val := fun h => hvp (Fin.ext h.symm)
        simp only [S_new, S_old, Set.mem_ofPred_eq, hused', hpart', dagGetD_set_ne _ _ _ _ _ hne]
    -- Rewrite the target set to `S_old` via `hset`.
    change IsConnectedTo I.graph S_new u
    rw [hset]
    exact hinv.parts_connected u hu

/-- Active-terminal case (`j = i`) of `step_heaps_spec`. -/
private theorem step_heaps_spec_self {I : WeightedInstance} {st st' : DAGState}
    (hinv : DAGStateInv I st) {i : ℕ} (hi_t : i < I.terminals.length)
    {p t : Fin I.n} (ht_val : t.val = I.terminals[i])
    (hp_un : st.used.getD p.val true = false)
    (hused' : st'.used = st.used.set p.val true) (hpart' : st'.part = st.part.set p.val t.val)
    (hheaps' : st'.heaps = st.heaps.set i
      ((nonTerminalInNeighbors I.adj I.terminals).getD p.val [] ++ st.heaps.getD i []))
    (v : ℕ) :
    v ∈ st'.heaps.getD i [] ↔
      ∃ hv : v < I.n, (⟨v, hv⟩ : Fin I.n) ∉ I.terminalSet ∧
        ∃ x : Fin I.n, st'.used.getD x.val true = true ∧
          st'.part.getD x.val 0 = I.terminals[i] ∧ I.graph.Adj ⟨v, hv⟩ x := by
  have hp_ul : p.val < st.used.length := hinv.used_length.symm ▸ p.isLt
  have hp_pl : p.val < st.part.length := hinv.part_length.symm ▸ p.isLt
  have hi_hl : i < st.heaps.length := hinv.heaps_length.symm ▸ hi_t
  rw [hheaps', dagGetD_set_self _ _ _ _ hi_hl, List.mem_append,
    (nonTerminalInNeighbors_spec I.adj I.terminals).right p.val p.isLt v, hinv.heaps_spec i hi_t v]
  constructor
  · rintro (⟨hv_lt, hv_nt, hadj⟩ | ⟨hv_lt, hv_nt, x, hxu, hxp, hadj⟩)
    · refine ⟨hv_lt, fun h => hv_nt ((mem_terminalSet_iff I _).mp h), p, ?_, ?_, hadj⟩
      · rw [hused', dagGetD_set_self _ _ _ _ hp_ul]
      · rw [hpart', dagGetD_set_self _ _ _ _ hp_pl, ht_val]
    · have hxp_ne : p.val ≠ x.val := fun h =>
        Bool.false_ne_true (hp_un.symm.trans (Fin.ext h.symm ▸ hxu))
      refine ⟨hv_lt, hv_nt, x, ?_, ?_, hadj⟩
      · rw [hused', dagGetD_set_ne _ _ _ _ _ hxp_ne]; exact hxu
      · rw [hpart', dagGetD_set_ne _ _ _ _ _ hxp_ne]; exact hxp
  · rintro ⟨hv_lt, hv_nt, x, hxu, hxp, hadj⟩
    by_cases hxp_eq : x = p
    · subst hxp_eq
      exact Or.inl ⟨hv_lt, fun h => hv_nt ((mem_terminalSet_iff I _).mpr h), hadj⟩
    · have hne : p.val ≠ x.val := fun h => hxp_eq (Fin.ext h.symm)
      rw [hused', dagGetD_set_ne _ _ _ _ _ hne] at hxu
      rw [hpart', dagGetD_set_ne _ _ _ _ _ hne] at hxp
      exact Or.inr ⟨hv_lt, hv_nt, x, hxu, hxp, hadj⟩

/-- Preserving `heaps_spec` under one contraction of `p` into `t = I.terminals[i]`. -/
theorem step_heaps_spec {I : WeightedInstance} (hI : Theorem5Hypotheses I)
    {st st' : DAGState} (hinv : DAGStateInv I st) {i : ℕ} (hi_t : i < I.terminals.length)
    {p t : Fin I.n} (ht_val : t.val = I.terminals[i])
    (hp_un : st.used.getD p.val true = false)
    (hused' : st'.used = st.used.set p.val true)
    (hpart' : st'.part = st.part.set p.val t.val)
    (hheaps' : st'.heaps = st.heaps.set i
      ((nonTerminalInNeighbors I.adj I.terminals).getD p.val [] ++ st.heaps.getD i [])) :
    ∀ (j : ℕ) (hj : j < I.terminals.length) (v : ℕ),
      v ∈ st'.heaps.getD j [] ↔
        ∃ hv : v < I.n, (⟨v, hv⟩ : Fin I.n) ∉ I.terminalSet ∧
          ∃ x : Fin I.n, st'.used.getD x.val true = true ∧
            st'.part.getD x.val 0 = I.terminals[j] ∧ I.graph.Adj ⟨v, hv⟩ x := by
  have hp_pl : p.val < st.part.length := hinv.part_length.symm ▸ p.isLt
  intro j hj v
  by_cases hji : j = i
  · subst hji
    exact step_heaps_spec_self hinv hi_t ht_val hp_un hused' hpart' hheaps' v
  · rw [hheaps', dagGetD_set_ne _ _ _ _ _ (Ne.symm hji), hinv.heaps_spec j hj v]
    have ht_ne : I.terminals[j] ≠ I.terminals[i] := fun h =>
      hji ((List.Nodup.getElem_inj_iff hI.isValid.data.terminals_nodup).mp h)
    constructor
    · rintro ⟨hv_lt, hv_nt, x, hxu, hxp, hadj⟩
      have hne : p.val ≠ x.val := fun h =>
        Bool.false_ne_true (hp_un.symm.trans (Fin.ext h.symm ▸ hxu))
      refine ⟨hv_lt, hv_nt, x, ?_, ?_, hadj⟩
      · rw [hused', dagGetD_set_ne _ _ _ _ _ hne]; exact hxu
      · rw [hpart', dagGetD_set_ne _ _ _ _ _ hne]; exact hxp
    · rintro ⟨hv_lt, hv_nt, x, hxu, hxp, hadj⟩
      have hne : p.val ≠ x.val := fun heq => by
        rw [hpart', ← heq, dagGetD_set_self _ _ _ _ hp_pl, ht_val] at hxp
        exact ht_ne hxp.symm
      rw [hused', dagGetD_set_ne _ _ _ _ _ hne] at hxu
      rw [hpart', dagGetD_set_ne _ _ _ _ _ hne] at hxp
      exact ⟨hv_lt, hv_nt, x, hxu, hxp, hadj⟩

/-- Preserving `rem_eq` under one contraction of an unused vertex `p`. -/
theorem step_rem_eq {I : WeightedInstance} {st st' : DAGState}
    (hinv : DAGStateInv I st) {p : Fin I.n} (hp_un : st.used.getD p.val true = false)
    (hused' : st'.used = st.used.set p.val true) (hrem' : st'.rem = st.rem - 1) :
    st'.rem = (univ.filter fun v : Fin I.n => st'.used.getD v.val true = false).card := by
  have hp_ul : p.val < st.used.length := hinv.used_length.symm ▸ p.isLt
  rw [hrem', hinv.rem_eq]
  have hfilt_eq : (univ.filter fun v : Fin I.n => st'.used.getD v.val true = false) =
      (univ.filter fun v : Fin I.n => st.used.getD v.val true = false).erase p := by
    ext v
    by_cases hvp : v = p
    · subst hvp
      refine ⟨fun h => ?_, fun h => absurd rfl (mem_erase.mp h).left⟩
      have hfalse := (mem_filter.mp h).right
      rw [hused', dagGetD_set_self _ _ _ _ hp_ul] at hfalse
      exact Bool.noConfusion hfalse
    · have hne : p.val ≠ v.val := fun h => hvp (Fin.ext h.symm)
      simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq, hvp, not_false_eq_true,
        hused', dagGetD_set_ne _ _ _ _ _ hne]
  rw [hfilt_eq, card_erase_of_mem (mem_filter.mpr ⟨mem_univ p, hp_un⟩)]

end Papers.arxiv_2608_30945

end
