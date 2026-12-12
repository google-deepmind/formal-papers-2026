/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.DAG.Algorithm
public import Papers.arxiv_2608_30945.Statement.Main

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Papers.arxiv_2608_30945.DAG.Invariant
import Papers.arxiv_2608_30945.DAG.Structure
import Papers.arxiv_2608_30945.DAG.TopoSort

/-!
# Correctness of `GLDAGPartition` (Lemma 6.8)

This file proves Lemma 6.8 of Section 6 of Hajiaghayi, JafariRaviz, Kaviani and Mohammadkhani
(arXiv:2608.30945v1) for the computable algorithm `glDAGPartition`
(`Papers.arxiv_2608_30945.DAG.Algorithm`):

* **Lemma 6.8** (`lemma_6_8`, also exported as `glDAGPartition_correct`): on every weighted
  instance `I` satisfying `Theorem5Hypotheses I`, `glDAGPartition I` describes a connected
  partition `part` with `∑_{v ∈ V_t \ T} w_v ≤ c_t + w_max - 1` for every terminal `t ∈ T`.
* **Non-vacuity** (`theorem5Hypotheses_nonvacuous`): a concrete non-degenerate 4-vertex DAG with
  2 terminals and 2 non-terminals satisfying `Theorem5Hypotheses`.

The proof builds on the contracted-graph invariant `DAGStateInv` from
`Papers.arxiv_2608_30945.DAG.Invariant` and applies `lemma_6_7` at every contraction step.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

/-! ### Restricting the canonical topological order to `RemVert I st` -/

/-- The restriction of `canonicalLinearOrder` to `RemVert I st` is a canonical topological order
of `contractedGraph I st`. -/
private theorem isCanonicalTopoOrder_contracted {I : WeightedInstance} (hI : Theorem5Hypotheses I)
    (st : DAGState) :
    let ord := canonicalLinearOrder hI.isValid.data.terminals_nodup
      hI.isValid.data.terminals_lt hI.isAcyclic
    let tsRem : List (RemVert I st) :=
      I.terminals.pmap (fun t ht => ⟨⟨t, hI.isValid.data.terminals_lt t ht⟩,
        Or.inl ((mem_terminalSet_iff I _).mpr ht)⟩) (fun _ h => h)
    IsCanonicalTopoOrder (contractedGraph I st) (terminalsInRem I st) tsRem
      (@Subtype.instLinearOrder _ ord _) := by
  intro ord tsRem
  have hcan := canonicalTopoOrder_isCanonical hI.isValid.data.terminals_nodup
    hI.isValid.data.terminals_lt hI.isAcyclic
  refine ⟨?_, ?_, ?_⟩
  · intro a b ⟨haT, hab⟩
    rcases hab with ⟨hbT, hgraph⟩ | ⟨hbT, _⟩
    · exact hcan.isTopoOrder ⟨haT, hgraph⟩
    · exact hcan.nonTerminal_lt_terminal haT hbT
  · intro a b ha hb
    have haT : a.1 ∉ I.terminalSet := fun h => ha (mem_filter.mpr ⟨mem_univ a, h⟩)
    have hbT : b.1 ∈ I.terminalSet := (mem_filter.mp hb).right
    exact hcan.nonTerminal_lt_terminal haT hbT
  · intro i j hi hj hij
    have hi' : i < I.terminals.length := by simpa only [tsRem, List.length_pmap] using hi
    have hj' : j < I.terminals.length := by simpa only [tsRem, List.length_pmap] using hj
    have h1 := hcan.terminals_mono (by simpa only [List.length_pmap] using hi')
      (by simpa only [List.length_pmap] using hj') hij
    simpa only [tsRem, List.getElem_pmap, Subtype.mk_lt_mk] using h1

/-! ### Step preservation and iteration -/

/-- Preserving `remCap_eq` and `weight_bound` under one contraction of `p` into
`t = I.terminals[i]`. -/
private theorem step_remCap_and_weight {I : WeightedInstance} (hI : Theorem5Hypotheses I)
    {st st' : DAGState} (hinv : DAGStateInv I st) {i : ℕ} (hi_t : i < I.terminals.length)
    (hi_pos : 0 < st.remCap.getD i 0) {p t : Fin I.n} (ht_lt : I.terminals[i] < I.n)
    (ht_eq : t = ⟨I.terminals[i], ht_lt⟩) (hp_not_T : p ∉ I.terminalSet)
    (hp_un : st.used.getD p.val true = false)
    (hused' : st'.used = st.used.set p.val true)
    (hpart' : st'.part = st.part.set p.val t.val)
    (hremCap' : st'.remCap = st.remCap.set i (st.remCap.getD i 0 - I.weights.getD p.val 0)) :
    (∀ (j : ℕ) (hj : j < I.terminals.length) (htj : I.terminals[j] < I.n),
      st'.remCap.getD j 0 =
        I.capacity ⟨I.terminals[j], htj⟩ - assignedWeight I st' ⟨I.terminals[j], htj⟩) ∧
    (∀ u ∈ I.terminalSet,
      assignedWeight I st' u ≤ I.capacity u + maxWeight I.terminalSet I.weight - 1) := by
  have hi_cl : i < st.remCap.length := hinv.remCap_length.symm ▸ hi_t
  have hassign' :=
    assignedWeight_step hp_not_T hp_un hinv.used_length hinv.part_length hused' hpart'
  refine ⟨fun j hj htj => ?_, fun u hu => ?_⟩
  · by_cases hji : j = i
    · subst hji
      rw [hremCap', dagGetD_set_self _ _ _ _ hi_cl, hinv.remCap_eq j hj htj,
        hassign' ⟨I.terminals[j], htj⟩]
      have hfin : (⟨I.terminals[j], htj⟩ : Fin I.n) = t := ht_eq.symm
      simp only [hfin, ↓reduceIte, WeightedInstance.weight, Nat.sub_sub]
    · rw [hremCap', dagGetD_set_ne _ _ _ _ _ (Ne.symm hji), hinv.remCap_eq j hj htj,
        hassign' ⟨I.terminals[j], htj⟩]
      have hne : (⟨I.terminals[j], htj⟩ : Fin I.n) ≠ t := fun h =>
        hji ((List.Nodup.getElem_inj_iff hI.isValid.data.terminals_nodup).mp
          ((congrArg Fin.val h).trans (congrArg Fin.val ht_eq)))
      simp only [hne, ↓reduceIte]
  · rw [hassign' u]
    by_cases hut : u = t
    · subst hut
      simp only [↓reduceIte]
      have hsub : st.remCap.getD i 0 = I.capacity u - assignedWeight I st u := by
        simpa only [ht_eq] using hinv.remCap_eq i hi_t ht_lt
      have hlt_cap : assignedWeight I st u < I.capacity u := by omega
      have hw_le : I.weight p ≤ maxWeight I.terminalSet I.weight :=
        le_sup (f := I.weight) (mem_filter.mpr ⟨mem_univ p, hp_not_T⟩)
      have hw_pos : 0 < I.weight p := hI.hasPositiveWeights p hp_not_T
      omega
    · simp only [hut, ↓reduceIte]
      exact hinv.weight_bound u hu

/-- Every pre-terminal `q` of terminal `t'` in `contractedGraph I st` is unused and sits in
`st.heaps.getD i []`. -/
private theorem preTerminal_mem_heap {I : WeightedInstance} {st : DAGState}
    (hinv : DAGStateInv I st) {i : ℕ} (hi_t : i < I.terminals.length)
    {t : Fin I.n} (ht_mem : t ∈ I.terminalSet) (ht_eq : t.val = I.terminals[i])
    {q : RemVert I st} (hq_not_T : q ∉ terminalsInRem I st)
    (hqt : (contractedGraph I st).Adj q ⟨t, Or.inl ht_mem⟩) :
    q.1.val ∈ st.heaps.getD i [] ∧ st.used.getD q.1.val true = false := by
  have hq_nt : q.1 ∉ I.terminalSet := fun h => hq_not_T (mem_filter.mpr ⟨mem_univ q, h⟩)
  have hq_un : st.used.getD q.1.val true = false := q.2.resolve_left hq_nt
  refine ⟨?_, hq_un⟩
  rw [hinv.heaps_spec i hi_t q.1.val]
  rcases hqt.right with ⟨ht_nt, _⟩ | ⟨_, x, hxu, hxp, hadj⟩
  · exact absurd ht_mem ht_nt
  · exact ⟨q.1.isLt, hq_nt, x, hxu, ht_eq ▸ hxp, hadj⟩

/-- Witness for the vertex `p` extracted from the active terminal's heap in one step of
`dagStep`. -/
private structure StepExtract (I : WeightedInstance) (st : DAGState) (i : ℕ)
    (p t : Fin I.n) (ht_mem : t ∈ I.terminalSet) : Prop where
  extract_eq : extractMinUnused (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v)
    st.used (st.heaps.getD i []) = some p.val
  not_terminal : p ∉ I.terminalSet
  unused : st.used.getD p.val true = false
  adj_witness : ∃ x₀ : Fin I.n, st.used.getD x₀.val true = true ∧
    st.part.getD x₀.val 0 = t.val ∧ I.graph.Adj p x₀
  contract_acyclic :
    (contract (contractedGraph I st) ⟨p, Or.inr unused⟩ ⟨t, Or.inl ht_mem⟩).IsAcyclic
  contract_kTConnected :
    IsKTConnected (contract (contractedGraph I st) ⟨p, Or.inr unused⟩ ⟨t, Or.inl ht_mem⟩)
      ((terminalsInRem I st).subtype (· ≠ ⟨p, Or.inr unused⟩)) I.terminals.length

/-- Extracts an earliest pre-terminal `p` of active terminal `t = I.terminals[i]` via
`extractMinUnused` and applies `lemma_6_7` to obtain acyclicity and `k`-`T`-connectivity after
contracting `p` into `t`. -/
private theorem step_extract_earliest {I : WeightedInstance} (hI : Theorem5Hypotheses I)
    {st : DAGState} (hinv : DAGStateInv I st) (hrem : 0 < st.rem)
    {i : ℕ} (hi_t : i < I.terminals.length) {t : Fin I.n}
    (ht_mem : t ∈ I.terminalSet) (ht_eq : t.val = I.terminals[i]) :
    ∃ p : Fin I.n, StepExtract I st i p t ht_mem := by
  let order := canonicalTopoOrder I.adj I.terminals
  let ord := canonicalLinearOrder hI.isValid.data.terminals_nodup
    hI.isValid.data.terminals_lt hI.isAcyclic
  have hnon_rem : ∃ x : RemVert I st, x ∉ terminalsInRem I st := by
    obtain ⟨u, hu⟩ := card_pos.mp (hinv.rem_eq ▸ hrem)
    have hu_un : st.used.getD u.val true = false := (mem_filter.mp hu).right
    have hu_not_T : u ∉ I.terminalSet := fun h =>
      Bool.false_ne_true (hu_un.symm.trans (hinv.used_terminal u h))
    exact ⟨⟨u, Or.inr hu_un⟩, fun h => hu_not_T (mem_filter.mp h).right⟩
  let t' : RemVert I st := ⟨t, Or.inl ht_mem⟩
  have ht'_mem : t' ∈ terminalsInRem I st := mem_filter.mpr ⟨mem_univ t', ht_mem⟩
  obtain ⟨⟨p₀, hp₀⟩, hlemma67⟩ :=
    lemma_6_7 (contractedGraph I st) (terminalsInRem I st) _ _ I.terminals.length
      hinv.contracted_acyclic hinv.contracted_kTConnected (isCanonicalTopoOrder_contracted hI st)
      hnon_rem ht'_mem
  obtain ⟨hp₀_heap, hp₀_un⟩ := preTerminal_mem_heap hinv hi_t ht_mem ht_eq hp₀.not_mem hp₀.adj
  obtain ⟨p_nat, hp_eq, hp_in_heap, hp_un, hp_min⟩ :=
    extractMinUnused_eq_some_of_exists (fun v => order.idxOf v) st.used (st.heaps.getD i [])
      ⟨p₀.1.val, hp₀_heap, hp₀_un⟩
  obtain ⟨hp_lt, hp_not_T, x₀, hx₀_used, hx₀_part, hx₀_adj⟩ :=
    (hinv.heaps_spec i hi_t p_nat).mp hp_in_heap
  let p : Fin I.n := ⟨p_nat, hp_lt⟩
  let p' : RemVert I st := ⟨p, Or.inr hp_un⟩
  have hp_earliest : IsEarliestPreTerminal (contractedGraph I st) (terminalsInRem I st)
      (@Subtype.instLinearOrder _ ord _) t' p' :=
    ⟨fun h => hp_not_T (mem_filter.mp h).right,
      ⟨hp_not_T, Or.inr ⟨ht_mem, x₀, hx₀_used, ht_eq ▸ hx₀_part, hx₀_adj⟩⟩, fun q hq hqt => by
        obtain ⟨hq_heap, hq_un⟩ := preTerminal_mem_heap hinv hi_t ht_mem ht_eq hq hqt
        exact hp_min q.1.val hq_heap hq_un⟩
  obtain ⟨hcon_acyc, hcon_kT⟩ := hlemma67 p' hp_earliest
  exact ⟨p, hp_eq, hp_not_T, hp_un, ⟨x₀, hx₀_used, ht_eq ▸ hx₀_part, hx₀_adj⟩, hcon_acyc, hcon_kT⟩

/-- Transports acyclicity and `k`-`T`-connectivity from `contract (contractedGraph I st) p' t'`
to `contractedGraph I st'` along `contractedIsoStep`. -/
private theorem step_contract_iso_preserved {I : WeightedInstance} {st st' : DAGState}
    (hinv : DAGStateInv I st) {p t : Fin I.n} (hp_not_T : p ∉ I.terminalSet)
    (ht_mem : t ∈ I.terminalSet) (hp_un : st.used.getD p.val true = false)
    (hused' : st'.used = st.used.set p.val true) (hpart' : st'.part = st.part.set p.val t.val)
    (hcon_acyc : (contract (contractedGraph I st) ⟨p, Or.inr hp_un⟩ ⟨t, Or.inl ht_mem⟩).IsAcyclic)
    (hcon_kT : IsKTConnected (contract (contractedGraph I st) ⟨p, Or.inr hp_un⟩ ⟨t, Or.inl ht_mem⟩)
      ((terminalsInRem I st).subtype (· ≠ ⟨p, Or.inr hp_un⟩)) I.terminals.length) :
    (contractedGraph I st').IsAcyclic ∧
      IsKTConnected (contractedGraph I st') (terminalsInRem I st') I.terminals.length := by
  let p' : RemVert I st := ⟨p, Or.inr hp_un⟩
  let φ := contractedIsoStep I st st' hp_not_T ht_mem hp_un hinv.used_length hinv.part_length
    hused' hpart'
  have hT_iso : ∀ v : {y : RemVert I st // y ≠ p'},
      φ v ∈ terminalsInRem I st' ↔ v ∈ (terminalsInRem I st).subtype (· ≠ p') := fun v => by
    simp only [terminalsInRem, mem_filter, mem_univ, true_and, mem_subtype]
    rfl
  have hcard_T : (terminalsInRem I st').card = ((terminalsInRem I st).subtype (· ≠ p')).card := by
    refine Finset.card_bij (fun x _ => φ.symm x) ?_ ?_ ?_
    · intro x hx
      have h := (hT_iso (φ.symm x)).mp
      rw [RelIso.apply_symm_apply] at h
      exact h hx
    · intro a _ b _ hab; exact φ.symm.injective hab
    · intro y hy; exact ⟨φ y, (hT_iso y).mpr hy, RelIso.symm_apply_apply φ y⟩
  exact ⟨(φ.isAcyclic_iff).mp hcon_acyc, hcon_kT.of_iso φ hT_iso hcard_T⟩

/-- Preserves `used_terminal`, `part_terminal`, and `part_mem_terminal` when assigning a
non-terminal `p` to a terminal `t`. -/
private theorem step_terminal_and_part_mem {I : WeightedInstance} {st st' : DAGState}
    (hinv : DAGStateInv I st) {p t : Fin I.n} (hp_not_T : p ∉ I.terminalSet)
    (ht_mem : t ∈ I.terminalSet) (hused' : st'.used = st.used.set p.val true)
    (hpart' : st'.part = st.part.set p.val t.val) :
    (∀ u ∈ I.terminalSet, st'.used.getD u.val true = true) ∧
    (∀ u ∈ I.terminalSet, st'.part.getD u.val 0 = u.val) ∧
    (∀ v : Fin I.n, st'.used.getD v.val true = true →
      ∃ u ∈ I.terminalSet, st'.part.getD v.val 0 = u.val) := by
  have hp_pl : p.val < st.part.length := hinv.part_length.symm ▸ p.isLt
  have hne_of_mem : ∀ u ∈ I.terminalSet, p.val ≠ u.val := fun u hu h =>
    hp_not_T (Fin.ext h ▸ hu)
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun v hv => ?_⟩
  · rw [hused', dagGetD_set_ne _ _ _ _ _ (hne_of_mem u hu)]
    exact hinv.used_terminal u hu
  · rw [hpart', dagGetD_set_ne _ _ _ _ _ (hne_of_mem u hu)]
    exact hinv.part_terminal u hu
  · by_cases hvp : v = p
    · subst hvp
      exact ⟨t, ht_mem, by rw [hpart', dagGetD_set_self _ _ _ _ hp_pl]⟩
    · have hne : p.val ≠ v.val := fun h => hvp (Fin.ext h.symm)
      rw [hused', dagGetD_set_ne _ _ _ _ _ hne] at hv
      rw [hpart', dagGetD_set_ne _ _ _ _ _ hne]
      exact hinv.part_mem_terminal v hv

/-- One step of `dagStep` when `st.rem > 0` preserves `DAGStateInv` and decrements `st.rem`. -/
private theorem dagStateInv_step {I : WeightedInstance} (hI : Theorem5Hypotheses I)
    {st : DAGState} (hinv : DAGStateInv I st) (hrem : 0 < st.rem) :
    let order := canonicalTopoOrder I.adj I.terminals
    let inAdj := nonTerminalInNeighbors I.adj I.terminals
    let st' := dagStep I (fun v => order.idxOf v) inAdj st
    DAGStateInv I st' ∧ st'.rem = st.rem - 1 := by
  intro order inAdj
  obtain ⟨i, hi_eq⟩ := exists_active_terminal_of_rem_pos hI hinv hrem
  obtain ⟨hi_len, hi_pos⟩ := firstActiveTerminal_eq_some hi_eq
  have hi_t : i < I.terminals.length := hinv.remCap_length ▸ hi_len
  have ht_lt : I.terminals[i] < I.n := hI.isValid.data.terminals_lt _ (List.getElem_mem hi_t)
  let t : Fin I.n := ⟨I.terminals[i], ht_lt⟩
  have ht_mem : t ∈ I.terminalSet := (mem_terminalSet_iff I t).mpr (List.getElem_mem hi_t)
  have ht_getD : I.terminals.getD i 0 = t.val := by
    simp only [t, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_t, Option.getD_some]
  obtain ⟨p, hp⟩ := step_extract_earliest hI hinv hrem hi_t ht_mem rfl
  obtain ⟨x₀, hx₀_used, hx₀_part, hx₀_adj⟩ := hp.adj_witness
  have hstep_eq : dagStep I (fun v => order.idxOf v) inAdj st =
      { part := st.part.set p.val t.val, used := st.used.set p.val true
        remCap := st.remCap.set i (st.remCap.getD i 0 - I.weights.getD p.val 0)
        heaps := st.heaps.set i (inAdj.getD p.val [] ++ st.heaps.getD i [])
        rem := st.rem - 1 } := by
    simp only [dagStep, Nat.ne_of_gt hrem, ↓reduceIte, hi_eq, ht_getD, order, hp.extract_eq]
  set st' := dagStep I (fun v => order.idxOf v) inAdj st
  have hpart' := congrArg DAGState.part hstep_eq
  have hused' := congrArg DAGState.used hstep_eq
  have hremCap' := congrArg DAGState.remCap hstep_eq
  have hheaps' := congrArg DAGState.heaps hstep_eq
  have hrem' := congrArg DAGState.rem hstep_eq
  obtain ⟨hused_T', hpart_T', hpart_mem'⟩ :=
    step_terminal_and_part_mem hinv hp.not_terminal ht_mem hused' hpart'
  obtain ⟨hremCap_eq', hwt_bound'⟩ := step_remCap_and_weight hI hinv hi_t hi_pos ht_lt rfl
    hp.not_terminal hp.unused hused' hpart' hremCap'
  obtain ⟨hacyc', hkT'⟩ := step_contract_iso_preserved hinv hp.not_terminal ht_mem hp.unused
    hused' hpart' hp.contract_acyclic hp.contract_kTConnected
  exact ⟨⟨by rw [hpart', List.length_set, hinv.part_length],
    by rw [hused', List.length_set, hinv.used_length],
    by rw [hremCap', List.length_set, hinv.remCap_length],
    by rw [hheaps', List.length_set, hinv.heaps_length],
    hused_T', hpart_T', hpart_mem', step_rem_eq hinv hp.unused hused' hrem',
    step_parts_connected hinv hp.unused hx₀_used hx₀_part hx₀_adj hused' hpart',
    step_heaps_spec hI hinv hi_t rfl hp.unused hused' hpart' hheaps',
    hremCap_eq', hwt_bound', hacyc', hkT'⟩, hrem'⟩

/-- After `s` iterations of `dagStep`, `DAGStateInv` holds and `rem = init.rem - s`. -/
private theorem dagStateInv_iterate {I : WeightedInstance} (hI : Theorem5Hypotheses I) (s : ℕ) :
    let order := canonicalTopoOrder I.adj I.terminals
    let inAdj := nonTerminalInNeighbors I.adj I.terminals
    let init := initDAGState I inAdj
    let st := (dagStep I (fun v => order.idxOf v) inAdj)^[s] init
    DAGStateInv I st ∧ st.rem = init.rem - s := by
  induction s with
  | zero =>
    exact ⟨dagStateInv_init hI, by simp only [Function.iterate_zero, id_eq, Nat.sub_zero]⟩
  | succ s ih =>
    dsimp only
    rw [Function.iterate_succ_apply']
    obtain ⟨hinv, hrem⟩ := ih
    by_cases hpos : 0 < ((dagStep I (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v)
        (nonTerminalInNeighbors I.adj I.terminals))^[s]
          (initDAGState I (nonTerminalInNeighbors I.adj I.terminals))).rem
    · obtain ⟨hinv', hrem'⟩ := dagStateInv_step hI hinv hpos
      refine ⟨hinv', ?_⟩
      rw [hrem', hrem, Nat.sub_sub]
    · have hzero : ((dagStep I (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v)
          (nonTerminalInNeighbors I.adj I.terminals))^[s]
            (initDAGState I (nonTerminalInNeighbors I.adj I.terminals))).rem = 0 :=
        Nat.eq_zero_of_not_pos hpos
      have hfix : dagStep I (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v)
          (nonTerminalInNeighbors I.adj I.terminals)
          ((dagStep I (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v)
            (nonTerminalInNeighbors I.adj I.terminals))^[s]
              (initDAGState I (nonTerminalInNeighbors I.adj I.terminals))) =
          (dagStep I (fun v => (canonicalTopoOrder I.adj I.terminals).idxOf v)
            (nonTerminalInNeighbors I.adj I.terminals))^[s]
              (initDAGState I (nonTerminalInNeighbors I.adj I.terminals)) := by
        simp only [dagStep, hzero, ↓reduceIte]
      rw [hfix]
      refine ⟨hinv, ?_⟩
      rw [hzero]
      have : (initDAGState I (nonTerminalInNeighbors I.adj I.terminals)).rem - s = 0 :=
        hrem.symm.trans hzero
      omega

/-! ### Lemma 6.8 and `glDAGPartition_correct` -/

/-- When `st.rem = 0` under `DAGStateInv`, every vertex is marked used. -/
private theorem all_used_of_rem_zero {I : WeightedInstance} {st : DAGState}
    (hinv : DAGStateInv I st) (hrem : st.rem = 0) (v : Fin I.n) :
    st.used.getD v.val true = true := by
  cases hu : st.used.getD v.val true
  · exfalso
    have hpos : 0 < (univ.filter fun x : Fin I.n => st.used.getD x.val true = false).card :=
      card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hu⟩⟩
    have hrem_zero :
        (univ.filter fun x : Fin I.n => st.used.getD x.val true = false).card = 0 :=
      hinv.rem_eq.symm.trans hrem
    omega
  · rfl

/-- **Lemma 6.8 (Algorithm correctness).** Let `D = (V, E)` be a `k`-`T`-connected DAG with
terminals `T = {t_1, …, t_k}`, positive non-terminal weights `w_v`, and nonnegative terminal
capacities `c_t` satisfying `∑_{v ∈ V \ T} w_v ≤ ∑_{t ∈ T} c_t`. Then `glDAGPartition` returns a
partition `⟨V_1, …, V_k⟩` of `V` with `t_i ∈ V_i`, `D[V_i]` connected to `t_i`, and
`∑_{v ∈ V_i \ T} w_v ≤ c_{t_i} + w_max - 1` for every `i ∈ [k]`. -/
theorem lemma_6_8 (I : WeightedInstance) (hI : Theorem5Hypotheses I) :
    ∃ part : Fin I.n → Fin I.n,
      describesPartition (glDAGPartition I) part ∧ IsWeightedPartition I part := by
  let order := canonicalTopoOrder I.adj I.terminals
  let inAdj := nonTerminalInNeighbors I.adj I.terminals
  let init := initDAGState I inAdj
  let final := (dagStep I (fun v => order.idxOf v) inAdj)^[I.n] init
  obtain ⟨hinv, hrem⟩ := dagStateInv_iterate hI I.n
  have hinit_rem_le : init.rem ≤ I.n := by
    calc init.rem = ((List.range I.n).filter fun v => !(I.terminals.contains v)).length :=
          List.countP_eq_length_filter
      _ ≤ (List.range I.n).length := List.length_filter_le _ _
      _ = I.n := List.length_range
  have hfinal_rem : final.rem = 0 := hrem.trans (Nat.sub_eq_zero_of_le hinit_rem_le)
  have hall_used : ∀ v : Fin I.n, final.used.getD v.val true = true :=
    all_used_of_rem_zero hinv hfinal_rem
  have hpart_lt : ∀ v : Fin I.n, final.part.getD v.val 0 < I.n := fun v => by
    obtain ⟨t, _, hpt⟩ := hinv.part_mem_terminal v (hall_used v)
    exact hpt ▸ t.isLt
  let part : Fin I.n → Fin I.n := fun v => ⟨final.part.getD v.val 0, hpart_lt v⟩
  refine ⟨part, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · dsimp only [describesPartition, glDAGPartition]
    refine List.ext_getElem (by rw [List.length_ofFn]; exact hinv.part_length) fun i hi _ => ?_
    rw [List.getElem_ofFn]
    dsimp only [part, final, init, inAdj, order]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  · intro v
    obtain ⟨t, ht, hpt⟩ := hinv.part_mem_terminal v (hall_used v)
    exact (Fin.ext hpt : part v = t) ▸ ht
  · intro t ht
    exact Fin.ext (hinv.part_terminal t ht)
  · intro t ht
    have hset : {v : Fin I.n | part v = t} =
        {v : Fin I.n | final.used.getD v.val true = true ∧ final.part.getD v.val 0 = t.val} := by
      ext v
      simp only [Set.mem_ofPred_eq, hall_used v, true_and, part, Fin.ext_iff]
    rw [hset]
    exact hinv.parts_connected t ht
  · intro t ht
    have hwt : partWeight I.terminalSet I.weight part t = assignedWeight I final t := by
      simp only [partWeight, partOf, assignedWeight]
      congr 1; ext v
      simp only [mem_filter, mem_univ, true_and, hall_used v, part, Fin.ext_iff]
      tauto
    rw [hwt]
    exact hinv.weight_bound t ht

/-- Correctness of `glDAGPartition`: on every weighted instance satisfying `Theorem5Hypotheses`,
`glDAGPartition I` describes a valid weighted partition. -/
theorem glDAGPartition_correct (I : WeightedInstance) (hI : Theorem5Hypotheses I) :
    ∃ part : Fin I.n → Fin I.n,
      describesPartition (glDAGPartition I) part ∧ IsWeightedPartition I part :=
  lemma_6_8 I hI

/-! ### Non-vacuity witness for `Theorem5Hypotheses` -/

/-- Non-vacuity witness: a 4-vertex `2`-`T`-connected DAG with 2 terminals (`2`, `3`), 2
non-terminals (`0`, `1`), positive weights, and capacities fitting the total weight satisfies
`Theorem5Hypotheses` and receives a valid partition from `glDAGPartition`. -/
theorem theorem5Hypotheses_nonvacuous :
    ∃ I : WeightedInstance, Theorem5Hypotheses I ∧
      ∃ part : Fin I.n → Fin I.n,
        describesPartition (glDAGPartition I) part ∧ IsWeightedPartition I part := by
  let I : WeightedInstance :=
    { adj := [[1, 2, 3], [2, 3], [], []]
      terminals := [2, 3]
      capacities := [3, 2]
      weights := [2, 3, 0, 0] }
  have hvalid : I.IsValid := ⟨⟨by decide, by decide, by decide, rfl⟩, rfl⟩
  have hacyc : I.graph.IsAcyclic := by
    refine Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, ?_⟩
    intro u v huv
    fin_cases u <;> fin_cases v <;>
      dsimp only [I, WeightedInstance.graph, graphOf] at huv <;>
      revert huv <;> decide
  have hpos : HasPositiveWeights I := by
    intro v hv
    fin_cases v <;>
      dsimp only [I, WeightedInstance.terminalSet, terminalSetOf,
        WeightedInstance.weight] at hv ⊢ <;>
      revert hv <;> decide
  have hfits : WeightFitsCapacity I := by
    dsimp only [WeightFitsCapacity, I, WeightedInstance.terminalSet, terminalSetOf,
      WeightedInstance.weight, WeightedInstance.capacity, capacityOf]
    decide
  have hcard : I.terminalSet.card = I.terminals.length := card_terminalSet_eq hvalid
  have hconn : IsKTConnected I.graph I.terminalSet I.terminals.length := by
    rw [lemma_6_4 I.graph I.terminalSet I.terminals.length hacyc hcard]
    intro v hv
    have hdeg_eq : outDegree I.graph v =
        (univ.filter fun w : Fin I.n => (w : ℕ) ∈ I.adj.getD v []).card := by
      classical
      rw [outDegree, Set.ncard_eq_toFinset_card']
      congr 1
      ext w
      rw [Set.mem_toFinset, mem_filter]
      simp only [mem_univ, true_and]
      rfl
    rw [hdeg_eq]
    fin_cases v <;>
      dsimp only [I, WeightedInstance.terminalSet, terminalSetOf] at hv ⊢ <;>
      revert hv <;> decide
  have hhyp : Theorem5Hypotheses I := ⟨hvalid, hacyc, hpos, hfits, hconn⟩
  exact ⟨I, hhyp, glDAGPartition_correct I hhyp⟩

end Papers.arxiv_2608_30945

end
