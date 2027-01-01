/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.GLW.Invariant
public import Papers.arxiv_2608_30945.RAM.Bridge.AsymptoticsFlow
public import Papers.arxiv_2608_30945.RAM.Bridge.SplitCost
public import Papers.arxiv_2608_30945.RAM.Call.Oracle
public import Papers.arxiv_2608_30945.RAM.SplitCost.NetworkMath
public import Papers.arxiv_2608_30945.RAM.Weighted.CapInit
public import Papers.arxiv_2608_30945.Statement.RunningTime

import CslibFrontier.Computability.WordRAM.ListOutput
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Papers.arxiv_2608_30945.RAM.Bridge.Essential
import Papers.arxiv_2608_30945.RAM.Bridge.Matching
import Papers.arxiv_2608_30945.RAM.SplitCost.InputMath

/-!
# Instance size, flow-size, and word-width envelope bounds for Proposition 5.9

This file proves the mathematical bounds connecting a valid `WeightedInstance` `I` (and every
state `S` reachable under `GLWInv I S`) to `RAM/Bridge/Asymptotics.lean` (`Prop59Calls` and
`exists_prop59_time_bound`) and to the word-RAM width hypothesis
`Cslib.WordRAM.logWidth k₀ I.limbWords.length ≤ w`:

1. **Graph cardinality bounds** (first paragraph of the proof of Proposition 5.9):
   `I.terminals.length ≤ I.n`, `I.n ≤ I.terminals.length + I.m`, `I.n ≤ I.n * I.terminals.length`,
   and for every state `S` satisfying `GLWInv I S`, `S.nonterminals.length ≤ numEdges S.adj` and
   (when a matching saturates `S.terminals`) `S.terminals.length ≤ numEdges S.adj` and
   `S.alive.length ≤ 2 * numEdges S.adj ≤ 2 * I.m`.
2. **Flow-size witnesses**: `MatchingFlowSize`, `CompactEssentialFlowSize`, and
   `SplitCostFlowSize` for the three flow families called during Algorithm 4.
3. **Input-length, `limbWidth`, and encode-size bounds**: polynomial bounds in
   `L = I.limbWords.length` on `I.bitLength`, `2 ^ I.limbWidth`, `numBits (nontermWeightSum I)`,
   and `inst.encode.length + inst.encode.foldr max 0 + 2` for every flow call, plus the
   word-width envelope lemma choosing `k₀` from `F.c` alone.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Weighted

open Cslib.WordRAM MinCostFlow Finset

/-! ## Graph cardinality bounds -/

/-- If `t` is essential for `v` in `G`, then `v` has at least one outgoing edge in `G`. -/
theorem exists_adj_of_isEssential {V : Type*} [DecidableEq V] {G : Digraph V} {T : Finset V}
    {t v : V} (he : IsEssential G T t v) : ∃ u, G.Adj v u := by
  by_contra hno
  push Not at hno
  have hsub : {r : ℕ | ∃ P : Fin r → List V, IsDisjointTerminalPaths G T v P} ⊆ {0} := by
    intro r ⟨P, hP⟩
    by_contra hr0
    have hr : 0 < r := Nat.pos_of_ne_zero hr0
    obtain ⟨t', ht'_mem, ⟨_, hhd, hlast, hch⟩, _⟩ := hP.isTerminalPath ⟨0, hr⟩
    cases hp : P ⟨0, hr⟩ with
    | nil => rw [hp, List.head?_nil] at hhd; cases hhd
    | cons a rest =>
      have ha : a = v := by
        rw [hp, List.head?_cons] at hhd
        exact Option.some.inj hhd
      subst a
      cases rest with
      | nil =>
        rw [hp, List.getLast?_singleton] at hlast
        have hvt : v = t' := Option.some.inj hlast
        exact he.not_mem (hvt ▸ ht'_mem)
      | cons b rest' =>
        rw [hp] at hch
        exact hno b (List.isChain_cons_cons.mp hch).left
  have hsup0 : terminalConnectivity G T v = 0 := by
    unfold terminalConnectivity
    exact Nat.eq_zero_of_le_zero (csSup_le' fun r hr => by
      have := hsub hr; simp only [Set.mem_singleton_iff] at this; omega)
  have hconn := he.connectivity_eq
  omega

/-- Every non-terminal in a graph satisfying `SatisfiesSplitAssignmentCondition` with positive
weights has an outgoing edge. -/
theorem exists_adj_of_splitCond {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {T : Finset V} {c w : V → ℕ}
    (hpos : ∀ v, v ∉ T → 0 < w v)
    (hsplit : SatisfiesSplitAssignmentCondition G T c w)
    {v : V} (hv : v ∉ T) : ∃ u, G.Adj v u := by
  obtain ⟨α, hα⟩ := hsplit
  have hsum : 0 < ∑ t ∈ T, α v t := by rw [hα.isSplitAssignment v hv]; exact hpos v hv
  obtain ⟨t, ht, hpos_vt⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hsum)
  exact exists_adj_of_isEssential (hα.isEssential v hv t ht (Nat.pos_of_ne_zero hpos_vt))

/-- Helper: if every element `v ∈ l` (`l.Nodup`, `∀ v ∈ l, v < adj.length`) has
`1 ≤ (adj.getD v []).length`, then `l.length ≤ Algorithm.numEdges adj`. -/
private theorem nodup_length_le_numEdges {adj : List (List ℕ)} {l : List ℕ}
    (hnd : l.Nodup) (hlt : ∀ v ∈ l, v < adj.length)
    (hdeg : ∀ v ∈ l, 1 ≤ (adj.getD v []).length) :
    l.length ≤ Algorithm.numEdges adj := by
  have hsum_eq : (l.map fun v => (adj.getD v []).length).sum =
      ∑ v ∈ univ.filter (fun v : Fin adj.length => (v : ℕ) ∈ l), (adj.getD v.1 []).length :=
    (sum_filter_fin_eq_list_map (N := adj.length) hnd hlt (fun v => (adj.getD v []).length)).symm
  have h1 : l.length ≤ (l.map fun v => (adj.getD v []).length).sum := by
    have := SplitCost.mul_le_sum_map (fun v => (adj.getD v []).length) l 1 hdeg
    simpa only [one_mul] using this
  have h2 : ∑ v ∈ univ.filter (fun v : Fin adj.length => (v : ℕ) ∈ l), (adj.getD v.1 []).length ≤
      ∑ v : Fin adj.length, (adj.getD v.1 []).length :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have h3 : ∑ v : Fin adj.length, (adj.getD v.1 []).length = Algorithm.numEdges adj := by
    rw [Fin.sum_univ_eq_sum_range (fun v => (adj.getD v []).length) adj.length]
    have hnd_r : (List.range adj.length).Nodup := List.nodup_range
    have hlt_r : ∀ v ∈ List.range adj.length, v < adj.length := fun _ hv => List.mem_range.mp hv
    have hfin := sum_filter_fin_eq_list_map (N := adj.length) hnd_r hlt_r
      (fun v => (adj.getD v []).length)
    have hfilt :
        univ.filter (fun v : Fin adj.length => (v : ℕ) ∈ List.range adj.length) = univ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, List.mem_range, v.isLt, and_self]
    rw [hfilt] at hfin
    rw [← Fin.sum_univ_eq_sum_range, hfin]
    unfold Algorithm.numEdges
    congr 1
    refine List.ext_getElem (by simp only [List.length_map, List.length_range]) fun i hi _ => ?_
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  omega

/-- For any valid `WeightedInstance`, `k ≤ n`. -/
theorem weightedInstance_k_le_n {I : WeightedInstance} (hval : I.IsValid) :
    I.terminals.length ≤ I.n :=
  length_le_of_nodup_lt hval.data.terminals_nodup hval.data.terminals_lt

/-- First paragraph of the proof of Proposition 5.9: every non-terminal has positive weight, hence
an outgoing edge, so `I.n ≤ I.terminals.length + I.m`. -/
theorem weightedInstance_n_le_k_add_m {I : WeightedInstance}
    (hval : I.IsValid) (hpos : HasPositiveWeights I)
    (hsplit : SatisfiesSplitAssignmentCondition I.graph I.terminalSet I.capacity I.weight) :
    I.n ≤ I.terminals.length + I.m := by
  have hnt_nd : (nontermList I).Nodup := List.nodup_range.filter _
  have hnt_lt : ∀ v ∈ nontermList I, v < I.adj.length := fun v hv =>
    List.mem_range.mp (List.mem_filter.mp hv).left
  have hnt_deg : ∀ v ∈ nontermList I, 1 ≤ (I.adj.getD v []).length := by
    intro v hv
    have hv_lt : v < I.n := hnt_lt v hv
    have hv_nt : (⟨v, hv_lt⟩ : Fin I.n) ∉ I.terminalSet := by
      have hnot := decide_eq_true_eq.mp (List.mem_filter.mp hv).right
      simp only [WeightedInstance.terminalSet, terminalSetOf, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact hnot
    obtain ⟨u, hadj⟩ := exists_adj_of_splitCond hpos hsplit hv_nt
    have hu_mem : (u : ℕ) ∈ I.adj.getD v [] := hadj
    exact List.length_pos_of_mem hu_mem
  have hle : (nontermList I).length ≤ I.m :=
    nodup_length_le_numEdges hnt_nd hnt_lt hnt_deg
  have hsum_len : (nontermList I).length + I.terminals.length = I.n := by
    have hcard_t : I.terminalSet.card = I.terminals.length := by
      rw [WeightedInstance.terminalSet, terminalSetOf]
      have h := sum_filter_fin_eq_list_map (N := I.n) hval.data.terminals_nodup
        hval.data.terminals_lt (fun _ => 1)
      simp only [Finset.sum_const, smul_eq_mul, mul_one, List.map_const', List.sum_replicate] at h
      exact h
    have hcard_nt : (univ.filter (· ∉ I.terminalSet)).card = (nontermList I).length := by
      have h := sum_filter_fin_eq_list_map (N := I.n) hnt_nd hnt_lt (fun _ => 1)
      simp only [Finset.sum_const, smul_eq_mul, mul_one, List.map_const', List.sum_replicate] at h
      rw [← h]
      congr 1; ext v
      have hvlt : (v : ℕ) < I.n := v.isLt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, nontermList, List.mem_filter,
        List.mem_range, hvlt, decide_eq_true_eq, WeightedInstance.terminalSet, terminalSetOf]
    have hpart := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin I.n)))
      (p := (· ∈ I.terminalSet))
    have h1 : univ.filter (· ∈ I.terminalSet) = I.terminalSet := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h1, Finset.card_univ, Fintype.card_fin, hcard_t, hcard_nt] at hpart
    omega
  omega

/-- Under `HasPositiveWeights I` and `SatisfiesSplitAssignmentCondition`, either `I.n = 0` or
`1 ≤ I.terminals.length`; in particular `I.n ≤ I.n * I.terminals.length`. -/
theorem weightedInstance_n_le_n_mul_k {I : WeightedInstance}
    (hpos : HasPositiveWeights I)
    (hsplit : SatisfiesSplitAssignmentCondition I.graph I.terminalSet I.capacity I.weight) :
    I.n ≤ I.n * I.terminals.length := by
  by_cases hn : I.n = 0
  · rw [hn, zero_mul]
  · have hk : 1 ≤ I.terminals.length := by
      by_contra hk0
      have hts : I.terminals = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hv0 : (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin I.n) ∉ I.terminalSet := by
        simp only [WeightedInstance.terminalSet, terminalSetOf, hts, Finset.mem_filter,
          Finset.mem_univ, List.not_mem_nil, and_false, not_false_eq_true]
      obtain ⟨α, hα⟩ := hsplit
      have hT : I.terminalSet = ∅ := by
        ext v; simp only [WeightedInstance.terminalSet, terminalSetOf, hts, Finset.mem_filter,
          Finset.mem_univ, List.not_mem_nil, and_false, Finset.notMem_empty]
      have h0 := hα.isSplitAssignment ⟨0, Nat.pos_of_ne_zero hn⟩ hv0
      rw [hT, Finset.sum_empty] at h0
      have hpos0 := hpos ⟨0, Nat.pos_of_ne_zero hn⟩ hv0
      omega
    exact Nat.le_mul_of_pos_right _ hk

/-- Under `GLWInv I S` and `HasPositiveWeights I`, every live non-terminal has an outgoing edge
in `S.adj`, so `S.nonterminals.length ≤ Algorithm.numEdges S.adj`. -/
theorem glwInv_nonterminals_le_edges {I : WeightedInstance} {S : Algorithm.GLWState}
    (hpos : HasPositiveWeights I) (hinv : GLWInv I S) :
    S.nonterminals.length ≤ Algorithm.numEdges S.adj := by
  have hnd : S.nonterminals.Nodup := hinv.alive_nodup.filter _
  have hlt : ∀ v ∈ S.nonterminals, v < S.adj.length := fun v hv =>
    hinv.adj_len.symm ▸ hinv.alive_lt v (List.mem_filter.mp hv).left
  have hdeg : ∀ v ∈ S.nonterminals, 1 ≤ (S.adj.getD v []).length := by
    intro v hv
    have hv_al : v ∈ S.alive := (List.mem_filter.mp hv).left
    have hv_notT : v ∉ S.terminals := decide_eq_true_eq.mp (List.mem_filter.mp hv).right
    have hv_lt : v < S.adj.length := hlt v hv
    have hv_ltI : v < I.n := hinv.alive_lt v hv_al
    let vl : { x : Fin S.adj.length // (x : ℕ) ∈ S.alive } := ⟨⟨v, hv_lt⟩, hv_al⟩
    have hvl_notT : vl ∉ liveTerminalSet S.adj S.alive S.terminals := by
      simp only [liveTerminalSet, Finset.mem_filter, Finset.mem_univ, true_and, vl]
      exact hv_notT
    have hpos_live : ∀ u : { x : Fin S.adj.length // (x : ℕ) ∈ S.alive },
        u ∉ liveTerminalSet S.adj S.alive S.terminals →
        0 < S.weights.getD (u.val : ℕ) 0 := by
      rintro ⟨⟨u, hu_ltS⟩, hu_al⟩ hu
      have hu_notT : u ∉ S.terminals := by
        simp only [liveTerminalSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu; exact hu
      have hu_notOrig : u ∉ I.terminals := fun hm =>
        hu_notT ((hinv.terminals_iff_orig u hu_al).mpr hm)
      have hu_ltI : u < I.n := hinv.alive_lt u hu_al
      have hnotSet : (⟨u, hu_ltI⟩ : Fin I.n) ∉ I.terminalSet := by
        simp only [WeightedInstance.terminalSet, terminalSetOf, Finset.mem_filter,
          Finset.mem_univ, true_and]; exact hu_notOrig
      have hwp := hpos ⟨u, hu_ltI⟩ hnotSet
      rw [hinv.weights_eq]
      exact hwp
    obtain ⟨u, hadj⟩ := exists_adj_of_splitCond hpos_live hinv.split_cond hvl_notT
    exact List.length_pos_of_mem hadj
  exact nodup_length_le_numEdges hnd hlt hdeg

/-- If every terminal in a duplicate-free list `ts` has an incoming edge from some vertex in a
duplicate-free list `ps` (`∀ p ∈ ps, p < adj.length`), then `ts.length ≤ Algorithm.numEdges adj`. -/
theorem terminals_le_numEdges_of_all_neighbor {adj : List (List ℕ)} {ps ts : List ℕ}
    (hps_nd : ps.Nodup) (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_nd : ts.Nodup)
    (hcov : ∀ t ∈ ts, ∃ p ∈ ps, t ∈ adj.getD p []) :
    ts.length ≤ Algorithm.numEdges adj := by
  let allEdges : List (ℕ × ℕ) := ps.flatMap fun p => (adj.getD p []).map (p, ·)
  have hsub : ts.toFinset ⊆ (allEdges.map Prod.snd).toFinset := by
    intro t ht
    obtain ⟨p, hp, htp⟩ := hcov t (List.mem_toFinset.mp ht)
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨(p, t), ?_, rfl⟩
    rw [List.mem_flatMap]
    exact ⟨p, hp, List.mem_map_of_mem htp⟩
  have hcard : ts.length ≤ allEdges.length := by
    calc ts.length = ts.toFinset.card := (List.toFinset_card_of_nodup hts_nd).symm
      _ ≤ (allEdges.map Prod.snd).toFinset.card := Finset.card_le_card hsub
      _ ≤ (allEdges.map Prod.snd).length := List.toFinset_card_le _
      _ = allEdges.length := List.length_map _
  have hall_le : allEdges.length ≤ Algorithm.numEdges adj := by
    have h1 : allEdges.length = (ps.map fun p => (adj.getD p []).length).sum := by
      simp only [allEdges, List.length_flatMap, List.length_map]
    rw [h1, ← sum_filter_fin_eq_list_map (N := adj.length) hps_nd hps_lt
      (fun p => (adj.getD p []).length)]
    have h2 : ∑ v ∈ univ.filter (fun v : Fin adj.length => (v : ℕ) ∈ ps), (adj.getD v.1 []).length ≤
        ∑ v : Fin adj.length, (adj.getD v.1 []).length :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have h3 : ∑ v : Fin adj.length, (adj.getD v.1 []).length = Algorithm.numEdges adj := by
      have hnd_r : (List.range adj.length).Nodup := List.nodup_range
      have hlt_r : ∀ v ∈ List.range adj.length, v < adj.length := fun _ hv => List.mem_range.mp hv
      have hfin := sum_filter_fin_eq_list_map (N := adj.length) hnd_r hlt_r
        (fun v => (adj.getD v []).length)
      have hfilt :
        univ.filter (fun v : Fin adj.length => (v : ℕ) ∈ List.range adj.length) = univ := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, List.mem_range, v.isLt, and_self]
      rw [hfilt] at hfin
      rw [hfin]
      unfold Algorithm.numEdges
      congr 1
      refine List.ext_getElem (by simp only [List.length_map, List.length_range]) fun i hi _ => ?_
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    omega
  omega

/-- If a matching saturates `ts` from `ps` in `adj`, then `ts.length ≤ Algorithm.numEdges adj`. -/
theorem terminals_le_numEdges_of_matching {adj : List (List ℕ)} {ps ts : List ℕ}
    {M : List (ℕ × ℕ)} (hps_nd : ps.Nodup) (hps_lt : ∀ p ∈ ps, p < adj.length) (hts_nd : ts.Nodup)
    (hM : Algorithm.IsTerminalMatching adj ps ts M) :
    ts.length ≤ Algorithm.numEdges adj :=
  terminals_le_numEdges_of_all_neighbor hps_nd hps_lt hts_nd fun t ht => by
    obtain ⟨pt, hptM, hpt2⟩ := List.mem_map.mp (hM.map_snd.symm ▸ ht)
    exact ⟨pt.1, hM.fst_mem pt hptM, hpt2 ▸ hM.is_edge pt hptM⟩

/-- Under `GLWInv I S`, `S.alive.length = S.nonterminals.length + S.terminals.length`. -/
theorem glwInv_alive_length_eq {I : WeightedInstance} {S : Algorithm.GLWState} (hinv : GLWInv I S) :
    S.alive.length = S.nonterminals.length + S.terminals.length := by
  have hpart : ∀ (l : List ℕ), l.length =
      (l.filter (· ∈ S.terminals)).length + (l.filter (· ∉ S.terminals)).length := by
    intro l; induction l with
    | nil => simp only [List.filter_nil, List.length_nil, Nat.add_zero]
    | cons a t ih =>
      by_cases ha : a ∈ S.terminals
      · simp only [List.filter_cons, ha, decide_true, not_true_eq_false, decide_false,
          ↓reduceIte, Bool.false_eq_true, List.length_cons]
        omega
      · simp only [List.filter_cons, ha, decide_false, not_false_eq_true, decide_true,
          ↓reduceIte, Bool.false_eq_true, List.length_cons]
        omega
  have h1 := hpart S.alive
  have h2 : (S.alive.filter (· ∈ S.terminals)).length = S.terminals.length := by
    have hnd1 : (S.alive.filter (· ∈ S.terminals)).Nodup := hinv.alive_nodup.filter _
    have hset : (S.alive.filter (· ∈ S.terminals)).toFinset = S.terminals.toFinset := by
      ext x
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨And.right, fun hx => ⟨hinv.terminals_sub_alive x hx, hx⟩⟩
    calc (S.alive.filter (· ∈ S.terminals)).length
        = (S.alive.filter (· ∈ S.terminals)).toFinset.card :=
          (List.toFinset_card_of_nodup hnd1).symm
      _ = S.terminals.toFinset.card := by rw [hset]
      _ = S.terminals.length := List.toFinset_card_of_nodup hinv.terminals_nodup
  unfold Algorithm.GLWState.nonterminals
  omega

/-- In Operation (iii) of Algorithm 4 (when a matching saturates `S.terminals`), the live graph
has `S.terminals.length ≤ Algorithm.numEdges S.adj` and
`S.alive.length ≤ 2 * Algorithm.numEdges S.adj`. -/
theorem glwInv_live_le_two_mul_edges_of_matching {I : WeightedInstance} {S : Algorithm.GLWState}
    {M : List (ℕ × ℕ)} (hpos : HasPositiveWeights I) (hinv : GLWInv I S)
    (hM : Algorithm.IsTerminalMatching S.adj S.nonterminals S.terminals M) :
    S.terminals.length ≤ Algorithm.numEdges S.adj ∧
      S.alive.length ≤ 2 * Algorithm.numEdges S.adj := by
  have hnt := glwInv_nonterminals_le_edges hpos hinv
  have hts := terminals_le_numEdges_of_matching (hinv.alive_nodup.filter _)
    (fun p hp => hinv.adj_len.symm ▸ hinv.alive_lt p (List.mem_filter.mp hp).left)
    hinv.terminals_nodup hM
  have hal := glwInv_alive_length_eq hinv
  omega

/-! ## Flow-size witnesses for `Asymptotics.lean` -/

/-- Every state satisfying `GLWInv I S` satisfies `IsValidWState S`. -/
theorem glwInv_toIsValidWState {I : WeightedInstance} {S : Algorithm.GLWState}
    (hinv : GLWInv I S) : IsValidWState S where
  isLiveAdj := hinv.isLiveAdj
  alive_nodup := hinv.alive_nodup
  alive_lt v hv := hinv.adj_len.symm ▸ hinv.alive_lt v hv
  terminals_nodup := hinv.terminals_nodup
  terminals_subset := hinv.terminals_sub_alive
  terminals_empty := hinv.isNormalized.terminals_empty
  capacities_length := hinv.capacities_len

/-- `MatchingFlowSize` witness for `matchingFlowInstance S.adj ps ts` when `ps` and `ts` each have
size at most `I.m` (as guaranteed after the `O(n + m)` pre-check). -/
theorem glwInv_matchingFlowSize {I : WeightedInstance} {S : Algorithm.GLWState}
    {ps ts : List ℕ} (hinv : GLWInv I S) (hm_le : Algorithm.numEdges S.adj ≤ I.m)
    (hps_nd : ps.Nodup) (hps_lt : ∀ p ∈ ps, p < S.adj.length)
    (hps_m : ps.length ≤ I.m) (hts_m : ts.length ≤ I.m) (hts_k : ts.length ≤ I.terminals.length) :
    MatchingFlowSize (matchingFlowInstance S.adj ps ts) I.n I.m I.terminals.length where
  n_le := by
    simp only [matchingFlowInstance]
    have := hinv.adj_len; omega
  m_le := by
    have hm1 := matchingFlowInstance_m_le (adj := S.adj) (ts := ts) hps_nd hps_lt
    unfold Algorithm.numEdges at hm_le
    omega
  cap_le := by
    have hc := matchingFlowInstance_maxCapacity_le S.adj ps ts
    omega
  cost_le := matchingFlowInstance_maxCost_le S.adj ps ts

/-- `CompactEssentialFlowSize` witness for `essentialFlowInstance adj' ts' v` on a compacted live
subgraph `(adj', ts')` with `adj'.length ≤ 2 * I.m`, `Algorithm.numEdges adj' ≤ I.m`, and
`ts'.length ≤ I.m`. -/
theorem compactEssentialFlowSize_of_bounds {adj' : List (List ℕ)} {ts' : List ℕ} {v m : ℕ}
    (hn : adj'.length ≤ 2 * m) (hm : Algorithm.numEdges adj' ≤ m) (hk : ts'.length ≤ m) :
    CompactEssentialFlowSize (essentialFlowInstance adj' ts' v) m :=
  EssentialFlowSize.toCompact
    { n_le := le_rfl
      m_le := by
        rw [essentialFlowInstance_m]
        have hm' : (adj'.map List.length).sum = Algorithm.numEdges adj' := rfl
        omega
      cap_le := essentialFlowInstance_maxCapacity_le adj' ts' v
      cost_le := essentialFlowInstance_maxCost_le adj' ts' v }
    hn hm hk

/-- `SplitCostFlowSize` witness for `splitCostLiveInstance S crt ess` under `GLWInv I S`. -/
theorem glwInv_splitCostFlowSize {I : WeightedInstance} {S : Algorithm.GLWState}
    (hinv : GLWInv I S) {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    (hess_nd : ∀ v ∈ S.nonterminals, (ess v).Nodup)
    (hess_sub : ∀ v ∈ S.nonterminals, ∀ t ∈ ess v, t ∈ S.terminals)
    (hcrt : ∀ v ∈ S.nonterminals, ∀ t ∈ ess v, crt v t ≤ I.n) :
    SplitCostFlowSize (splitCostLiveInstance S crt ess)
      I.n I.terminals.length (maxWeight I.terminalSet I.weight) := by
  have hS : IsValidWState S := glwInv_toIsValidWState hinv
  have hw : ∀ v ∈ S.nonterminals, S.weights.getD v 0 ≤ maxWeight I.terminalSet I.weight := by
    intro v hv
    have hv_al : v ∈ S.alive := (List.mem_filter.mp hv).left
    have hv_notT : v ∉ S.terminals := decide_eq_true_eq.mp (List.mem_filter.mp hv).right
    have hv_lt : v < I.n := hinv.alive_lt v hv_al
    have hv_notOrig : (⟨v, hv_lt⟩ : Fin I.n) ∉ I.terminalSet := by
      simp only [WeightedInstance.terminalSet, terminalSetOf, Finset.mem_filter,
        Finset.mem_univ, true_and]
      intro hm; exact hv_notT ((hinv.terminals_iff_orig v hv_al).mpr hm)
    rw [hinv.weights_eq]
    have hmem : (⟨v, hv_lt⟩ : Fin I.n) ∈ univ.filter (· ∉ I.terminalSet) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_notOrig⟩
    exact Finset.le_sup (f := I.weight) hmem
  have hsz := SplitCost.glwState_splitCostFlowSize hS hess_nd hess_sub hw
    (fun v hv t ht => hinv.adj_len.symm ▸ hcrt v hv t ht)
  have hk_le : S.terminals.length ≤ I.terminals.length := by
    have hsub : S.terminals.toFinset ⊆ I.terminals.toFinset := fun t ht =>
      List.mem_toFinset.mpr (hinv.terminals_sub_orig (List.mem_toFinset.mp ht))
    calc S.terminals.length = S.terminals.toFinset.card :=
          (List.toFinset_card_of_nodup hinv.terminals_nodup).symm
      _ ≤ I.terminals.toFinset.card := Finset.card_le_card hsub
      _ ≤ I.terminals.length := List.toFinset_card_le _
  have hn_eq : S.adj.length = I.n := hinv.adj_len
  refine ⟨by have := hsz.n_le; omega, ?_, by have := hsz.cap_le; rw [hn_eq] at this; exact this,
    by have := hsz.cost_le; omega⟩
  have hm := hsz.m_le
  rw [hn_eq] at hm
  have hmul : I.n * S.terminals.length ≤ I.n * I.terminals.length := Nat.mul_le_mul_left I.n hk_le
  omega

/-! ## Input length, `limbWidth`, and encode-size bounds for `WeightedInstance` -/

/-- Lower bound on `I.limbWords.length` in terms of `n`, `k`, and `m` for any valid
`WeightedInstance`. -/
theorem weightedInstance_limbWords_length_ge {I : WeightedInstance} (hval : I.IsValid) :
    3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ I.limbWords.length := by
  have henc : ∀ (l : List ℕ), 2 * l.length ≤ (l.flatMap (encodeNum I.limbWidth)).length := by
    intro l
    rw [List.length_flatMap]
    exact SplitCost.mul_le_sum_map (fun a => (encodeNum I.limbWidth a).length) l 2 fun a _ => by
      rw [Lib.encodeNum_length]; omega
  have hc := henc I.capacities
  have hw := henc I.weights
  have hcap_len : I.capacities.length = I.terminals.length := hval.data.capacities_length
  have hwt_len : I.weights.length = I.n := hval.weights_length
  simp only [WeightedInstance.limbWords, List.length_cons, List.length_append, List.length_map,
    List.length_flatten, WeightedInstance.m, WeightedInstance.n] at hwt_len ⊢
  omega

/-- Helper: adjacency-list bit contribution in `WeightedInstance.bitLength`. -/
private theorem weightedInstance_adj_bits_le {I : WeightedInstance} (hval : I.IsValid)
    (hn_bl : I.n ≤ I.bitLength) :
    (I.adj.map fun l => numBits l.length + (l.map numBits).sum).sum ≤
      I.limbWidth * ((I.adj.map List.length).length + I.adj.flatten.length) := by
  have hnb_le : ∀ a, a ≤ I.bitLength → numBits a ≤ I.limbWidth := fun a ha => by
    unfold numBits WeightedInstance.limbWidth
    have := Nat.log_mono_right (b := 2) ha
    omega
  have hlen_bl : ∀ l ∈ I.adj, l.length ≤ I.bitLength := fun l hl => by
    have h1 : 1 * l.length ≤ (l.map numBits).sum :=
      SplitCost.mul_le_sum_map numBits l 1 fun a _ => SplitCost.one_le_numBits a
    have h2 := List.le_sum_of_mem
      (List.mem_map_of_mem (f := fun r : List ℕ => numBits r.length + (r.map numBits).sum) hl)
    unfold WeightedInstance.bitLength; omega
  have h1 : (I.adj.map fun l => numBits l.length).sum ≤ I.adj.length * I.limbWidth :=
    SplitCost.sum_map_le_mul (fun l => numBits l.length) I.adj I.limbWidth fun l hl =>
      hnb_le l.length (hlen_bl l hl)
  have h2 : (I.adj.map fun l => (l.map numBits).sum).sum ≤ I.adj.flatten.length * I.limbWidth := by
    rw [SplitCost.sum_map_sum_eq_sum_flatten]
    refine SplitCost.sum_map_le_mul numBits I.adj.flatten I.limbWidth fun u hu => ?_
    obtain ⟨l, hl, hul⟩ := List.mem_flatten.mp hu
    exact hnb_le u ((hval.data.adj_lt l hl u hul).le.trans hn_bl)
  have hadd : ∀ (ls : List (List ℕ)),
      (ls.map fun l => numBits l.length + (l.map numBits).sum).sum =
      (ls.map fun l => numBits l.length).sum + (ls.map fun l => (l.map numBits).sum).sum := by
    intro ls; induction ls with
    | nil => rfl
    | cons l ls ih => simp only [List.map_cons, List.sum_cons]; omega
  rw [hadd, List.length_map]
  nlinarith

/-- For every valid `WeightedInstance`, `I.bitLength ≤ I.limbWidth * I.limbWords.length`. -/
theorem weightedInstance_bitLength_le_limbWidth_mul {I : WeightedInstance} (hval : I.IsValid) :
    I.bitLength ≤ I.limbWidth * I.limbWords.length := by
  have hℓ : 1 ≤ I.limbWidth := by unfold WeightedInstance.limbWidth; omega
  have hnb_le : ∀ a, a ≤ I.bitLength → numBits a ≤ I.limbWidth := fun a ha => by
    unfold numBits WeightedInstance.limbWidth
    have := Nat.log_mono_right (b := 2) ha
    omega
  have hn_bl : I.n ≤ I.bitLength := by
    have hw : 1 * I.weights.length ≤ (I.weights.map numBits).sum :=
      SplitCost.mul_le_sum_map numBits I.weights 1 fun a _ => SplitCost.one_le_numBits a
    rw [hval.weights_length, one_mul] at hw
    unfold WeightedInstance.bitLength WeightedInstance.n; omega
  have hk_bl : I.terminals.length ≤ I.bitLength := by
    have ht : 1 * I.terminals.length ≤ (I.terminals.map numBits).sum :=
      SplitCost.mul_le_sum_map numBits I.terminals 1 fun a _ => SplitCost.one_le_numBits a
    rw [one_mul] at ht; unfold WeightedInstance.bitLength; omega
  have hterms : (I.terminals.map numBits).sum ≤ I.limbWidth * I.terminals.length := by
    have := SplitCost.sum_map_le_mul numBits I.terminals I.limbWidth fun t ht =>
      hnb_le t ((hval.data.terminals_lt t ht).le.trans hn_bl)
    rw [mul_comm] at this; exact this
  have hcaps : (I.capacities.map numBits).sum ≤
      I.limbWidth * (I.capacities.flatMap (encodeNum I.limbWidth)).length :=
    SplitCost.sum_map_le_mul_length_flatMap numBits (encodeNum I.limbWidth) I.limbWidth
      I.capacities fun a _ => SplitCost.numBits_le_mul_encodeNum_length hℓ
  have hweights : (I.weights.map numBits).sum ≤
      I.limbWidth * (I.weights.flatMap (encodeNum I.limbWidth)).length :=
    SplitCost.sum_map_le_mul_length_flatMap numBits (encodeNum I.limbWidth) I.limbWidth
      I.weights fun a _ => SplitCost.numBits_le_mul_encodeNum_length hℓ
  have hadj := weightedInstance_adj_bits_le hval hn_bl
  have hn_nb := hnb_le I.n hn_bl
  have hk_nb := hnb_le I.terminals.length hk_bl
  unfold WeightedInstance.bitLength
  simp only [WeightedInstance.limbWords, List.length_cons, List.length_append]
  nlinarith

/-- Quadratic bound `I.bitLength ≤ 2 * I.limbWords.length ^ 2` for every valid
`WeightedInstance`. -/
theorem weightedInstance_bitLength_le_two_mul_sq {I : WeightedInstance} (hval : I.IsValid) :
    I.bitLength ≤ 2 * I.limbWords.length ^ 2 := by
  have hL : 3 ≤ I.limbWords.length := by
    have := weightedInstance_limbWords_length_ge hval; omega
  exact SplitCost.le_two_mul_sq_of_le_log_mul hL
    (weightedInstance_bitLength_le_limbWidth_mul hval)

/-- `2 ^ I.limbWidth ≤ 4 * I.limbWords.length ^ 2` for every valid `WeightedInstance`. -/
theorem weightedInstance_two_pow_limbWidth_le {I : WeightedInstance} (hval : I.IsValid) :
    2 ^ I.limbWidth ≤ 4 * I.limbWords.length ^ 2 := by
  have hbl := weightedInstance_bitLength_le_two_mul_sq hval
  have hpos : I.bitLength ≠ 0 := by
    unfold WeightedInstance.bitLength
    have := SplitCost.one_le_numBits I.n
    omega
  have hpow : 2 ^ Nat.log 2 I.bitLength ≤ I.bitLength := Nat.pow_log_le_self 2 hpos
  unfold WeightedInstance.limbWidth
  rw [Nat.pow_succ]
  omega

/-- `numBits (nontermWeightSum I) ≤ 4 * I.limbWords.length ^ 2` for every valid
`WeightedInstance`. -/
theorem weightedInstance_nontermWeightSum_numBits_le {I : WeightedInstance} (hval : I.IsValid) :
    numBits (nontermWeightSum I) ≤ 4 * I.limbWords.length ^ 2 := by
  have hL : 3 ≤ I.limbWords.length := by
    have := weightedInstance_limbWords_length_ge hval; omega
  have hW_le : nontermWeightSum I ≤ I.n * maxWeight I.terminalSet I.weight :=
    liveWeight_initialWState_le I
  have hnb_mul := SplitCost.numBits_mul_le I.n (maxWeight I.terminalSet I.weight)
  have hbl := weightedInstance_bitLength_le_two_mul_sq hval
  have hn_le : numBits I.n ≤ 2 * I.limbWords.length ^ 2 :=
    (by unfold WeightedInstance.bitLength; omega : numBits I.n ≤ I.bitLength).trans hbl
  have hwmax_le : numBits (maxWeight I.terminalSet I.weight) ≤ 2 * I.limbWords.length ^ 2 := by
    by_cases hne : (univ.filter (· ∉ I.terminalSet)).Nonempty
    · obtain ⟨v, _, hsup⟩ := Finset.exists_mem_eq_sup _ hne I.weight
      have hv_w : I.weight v ∈ I.weights := by
        unfold WeightedInstance.weight
        have hvlt : v.1 < I.weights.length := by rw [hval.weights_length]; exact v.isLt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvlt, Option.getD_some]
        exact List.getElem_mem hvlt
      have h1 : numBits (I.weight v) ≤ I.bitLength := by
        have := List.le_sum_of_mem (List.mem_map_of_mem (f := numBits) hv_w)
        unfold WeightedInstance.bitLength; omega
      rw [maxWeight, hsup]
      exact h1.trans hbl
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [maxWeight, hne, Finset.sup_empty, Nat.bot_eq_zero]
      simp only [numBits, Nat.log_zero_right]
      nlinarith
  exact (SplitCost.numBits_mono hW_le).trans (hnb_mul.trans (by omega))

/-- Real logarithmic bound on `Lib.numDigits I.limbWidth (nontermWeightSum I)`. -/
theorem weightedInstance_numDigits_W_le_log (I : WeightedInstance) :
    (Lib.numDigits I.limbWidth (nontermWeightSum I) : ℝ) ≤
      (Real.log 2)⁻¹ * Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) + 1 := by
  have hℓ : 1 ≤ I.limbWidth := by unfold WeightedInstance.limbWidth; omega
  have h1 : Lib.numDigits I.limbWidth (nontermWeightSum I) ≤
      Nat.log 2 (I.n * maxWeight I.terminalSet I.weight) + 1 :=
    (SplitCost.numDigits_le_numBits hℓ).trans
      (SplitCost.numBits_mono (liveWeight_initialWState_le I))
  have h1r : (Lib.numDigits I.limbWidth (nontermWeightSum I) : ℝ) ≤
      (Nat.log 2 (I.n * maxWeight I.terminalSet I.weight) : ℝ) + 1 := by
    exact_mod_cast h1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : (2 : ℝ) ^ Nat.log 2 (I.n * maxWeight I.terminalSet I.weight) ≤
      (I.n : ℝ) * maxWeight I.terminalSet I.weight + 2 := by
    by_cases h0 : I.n * maxWeight I.terminalSet I.weight = 0
    · rw [h0, Nat.log_zero_right, pow_zero]
      have : (0 : ℝ) ≤ (I.n : ℝ) * maxWeight I.terminalSet I.weight := by positivity
      linarith
    · have hp : 2 ^ Nat.log 2 (I.n * maxWeight I.terminalSet I.weight) ≤
          I.n * maxWeight I.terminalSet I.weight := Nat.pow_log_le_self 2 h0
      have hpr : ((2 ^ Nat.log 2 (I.n * maxWeight I.terminalSet I.weight) : ℕ) : ℝ) ≤
          ((I.n * maxWeight I.terminalSet I.weight : ℕ) : ℝ) := Nat.cast_le.mpr hp
      push_cast at hpr
      linarith
  have hlog_le : (Nat.log 2 (I.n * maxWeight I.terminalSet I.weight) : ℝ) * Real.log 2 ≤
      Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpow
  have hdiv : (Nat.log 2 (I.n * maxWeight I.terminalSet I.weight) : ℝ) ≤
      (Real.log 2)⁻¹ * Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) := by
    rw [inv_mul_eq_div, le_div_iff₀ hlog2]
    exact hlog_le
  linarith

/-- Quadratic bit-length bound on `nontermWeightSum I + 1` (the lowered-capacity bound). -/
theorem weightedInstance_capBound_numBits_le {I : WeightedInstance} (hval : I.IsValid) :
    numBits (nontermWeightSum I + 1) ≤ 5 * I.limbWords.length ^ 2 := by
  have hL : 3 ≤ I.limbWords.length := by
    have := weightedInstance_limbWords_length_ge hval; omega
  have h1 : numBits (nontermWeightSum I + 1) ≤ numBits (nontermWeightSum I) + 1 := by
    unfold numBits
    by_cases h0 : nontermWeightSum I = 0
    · rw [h0]; decide
    · have hle : nontermWeightSum I + 1 ≤ nontermWeightSum I * 2 := by omega
      have hlog := (Nat.log_mono_right (b := 2) hle).trans_eq
        (Nat.log_mul_base (by decide : 1 < 2) h0)
      omega
  have h2 := weightedInstance_nontermWeightSum_numBits_le hval
  have hsq : 1 ≤ I.limbWords.length ^ 2 := Nat.one_le_pow 2 _ (by omega)
  omega

/-- Real logarithmic bound on `Lib.numDigits I.limbWidth (nontermWeightSum I + 1)`. -/
theorem weightedInstance_numDigits_capBound_le_log (I : WeightedInstance) :
    (Lib.numDigits I.limbWidth (nontermWeightSum I + 1) : ℝ) ≤
      (Real.log 2)⁻¹ * Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) + 1 := by
  have hℓ : 1 ≤ I.limbWidth := by unfold WeightedInstance.limbWidth; omega
  have h1 : Lib.numDigits I.limbWidth (nontermWeightSum I + 1) ≤
      Nat.log 2 (I.n * maxWeight I.terminalSet I.weight + 1) + 1 :=
    (SplitCost.numDigits_le_numBits hℓ).trans
      (SplitCost.numBits_mono (Nat.add_le_add_right (liveWeight_initialWState_le I) 1))
  have h1r : (Lib.numDigits I.limbWidth (nontermWeightSum I + 1) : ℝ) ≤
      (Nat.log 2 (I.n * maxWeight I.terminalSet I.weight + 1) : ℝ) + 1 := by
    exact_mod_cast h1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : (2 : ℝ) ^ Nat.log 2 (I.n * maxWeight I.terminalSet I.weight + 1) ≤
      (I.n : ℝ) * maxWeight I.terminalSet I.weight + 2 := by
    have hp : 2 ^ Nat.log 2 (I.n * maxWeight I.terminalSet I.weight + 1) ≤
        I.n * maxWeight I.terminalSet I.weight + 1 :=
      Nat.pow_log_le_self 2 (by omega)
    have hpr : ((2 ^ Nat.log 2 (I.n * maxWeight I.terminalSet I.weight + 1) : ℕ) : ℝ) ≤
        ((I.n * maxWeight I.terminalSet I.weight + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hp
    push_cast at hpr
    linarith
  have hlog_le : (Nat.log 2 (I.n * maxWeight I.terminalSet I.weight + 1) : ℝ) * Real.log 2 ≤
      Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpow
  have hdiv : (Nat.log 2 (I.n * maxWeight I.terminalSet I.weight + 1) : ℝ) ≤
      (Real.log 2)⁻¹ * Real.log ((I.n : ℝ) * maxWeight I.terminalSet I.weight + 2) := by
    rw [inv_mul_eq_div, le_div_iff₀ hlog2]
    exact hlog_le
  linarith

/-! ## Encode-size and word-width envelope bounds -/

/-- Generic quadratic encode-size bound for any valid flow instance whose parameters `n, m, U, C`
are each at most `L` (`3 ≤ L`) and whose demands are all `0`. -/
theorem zeroDemand_encode_size_le_sq {inst : MinCostFlow.Instance} {L : ℕ}
    (hval : inst.IsValid) (hL : 3 ≤ L)
    (hn : inst.n ≤ L) (hm : inst.m ≤ L)
    (hcap : inst.maxCapacity ≤ L) (hcost : inst.maxCost ≤ L)
    (hdem0 : ∀ d ∈ inst.demand, d = 0) :
    inst.encode.length + inst.encode.foldr max 0 + 2 ≤ 64 * L ^ 2 := by
  have hint_le : ∀ a : ℕ, a ≤ L → intBits (a : ℤ) ≤ L + 1 := fun a ha => by
    unfold intBits; simp only [Int.natAbs_natCast]
    by_cases ha0 : a = 0
    · rw [ha0, Nat.log_zero_right]; omega
    · have := Nat.log_lt_self 2 ha0; omega
  have hedge : ∀ e ∈ inst.edges, Edge.bits e ≤ 5 * (L + 1) := fun e he => by
    have hends := hval.left e he
    have ht := hint_le e.tail (hends.left.le.trans hn)
    have hh := hint_le e.head (hends.right.le.trans hn)
    have hmem_cap : max e.lower.natAbs e.upper.natAbs ≤ inst.maxCapacity :=
      SplitCost.mem_le_foldr_max (List.mem_append_left _ (List.mem_map_of_mem he))
    have hl : intBits e.lower ≤ L + 1 := by
      have := hint_le e.lower.natAbs ((le_max_left _ _).trans (hmem_cap.trans hcap))
      simpa only [intBits, Int.natAbs_natCast] using this
    have hu : intBits e.upper ≤ L + 1 := by
      have := hint_le e.upper.natAbs ((le_max_right _ _).trans (hmem_cap.trans hcap))
      simpa only [intBits, Int.natAbs_natCast] using this
    have hmem_c : e.cost.natAbs ≤ inst.maxCost :=
      SplitCost.mem_le_foldr_max (List.mem_map_of_mem (f := fun e' : Edge => e'.cost.natAbs) he)
    have hc : intBits e.cost ≤ L + 1 := by
      have := hint_le e.cost.natAbs (hmem_c.trans hcost)
      simpa only [intBits, Int.natAbs_natCast] using this
    unfold Edge.bits; omega
  have hdem : (inst.demand.map intBits).sum ≤ 2 * L := by
    have h1 := SplitCost.sum_map_le_mul intBits inst.demand 2 fun d hd => by
      rw [hdem0 d hd]; simp only [intBits, Int.natAbs_zero, Nat.log_zero_right, le_refl]
    rw [hval.right] at h1; omega
  have hbl : inst.bitLength ≤ 12 * L ^ 2 := by
    have hesum : (inst.edges.map Edge.bits).sum ≤ inst.m * (5 * (L + 1)) :=
      SplitCost.sum_map_le_mul Edge.bits inst.edges (5 * (L + 1)) hedge
    have h1 := hint_le inst.n hn
    have h2 := hint_le inst.m hm
    unfold MinCostFlow.Instance.bitLength
    nlinarith
  have hsz_le := SplitCost.instance_encode_size_le hval
  have hsq : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L (by omega)
  omega

/-- The total weight of live non-terminals under `GLWInv` is at most `nontermWeightSum I`. -/
private theorem glwInv_liveWeight_sum_le {I : WeightedInstance} {S : Algorithm.GLWState}
    (hinv : GLWInv I S) :
    (S.nonterminals.map fun v => S.weights.getD v 0).sum ≤ nontermWeightSum I := by
  have hnd1 : S.nonterminals.Nodup := hinv.alive_nodup.filter _
  have hlt1 : ∀ v ∈ S.nonterminals, v < I.n := fun v hv =>
    hinv.alive_lt v (List.mem_filter.mp hv).left
  have hsub : (univ.filter fun v : Fin I.n => (v : ℕ) ∈ S.nonterminals) ⊆
      univ.filter (· ∉ I.terminalSet) := by
    intro v hv
    have hvm := (Finset.mem_filter.mp hv).right
    have hval_v : (v : ℕ) ∈ S.alive := (List.mem_filter.mp hvm).left
    have hv_nt : (v : ℕ) ∉ S.terminals := decide_eq_true_eq.mp (List.mem_filter.mp hvm).right
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩
    simp only [WeightedInstance.terminalSet, terminalSetOf, Finset.mem_filter,
      Finset.mem_univ, true_and] at hm
    exact hv_nt ((hinv.terminals_iff_orig v.1 hval_v).mpr hm)
  rw [nontermWeightSum_eq_liveWeight, liveWeight_initialWState_eq_finset_sum]
  rw [← sum_filter_fin_eq_list_map (N := I.n) hnd1 hlt1 (fun v => S.weights.getD v 0)]
  calc ∑ v ∈ univ.filter (fun v : Fin I.n => (v : ℕ) ∈ S.nonterminals), S.weights.getD v.1 0
      = ∑ v ∈ univ.filter (fun v : Fin I.n => (v : ℕ) ∈ S.nonterminals), I.weight v := by
        refine Finset.sum_congr rfl fun v _ => by rw [hinv.weights_eq]; rfl
    _ ≤ ∑ v ∈ univ.filter (· ∉ I.terminalSet), I.weight v :=
        Finset.sum_le_sum_of_subset hsub

/-- Quadratic edge-count bound `m ≤ L ^ 2` from `3 + 3k + 3n ≤ L` and `m ≤ n + n * k + k`. -/
private theorem splitCost_m_le_sq {n k m L : ℕ} (hge : 3 + 3 * k + 3 * n ≤ L)
    (hml : m ≤ n + n * k + k) : m ≤ L ^ 2 := by
  have hL : 3 ≤ L := by omega
  have hsub : n ≤ L / 3 ∧ k ≤ L / 3 := by omega
  have hnk : n * k ≤ (L / 3) * (L / 3) := Nat.mul_le_mul hsub.left hsub.right
  have hdiv : 9 * ((L / 3) * (L / 3)) ≤ L ^ 2 := by
    have h3L : 3 * (L / 3) ≤ L := Nat.mul_div_le L 3
    calc 9 * ((L / 3) * (L / 3)) = (3 * (L / 3)) * (3 * (L / 3)) := by ring
      _ ≤ L * L := Nat.mul_le_mul h3L h3L
      _ = L ^ 2 := (sq L).symm
  have hLsq : 3 * L ≤ L ^ 2 := by
    calc 3 * L ≤ L * L := Nat.mul_le_mul_right L hL
      _ = L ^ 2 := (sq L).symm
  omega

/-- Helper: combines `intBits` bounds for `n + 2`, `m`, `n`, and `W` into a quartic bound on
`inst.bitLength`. -/
private theorem splitCost_bitLength_le_quartic {L m n W bl : ℕ} (hL : 3 ≤ L) (hm_le : m ≤ L ^ 2)
    (hint_n2 : intBits ((n : ℤ) + 2) ≤ L) (hint_m : intBits (m : ℤ) ≤ L ^ 2 + 2)
    (hint_n : intBits (n : ℤ) ≤ L) (hint_W : intBits (W : ℤ) ≤ 4 * L ^ 2 + 1)
    (hbl : bl ≤ intBits ((n : ℤ) + 2) + intBits (m : ℤ) +
      m * (2 * intBits ((n : ℤ) + 2) + 2 + intBits (W : ℤ) + intBits (n : ℤ)) +
      2 * n + 2 * intBits (W : ℤ))
    (hn_le : 3 * n + 3 ≤ L) :
    bl ≤ 14 * L ^ 4 := by
  have hL_le_sq : 3 * L ≤ L ^ 2 := by
    calc 3 * L ≤ L * L := Nat.mul_le_mul_right L hL
      _ = L ^ 2 := (sq L).symm
  have h1 : 2 * intBits ((n : ℤ) + 2) + 2 + intBits (W : ℤ) + intBits (n : ℤ) ≤ 6 * L ^ 2 := by
    omega
  have h2 : m * (2 * intBits ((n : ℤ) + 2) + 2 + intBits (W : ℤ) + intBits (n : ℤ)) ≤
      6 * L ^ 4 := by
    calc m * _ ≤ L ^ 2 * (6 * L ^ 2) := Nat.mul_le_mul hm_le h1
      _ = 6 * L ^ 4 := by ring
  have hsq_le_4 : 9 * L ^ 2 ≤ L ^ 4 := by
    have h9 : 9 ≤ L ^ 2 := by
      calc 9 = 3 * 3 := by decide
        _ ≤ L * L := Nat.mul_le_mul hL hL
        _ = L ^ 2 := (sq L).symm
    calc 9 * L ^ 2 ≤ L ^ 2 * L ^ 2 := Nat.mul_le_mul_right _ h9
      _ = L ^ 4 := by ring
  omega

/-- Cubic encode-size bound for `splitCostLiveInstance S crt ess` during a run of Algorithm 4
on a valid `WeightedInstance` `I`: at most `64 * I.limbWords.length ^ 4`. -/
theorem glwInv_splitCost_encode_size_le {I : WeightedInstance} {S : Algorithm.GLWState}
    (hval : I.IsValid) (hinv : GLWInv I S) {crt : ℕ → ℕ → ℕ} {ess : ℕ → List ℕ}
    (hess_nd : ∀ v ∈ S.nonterminals, (ess v).Nodup)
    (hess_sub : ∀ v ∈ S.nonterminals, ∀ t ∈ ess v, t ∈ S.terminals)
    (hcrt : ∀ v ∈ S.nonterminals, ∀ t ∈ ess v, crt v t ≤ I.n) :
    let inst := splitCostLiveInstance S crt ess
    inst.encode.length + inst.encode.foldr max 0 + 2 ≤ 64 * I.limbWords.length ^ 4 := by
  intro inst
  set L := I.limbWords.length
  have hge := weightedInstance_limbWords_length_ge hval
  have hL : 3 ≤ L := by omega
  have hinst_val : inst.IsValid :=
    splitCostLiveInstance_isValid (glwInv_toIsValidWState hinv) crt hess_nd hess_sub
  have hsz := glwInv_splitCostFlowSize hinv hess_nd hess_sub hcrt
  have hW_le := glwInv_liveWeight_sum_le hinv
  have hbl := SplitCost.splitCostFlowInstance_bitLength_le (C := I.n) hinst_val
    (fun v hv t ht => hcrt v hv t ht)
  have hn_eq : S.adj.length = I.n := hinv.adj_len
  have hinst_eq : inst = splitCostFlowInstance I.n S.nonterminals S.terminals S.capacities
      (fun v => S.weights.getD v 0) crt ess := by
    dsimp only [inst, splitCostLiveInstance]; rw [hn_eq]
  rw [hn_eq, ← hinst_eq] at hbl
  have hm_le : inst.m ≤ L ^ 2 := splitCost_m_le_sq (by omega) hsz.m_le
  have hint_n2 : intBits ((I.n : ℤ) + 2) ≤ L := by
    have hlog : Nat.log 2 (I.n + 2) < I.n + 2 := Nat.log_lt_self 2 (by omega)
    have hcast : ((I.n : ℤ) + 2).natAbs = I.n + 2 := by omega
    unfold intBits; rw [hcast]; omega
  have hint_m : intBits (inst.m : ℤ) ≤ L ^ 2 + 2 := by
    have hlog : Nat.log 2 inst.m ≤ inst.m := Nat.log_le_self 2 inst.m
    unfold intBits; simp only [Int.natAbs_natCast]; omega
  have hint_n : intBits (I.n : ℤ) ≤ L :=
    (SplitCost.intBits_mono (by simp only [Int.natAbs_natCast]; omega)).trans hint_n2
  have hW_bits : numBits (S.nonterminals.map fun v => S.weights.getD v 0).sum ≤ 4 * L ^ 2 :=
    (SplitCost.numBits_mono hW_le).trans (weightedInstance_nontermWeightSum_numBits_le hval)
  have hint_W : intBits ((S.nonterminals.map fun v => S.weights.getD v 0).sum : ℤ) ≤
      4 * L ^ 2 + 1 := by
    rw [Lib.intBits_eq_numBits_succ]; simp only [Int.natAbs_natCast]; omega
  have hbl_bound : inst.bitLength ≤ 14 * L ^ 4 :=
    splitCost_bitLength_le_quartic hL hm_le hint_n2 hint_m hint_n hint_W hbl (by omega)
  have hsz_le := SplitCost.instance_encode_size_le hinst_val
  have hpow4 : 1 ≤ L ^ 4 := Nat.one_le_pow 4 L (by omega)
  omega

/-- Word-size envelope lemma: for any multiplier `c ≥ 1` and polynomial degree `d ≥ 1`, if
`enc.length + enc.foldr max 0 + 2 ≤ 64 * L ^ d` (with `3 ≤ L`), then
`2 ^ wordSize c enc ≤ (L + 1) ^ (c * (d + 5))`. -/
theorem two_pow_wordSize_le_pow {c d L : ℕ} {enc : List ℕ} (hL : 3 ≤ L)
    (henc : enc.length + enc.foldr max 0 + 2 ≤ 64 * L ^ d) :
    2 ^ wordSize c enc ≤ (L + 1) ^ (c * (d + 5)) := by
  have h1 : 2 ^ (Nat.log 2 (enc.length + enc.foldr max 0 + 2) + 1) ≤ 128 * L ^ d := by
    have hpos : enc.length + enc.foldr max 0 + 2 ≠ 0 := by omega
    have hp := Nat.pow_log_le_self 2 hpos
    rw [Nat.pow_succ]; omega
  have h2 : 128 * L ^ d ≤ (L + 1) ^ (d + 5) := by
    have h128 : 128 ≤ (L + 1) ^ 5 := by
      have : 4 ^ 5 = 1024 := by decide
      have : 4 ^ 5 ≤ (L + 1) ^ 5 := Nat.pow_le_pow_left (by omega) 5
      omega
    have hLd : L ^ d ≤ (L + 1) ^ d := Nat.pow_le_pow_left (by omega) d
    calc 128 * L ^ d ≤ (L + 1) ^ 5 * (L + 1) ^ d := Nat.mul_le_mul h128 hLd
      _ = (L + 1) ^ (5 + d) := (Nat.pow_add _ _ _).symm
      _ = (L + 1) ^ (d + 5) := by rw [Nat.add_comm 5 d]
  have hstep : 2 ^ (Nat.log 2 (enc.length + enc.foldr max 0 + 2) + 1) ≤ (L + 1) ^ (d + 5) :=
    h1.trans h2
  calc 2 ^ wordSize c enc
      = (2 ^ (Nat.log 2 (enc.length + enc.foldr max 0 + 2) + 1)) ^ c := by
        unfold wordSize; rw [Nat.mul_comm, Nat.pow_mul]
    _ ≤ ((L + 1) ^ (d + 5)) ^ c := Nat.pow_le_pow_left hstep c
    _ = (L + 1) ^ (c * (d + 5)) := by rw [← Nat.pow_mul, Nat.mul_comm]

/-- For `w ≥ logWidth k₀ L`, `(L + 1) ^ k₀ ≤ 2 ^ w`. -/
theorem pow_le_two_pow_of_logWidth {k₀ L w : ℕ} (hw : logWidth k₀ L ≤ w) :
    (L + 1) ^ k₀ ≤ 2 ^ w := by
  have hbase : L + 1 ≤ 2 ^ (Nat.log 2 L + 1) :=
    Nat.lt_pow_succ_log_self (by decide) L
  have hpow : (L + 1) ^ k₀ ≤ (2 ^ (Nat.log 2 L + 1)) ^ k₀ :=
    Nat.pow_le_pow_left hbase k₀
  have heq : (2 ^ (Nat.log 2 L + 1)) ^ k₀ = 2 ^ logWidth k₀ L := by
    rw [← Nat.pow_mul, Nat.mul_comm]; rfl
  rw [heq] at hpow
  exact hpow.trans (Nat.pow_le_pow_right (by decide) hw)

end Papers.arxiv_2608_30945.RAM.Weighted

end
