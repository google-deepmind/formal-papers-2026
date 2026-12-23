/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Assign.MinCostSplit
public import Papers.arxiv_2608_30945.GLW.Invariant
public import Papers.arxiv_2608_30945.GLW.Oracles
import Papers.arxiv_2608_30945.Bridge.Choices
import Papers.arxiv_2608_30945.Bridge.Iso
import Papers.arxiv_2608_30945.Flow.EssentialSpec
import Papers.arxiv_2608_30945.GL.State
import Papers.arxiv_2608_30945.Unweighted.Shift
import Papers.arxiv_2608_30945.Weighted.Shift

/-!
# Finding a removable secondary edge (Lemma 5.5, procedure part)

Formalizes the algorithmic part of Lemma 5.5 (Algorithm 4, lines 15–21,
`Algorithm.GLWState.removeSafeEdgeWith` and `Algorithm.GLWState.removeSafeEdge`):

* Given a matching `M` returned by any matching oracle satisfying `IsMatchingOracle` and no
  pre-terminal of out-degree one (`Algorithm.findLeaf = none`), `Algorithm.secondaryEdges` returns
  a list `E` of secondary edges giving an `IsMatchingWithSecondary` on `liveGraph S.adj S.alive`.
* The list-level criticality cost `S.criticalityCost E` agrees with the graph-level
  `criticalityCost` (Definition 4.10) on `liveGraph S.adj S.alive` and is bounded by
  `S.terminals.length ≤ S.alive.length`.
* `lemma_5_5_with` (and its instance `lemma_5_5`): using any split-assignment oracle satisfying
  `IsSplitAssignmentOracle` and `lemma_5_5_removable` for the graph-level existence of a
  non-critical secondary edge, `S.removeSafeEdgeWith assignOracle M` returns `some S'` preserving
  `GLWInv I` and strictly decreasing `glwMeasure`.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

section MatchingAndCost

private abbrev LiveV (S : Algorithm.GLWState) :=
  {v : Fin S.adj.length // (v : ℕ) ∈ S.alive}

/-- Helper: every entry of `S.nonterminals` is alive, not a terminal, and `< S.adj.length`. -/
private lemma mem_nonterminals_iff {S : Algorithm.GLWState} {v : ℕ} :
    v ∈ S.nonterminals ↔ v ∈ S.alive ∧ v ∉ S.terminals := by
  simp only [Algorithm.GLWState.nonterminals, List.mem_filter, decide_eq_true_eq]

/-- Helper: `terminalMatching` hypotheses hold on any state satisfying `GLWInv`. -/
private lemma terminalMatching_hyps {I : WeightedInstance} {S : Algorithm.GLWState}
    (h : GLWInv I S) :
    S.nonterminals.Nodup ∧ S.terminals.Nodup ∧ List.Disjoint S.nonterminals S.terminals ∧
      (∀ p ∈ S.nonterminals, p < S.adj.length) ∧ (∀ t ∈ S.terminals, t < S.adj.length) := by
  refine ⟨h.alive_nodup.filter _, h.terminals_nodup, ?_, ?_, fun t ht => h.terminals_lt ht⟩
  · intro x hx
    exact (mem_nonterminals_iff.mp hx).2
  · intro p hp
    exact h.adj_len.symm ▸ h.alive_lt p (mem_nonterminals_iff.mp hp).1

/-- Helper: `secondaryEdges S.adj M` returns `some E` when `findLeaf = none` and `M` is a
terminal matching. -/
private lemma exists_secondaryEdges {I : WeightedInstance} {S : Algorithm.GLWState}
    (h : GLWInv I S) (hleaf : Algorithm.findLeaf S.adj S.terminals S.nonterminals = none)
    {M : List (ℕ × ℕ)} (hM : Algorithm.IsTerminalMatching S.adj S.nonterminals S.terminals M) :
    ∃ E, Algorithm.secondaryEdges S.adj M = some E := by
  have hdeg_all := (findLeaf_eq_none_iff_liveGraph h.isNormalized h.isLiveAdj
    (fun u hu => h.adj_len.symm ▸ h.alive_lt u hu)).mp hleaf
  have hsome : (Algorithm.secondaryEdges S.adj M).isSome := by
    refine secondaryEdges_isSome_of_two_le_outDegree_liveGraph h.isLiveAdj ?_
    intro pt hpt
    have hp_nt := hM.fst_mem pt hpt
    have hp_alive : pt.1 ∈ S.alive := (mem_nonterminals_iff.mp hp_nt).1
    have hp_notT : pt.1 ∉ S.terminals := (mem_nonterminals_iff.mp hp_nt).2
    have hp_lt : pt.1 < S.adj.length := h.adj_len.symm ▸ h.alive_lt pt.1 hp_alive
    have ht_mem : pt.2 ∈ S.terminals := by
      rw [← hM.map_snd]
      exact List.mem_map.mpr ⟨pt, hpt, rfl⟩
    have ht_alive : pt.2 ∈ S.alive := h.terminals_sub_alive pt.2 ht_mem
    have ht_lt : pt.2 < S.adj.length := h.terminals_lt ht_mem
    refine ⟨hp_lt, hp_alive, hdeg_all ⟨⟨pt.1, hp_lt⟩, hp_alive⟩ ?_⟩
    refine ⟨?_, ⟨⟨pt.2, ht_lt⟩, ht_alive⟩, ?_, hM.is_edge pt hpt⟩
    · simp only [liveTerminalSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hp_notT
    · simp only [liveTerminalSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ht_mem
  exact Option.isSome_iff_exists.mp hsome

/-- Helper: `M.length = S.terminals.length` and `M[i].2 = S.terminals[i]`. -/
private lemma matching_length_eq {adj : List (List ℕ)} {ps ts : List ℕ} {M : List (ℕ × ℕ)}
    (hM : Algorithm.IsTerminalMatching adj ps ts M) : M.length = ts.length := by
  have := congrArg List.length hM.map_snd
  simpa only [List.length_map] using this

/-- Helper: `M[i].2 = ts[i]` for a terminal matching. -/
private lemma matching_snd_getElem {adj : List (List ℕ)} {ps ts : List ℕ} {M : List (ℕ × ℕ)}
    (hM : Algorithm.IsTerminalMatching adj ps ts M) {i : ℕ} (hi : i < ts.length) :
    (M[i]'(matching_length_eq hM ▸ hi)).2 = ts[i] := by
  have hget := congrArg (fun l => l[i]?) hM.map_snd
  rw [List.getElem?_map, List.getElem?_eq_getElem (matching_length_eq hM ▸ hi),
    List.getElem?_eq_getElem hi, Option.map_some] at hget
  exact Option.some.inj hget

/-- The matched pre-terminal function `p_fn : LiveV S → LiveV S` extracted from `M`. -/
private def matchP {I : WeightedInstance} {S : Algorithm.GLWState} (h : GLWInv I S)
    {M : List (ℕ × ℕ)} (hM : Algorithm.IsTerminalMatching S.adj S.nonterminals S.terminals M)
    (t : LiveV S) : LiveV S :=
  if hi : S.terminals.idxOf (t.1 : ℕ) < S.terminals.length then
    let i := S.terminals.idxOf (t.1 : ℕ)
    have hM_i : i < M.length := matching_length_eq hM ▸ hi
    let p := M[i].1
    have hp_nt : p ∈ S.nonterminals := hM.fst_mem M[i] (List.getElem_mem hM_i)
    have hp_alive : p ∈ S.alive := (mem_nonterminals_iff.mp hp_nt).1
    ⟨⟨p, h.adj_len.symm ▸ h.alive_lt p hp_alive⟩, hp_alive⟩
  else t

/-- The secondary-edge endpoint function `q_fn : LiveV S → LiveV S` extracted from `E`. -/
private def matchQ {I : WeightedInstance} {S : Algorithm.GLWState} (h : GLWInv I S)
    {M E : List (ℕ × ℕ)} (hM : Algorithm.IsTerminalMatching S.adj S.nonterminals S.terminals M)
    (hE : Algorithm.secondaryEdges S.adj M = some E) (t : LiveV S) : LiveV S :=
  if hi : S.terminals.idxOf (t.1 : ℕ) < S.terminals.length then
    let i := S.terminals.idxOf (t.1 : ℕ)
    have hM_i : i < M.length := matching_length_eq hM ▸ hi
    have hE_i : i < E.length := (secondaryEdges_eq_some_length hE).symm ▸ hM_i
    let q := E[i].2
    have hsec := secondaryEdges_eq_some_getElem hE hM_i
    have hq_alive : q ∈ S.alive := h.isLiveAdj.mem_live_getD hsec.mem_adj
    ⟨⟨q, h.adj_len.symm ▸ h.alive_lt q hq_alive⟩, hq_alive⟩
  else t

/-- Helper: for `i < S.terminals.length`, `matchP` and `matchQ` at `S.terminals[i]` give `E[i]`. -/
private lemma matchPQ_at_idx {I : WeightedInstance} {S : Algorithm.GLWState} (h : GLWInv I S)
    {M E : List (ℕ × ℕ)} (hM : Algorithm.IsTerminalMatching S.adj S.nonterminals S.terminals M)
    (hE : Algorithm.secondaryEdges S.adj M = some E) {i : ℕ} (hi : i < S.terminals.length) :
    let t : LiveV S :=
      ⟨⟨S.terminals[i], h.terminals_lt (List.getElem_mem hi)⟩,
        h.terminals_sub_alive _ (List.getElem_mem hi)⟩
    have hM_i : i < M.length := matching_length_eq hM ▸ hi
    have hE_i : i < E.length := (secondaryEdges_eq_some_length hE).symm ▸ hM_i
    ((matchP h hM t).1 : ℕ) = E[i].1 ∧ ((matchQ h hM hE t).1 : ℕ) = E[i].2 := by
  intro t hM_i hE_i
  have hidx : S.terminals.idxOf (t.1 : ℕ) = i :=
    List.Nodup.idxOf_getElem h.terminals_nodup i hi
  have hsec := secondaryEdges_eq_some_getElem hE hM_i
  constructor
  · unfold matchP
    simp only [hidx, hi, ↓reduceDIte]
    exact hsec.fst_eq.symm
  · unfold matchQ
    simp only [hidx, hi, ↓reduceDIte]

/-- `matchP` is injective on `liveTerminalSet S.adj S.alive S.terminals`. -/
private lemma matchP_injective {I : WeightedInstance} {S : Algorithm.GLWState} (h : GLWInv I S)
    {M : List (ℕ × ℕ)} (hM : Algorithm.IsTerminalMatching S.adj S.nonterminals S.terminals M) :
    Set.InjOn (matchP h hM) (liveTerminalSet S.adj S.alive S.terminals) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have hi₁ := List.idxOf_lt_length_of_mem (Finset.mem_filter.mp ht₁).right
  have hi₂ := List.idxOf_lt_length_of_mem (Finset.mem_filter.mp ht₂).right
  have hval := congrArg (fun x : LiveV S => (x.val : ℕ)) heq
  unfold matchP at hval
  simp only [hi₁, hi₂, ↓reduceDIte] at hval
  have hget : (M.map Prod.fst)[S.terminals.idxOf (t₁.val : ℕ)]'(by
      rw [List.length_map, matching_length_eq hM]; exact hi₁) =
    (M.map Prod.fst)[S.terminals.idxOf (t₂.val : ℕ)]'(by
      rw [List.length_map, matching_length_eq hM]; exact hi₂) := by
    simpa only [List.getElem_map] using hval
  have hidx_eq : S.terminals.idxOf (t₁.val : ℕ) = S.terminals.idxOf (t₂.val : ℕ) :=
    (List.Nodup.getElem_inj_iff hM.nodup_fst).mp hget
  have hv_eq : (t₁.val : ℕ) = (t₂.val : ℕ) := by
    have h1 := List.getElem_idxOf hi₁
    have h2 := List.getElem_idxOf hi₂
    rw [← h1, ← h2]
    simp only [hidx_eq]
  exact Subtype.ext (Fin.ext hv_eq)

/-- `matchP` and `matchQ` form an `IsMatchingWithSecondary` on `liveGraph S.adj S.alive`, with
all matched vertices outside `liveTerminalSet`. -/
private lemma matchPQ_isMatchingWithSecondary {I : WeightedInstance} {S : Algorithm.GLWState}
    (h : GLWInv I S) {M E : List (ℕ × ℕ)}
    (hM : Algorithm.IsTerminalMatching S.adj S.nonterminals S.terminals M)
    (hE : Algorithm.secondaryEdges S.adj M = some E) :
    IsMatchingWithSecondary (liveGraph S.adj S.alive)
      (liveTerminalSet S.adj S.alive S.terminals) (matchP h hM) (matchQ h hM hE) ∧
    ∀ t ∈ liveTerminalSet S.adj S.alive S.terminals,
      matchP h hM t ∉ liveTerminalSet S.adj S.alive S.terminals := by
  have hmem_idx : ∀ t ∈ liveTerminalSet S.adj S.alive S.terminals,
      S.terminals.idxOf (t.val : ℕ) < S.terminals.length := fun t ht =>
    List.idxOf_lt_length_of_mem (Finset.mem_filter.mp ht).right
  refine ⟨⟨matchP_injective h hM, ?_, ?_, ?_⟩, ?_⟩
  · intro t ht
    have hi := hmem_idx t ht
    have hM_i : S.terminals.idxOf (t.val : ℕ) < M.length := matching_length_eq hM ▸ hi
    have hedge := hM.is_edge _ (List.getElem_mem hM_i)
    rw [matching_snd_getElem hM hi, List.getElem_idxOf hi] at hedge
    dsimp only [liveGraph, graphOf]
    unfold matchP
    simp only [hi, ↓reduceDIte]
    exact hedge
  · intro t ht
    have hi := hmem_idx t ht
    have hM_i : S.terminals.idxOf (t.val : ℕ) < M.length := matching_length_eq hM ▸ hi
    have hsec := secondaryEdges_eq_some_getElem hE hM_i
    dsimp only [liveGraph, graphOf]
    unfold matchP matchQ
    simp only [hi, ↓reduceDIte]
    exact hsec.mem_adj
  · intro t ht hqt
    have hi := hmem_idx t ht
    have hM_i : S.terminals.idxOf (t.val : ℕ) < M.length := matching_length_eq hM ▸ hi
    have hsec := secondaryEdges_eq_some_getElem hE hM_i
    have hval := congrArg (fun x : LiveV S => (x.val : ℕ)) hqt
    unfold matchQ at hval
    simp only [hi, ↓reduceDIte] at hval
    have hsnd := hsec.snd_ne
    rw [matching_snd_getElem hM hi, List.getElem_idxOf hi] at hsnd
    exact hsnd hval
  · intro t ht hpT
    have hi := hmem_idx t ht
    have hM_i : S.terminals.idxOf (t.val : ℕ) < M.length := matching_length_eq hM ▸ hi
    have hp_nt := hM.fst_mem _ (List.getElem_mem hM_i)
    have hp_mem : ((matchP h hM t).val : ℕ) ∈ S.terminals := (Finset.mem_filter.mp hpT).right
    unfold matchP at hp_mem
    simp only [hi, ↓reduceDIte] at hp_mem
    exact (mem_nonterminals_iff.mp hp_nt).right hp_mem

/-- Helper: `(l.filter p).length` equals the number of indices `i : Fin l.length` with
`p l[i] = true`. -/
private lemma length_filter_eq_card_fin {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length = (Finset.univ.filter fun i : Fin l.length => p l[i] = true).card := by
  induction l with
  | nil => simp only [List.filter_nil, List.length_nil, Finset.univ_eq_empty, Finset.filter_empty,
      Finset.card_empty]
  | cons a xs ih =>
    have hbij : (Finset.univ.filter fun i : Fin xs.length => p xs[i] = true).card =
        ((Finset.univ.filter fun i : Fin (a :: xs).length => p (a :: xs)[i] = true).erase
          ⟨0, Nat.zero_lt_succ _⟩).card := by
      refine Finset.card_bij (fun i _ => i.succ) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact ⟨Fin.succ_ne_zero i, hi⟩
      · intro i₁ _ i₂ _ h
        exact Fin.succ_inj.mp h
      · intro j hj
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨j.pred hj.left, ?_, Fin.succ_pred j hj.left⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hget : xs[j.pred hj.left] = (a :: xs)[j] := by
          cases j using Fin.cases with
          | zero => exact absurd rfl hj.left
          | succ k => rfl
        rw [hget]
        exact hj.right
    simp only [List.filter_cons]
    cases hpa : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, ih, hbij]
      rw [Finset.erase_eq_of_notMem]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.getElem_fin,
        List.getElem_cons_zero, hpa, Bool.false_eq_true, not_false_eq_true]
    · simp only [↓reduceIte, List.length_cons, ih, hbij]
      rw [Finset.card_erase_add_one]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.getElem_fin,
        List.getElem_cons_zero, hpa]

/-- Boolean criticality of `E[i]` equals graph-level criticality of `(matchP, matchQ)` at the
`i`-th live terminal. -/
private lemma isCritical_at_idx_iff {I : WeightedInstance} {S : Algorithm.GLWState}
    (h : GLWInv I S) {M E : List (ℕ × ℕ)}
    (hM : Algorithm.IsTerminalMatching S.adj S.nonterminals S.terminals M)
    (hE : Algorithm.secondaryEdges S.adj M = some E) {i : ℕ} (hiT : i < S.terminals.length)
    (v t : LiveV S) :
    let tL : LiveV S := ⟨⟨S.terminals[i], h.terminals_lt (List.getElem_mem hiT)⟩,
      h.terminals_sub_alive _ (List.getElem_mem hiT)⟩
    let hiE : i < E.length :=
      ((secondaryEdges_eq_some_length hE).trans (matching_length_eq hM)).symm ▸ hiT
    Algorithm.isCritical S.adj S.terminals (E[i]'hiE) v.val t.val = true ↔
      IsCritical (liveGraph S.adj S.alive) (liveTerminalSet S.adj S.alive S.terminals)
        (matchP h hM tL) (matchQ h hM hE tL) v t := by
  intro tL hiE
  have hPQ := matchPQ_at_idx h hM hE hiT
  rw [isCritical_liveGraph_iff h.isLiveAdj (fun u hu => h.terminals_sub_alive u hu)
    (matchP h hM tL) (matchQ h hM hE tL) v t,
    ← Algorithm.isCritical_iff h.isNormalized.adj_lt h.isNormalized.terminals_empty
      (fun u hu => h.terminals_lt hu) _ _ v.val t.val,
    hPQ.left, hPQ.right, Prod.mk.eta]

/-- `S.criticalityCost E` agrees with the graph-level `criticalityCost` on `liveGraph S.adj S.alive`
for every pair of live vertices. -/
private lemma criticalityCost_eq_liveGraph {I : WeightedInstance} {S : Algorithm.GLWState}
    (h : GLWInv I S) {M E : List (ℕ × ℕ)}
    (hM : Algorithm.IsTerminalMatching S.adj S.nonterminals S.terminals M)
    (hE : Algorithm.secondaryEdges S.adj M = some E) (v t : LiveV S) :
    S.criticalityCost E v.val t.val =
      criticalityCost (liveGraph S.adj S.alive) (liveTerminalSet S.adj S.alive S.terminals)
        (matchP h hM) (matchQ h hM hE) v t := by
  classical
  have hE_len : E.length = S.terminals.length :=
    (secondaryEdges_eq_some_length hE).trans (matching_length_eq hM)
  unfold Algorithm.GLWState.criticalityCost criticalityCost
  rw [length_filter_eq_card_fin]
  refine Finset.card_bij
    (fun (i : Fin E.length) _ =>
      (⟨⟨S.terminals[i.val]'(hE_len ▸ i.isLt), h.terminals_lt (List.getElem_mem _)⟩,
        h.terminals_sub_alive _ (List.getElem_mem _)⟩ : LiveV S)) ?_ ?_ ?_
  · intro i hi
    have hiT : i.val < S.terminals.length := hE_len ▸ i.isLt
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · simp only [liveTerminalSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact List.getElem_mem hiT
    · exact (isCritical_at_idx_iff h hM hE hiT v t).mp (Finset.mem_filter.mp hi).right
  · intro i₁ _ i₂ _ heq
    have hval := congrArg (fun x : LiveV S => (x.val : ℕ)) heq
    exact Fin.ext ((List.Nodup.getElem_inj_iff h.terminals_nodup).mp hval)
  · intro t' ht'
    obtain ⟨ht'T, hcrit_l⟩ := Finset.mem_filter.mp ht'
    have ht'_mem : (t'.val : ℕ) ∈ S.terminals := (Finset.mem_filter.mp ht'T).right
    have hiT : S.terminals.idxOf (t'.val : ℕ) < S.terminals.length :=
      List.idxOf_lt_length_of_mem ht'_mem
    have hiE : S.terminals.idxOf (t'.val : ℕ) < E.length := hE_len.symm ▸ hiT
    refine ⟨⟨S.terminals.idxOf (t'.val : ℕ), hiE⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Subtype.ext (Fin.ext (List.getElem_idxOf hiT))⟩
    have ht'_eq : (⟨⟨S.terminals[S.terminals.idxOf (t'.val : ℕ)],
        h.terminals_lt (List.getElem_mem hiT)⟩,
        h.terminals_sub_alive _ (List.getElem_mem hiT)⟩ : LiveV S) = t' :=
      Subtype.ext (Fin.ext (List.getElem_idxOf hiT))
    exact (isCritical_at_idx_iff h hM hE hiT v t).mpr (ht'_eq.symm ▸ hcrit_l)

/-- `S.criticalityCost E v t ≤ S.terminals.length`. -/
private lemma criticalityCost_le_terminals_length {adj : List (List ℕ)} {ps ts : List ℕ}
    {S : Algorithm.GLWState} {M E : List (ℕ × ℕ)} (hts : S.terminals = ts)
    (hM : Algorithm.IsTerminalMatching adj ps ts M)
    (hE : Algorithm.secondaryEdges adj M = some E) (v t : ℕ) :
    S.criticalityCost E v t ≤ S.terminals.length := by
  unfold Algorithm.GLWState.criticalityCost
  calc (E.filter _).length ≤ E.length := List.length_filter_le _ _
    _ = M.length := secondaryEdges_eq_some_length hE
    _ = ts.length := matching_length_eq hM
    _ = S.terminals.length := by rw [hts]

/-- The number of live terminals is at most the number of live vertices (`k ≤ |V|`). -/
private lemma terminals_length_le_alive_length {I : WeightedInstance} {S : Algorithm.GLWState}
    (h : GLWInv I S) : S.terminals.length ≤ S.alive.length := by
  rw [← List.toFinset_card_of_nodup h.terminals_nodup,
    ← List.toFinset_card_of_nodup h.alive_nodup]
  exact Finset.card_le_card fun t ht =>
    List.mem_toFinset.mpr (h.terminals_sub_alive t (List.mem_toFinset.mp ht))

end MatchingAndCost

section Lemma55

/-- Helper: deleting a live edge `(a, b)` that is non-critical for every positive pair of a witness
`α` preserves `SatisfiesSplitAssignmentCondition` on `liveGraph (deleteArc S.adj a b) S.alive`. -/
private lemma splitCond_deleteArc_of_noncritical {S : Algorithm.GLWState}
    {a b : LiveV S} {α : LiveV S → LiveV S → ℕ}
    (hα : IsSplitAssignmentWitness (liveGraph S.adj S.alive)
      (liveTerminalSet S.adj S.alive S.terminals)
      (fun v => capacityOf S.terminals S.capacities v.1)
      (fun v => S.weights.getD v.1 0) α)
    (hnc : ∀ v, v ∉ liveTerminalSet S.adj S.alive S.terminals →
      ∀ t ∈ liveTerminalSet S.adj S.alive S.terminals,
        0 < α v t → ¬IsCritical (liveGraph S.adj S.alive)
          (liveTerminalSet S.adj S.alive S.terminals) a b v t) :
    SatisfiesSplitAssignmentCondition
      (liveGraph (Algorithm.deleteArc S.adj a.1 b.1) S.alive)
      (liveTerminalSet (Algorithm.deleteArc S.adj a.1 b.1) S.alive S.terminals)
      (fun v => capacityOf S.terminals S.capacities v.1)
      (fun v => S.weights.getD v.1 0) := by
  have hdel : IsSplitAssignmentWitness (deleteEdge (liveGraph S.adj S.alive) a b)
      (liveTerminalSet S.adj S.alive S.terminals)
      (fun v => capacityOf S.terminals S.capacities v.1)
      (fun v => S.weights.getD v.1 0) α := by
    refine ⟨hα.isSplitAssignment, ?_, hα.sum_le⟩
    intro v hv t ht hpos
    have hess := hα.isEssential v hv t ht hpos
    by_contra hnot
    exact hnc v hv t ht hpos ⟨hess, hnot⟩
  let iso := liveGraphDeleteArcIso S.adj S.alive a b
  refine (satisfiesSplitAssignmentCondition_map_iff iso _ _ _).mp ?_
  rw [liveTerminalSet_map_deleteArc]
  exact satisfiesSplitAssignmentCondition_congr
    (fun _ _ => rfl) (fun _ _ => rfl) ⟨α, hdel⟩

/-- Helper: deleting an edge from `S.adj` preserves `GLWInv I` when
`SatisfiesSplitAssignmentCondition` is preserved on the resulting live graph. -/
private lemma glwInv_deleteArc {I : WeightedInstance} {S : Algorithm.GLWState}
    (h : GLWInv I S) {a b : ℕ}
    (hsplit' : SatisfiesSplitAssignmentCondition
      (liveGraph (Algorithm.deleteArc S.adj a b) S.alive)
      (liveTerminalSet (Algorithm.deleteArc S.adj a b) S.alive S.terminals)
      (fun v => capacityOf S.terminals S.capacities v.1)
      (fun v => S.weights.getD v.1 0)) :
    GLWInv I { S with adj := Algorithm.deleteArc S.adj a b } where
  adj_len := by rw [deleteArc_length, h.adj_len]
  weights_eq := h.weights_eq
  part_len := h.part_len
  alive_nodup := h.alive_nodup
  alive_lt := h.alive_lt
  terminals_nodup := h.terminals_nodup
  terminals_sub_alive := h.terminals_sub_alive
  terminals_iff_orig := h.terminals_iff_orig
  capacities_len := h.capacities_len
  isLiveAdj := h.isLiveAdj.deleteArc a b
  isNormalized := h.isNormalized.deleteArc a b
  split_cond := hsplit'
  edge_lift u v hu hv huv := by
    have huv' : v ∈ S.adj.getD u [] := by
      rw [deleteArc_getD] at huv
      split_ifs at huv
      · exact (List.mem_filter.mp huv).left
      · exact huv
    exact h.edge_lift u v hu hv huv'
  part_mem_orig := h.part_mem_orig
  part_dead_term_self := h.part_dead_term_self
  part_connected := h.part_connected
  live_weight_eq := h.live_weight_eq
  dead_weight_le := h.dead_weight_le

/-- Helper: transferring split-assignment optimality from `S.criticalityCost E` to the graph-level
`splitAssignmentPotential` of `liveGraph S.adj S.alive`. -/
private lemma min_potential_of_min_splitCost {I : WeightedInstance} {S : Algorithm.GLWState}
    (h : GLWInv I S) {M E : List (ℕ × ℕ)} {α : List (List ℕ)}
    (hM : Algorithm.IsTerminalMatching S.adj S.nonterminals S.terminals M)
    (hE : Algorithm.secondaryEdges S.adj M = some E)
    (hmin : IsMinCostSplitAssignment (liveGraph S.adj S.alive)
      (liveTerminalSet S.adj S.alive S.terminals)
      (fun v => capacityOf S.terminals S.capacities v.val)
      (fun v => S.weights.getD v.val 0)
      (fun v t => S.criticalityCost E v.val t.val)
      (fun v t => MaxFlow.entry α v.val t.val)) :
    ∀ β, IsSplitAssignmentWitness (liveGraph S.adj S.alive)
      (liveTerminalSet S.adj S.alive S.terminals)
      (fun v => capacityOf S.terminals S.capacities v.val)
      (fun v => S.weights.getD v.val 0) β →
      splitAssignmentPotential (liveTerminalSet S.adj S.alive S.terminals)
        (criticalityCost (liveGraph S.adj S.alive)
          (liveTerminalSet S.adj S.alive S.terminals) (matchP h hM) (matchQ h hM hE))
        (fun v t => MaxFlow.entry α v.val t.val) ≤
      splitAssignmentPotential (liveTerminalSet S.adj S.alive S.terminals)
        (criticalityCost (liveGraph S.adj S.alive)
          (liveTerminalSet S.adj S.alive S.terminals) (matchP h hM) (matchQ h hM hE)) β := by
  intro β hβ
  have hrew := hmin.min_cost β hβ
  unfold splitAssignmentPotential
  unfold splitAssignmentCost at hrew
  refine Eq.trans_le ?_ (hrew.trans_eq ?_)
  · refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun t _ => ?_
    dsimp only; rw [criticalityCost_eq_liveGraph h hM hE v t]
  · refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun t _ => ?_
    dsimp only; rw [criticalityCost_eq_liveGraph h hM hE v t]

/-- Helper: existence of a secondary edge satisfying the `E.find?` predicate of `removeSafeEdge`. -/
private lemma exists_find_safeEdge {I : WeightedInstance} {S : Algorithm.GLWState}
    (h : GLWInv I S) (hne : S.terminals ≠ []) {M E : List (ℕ × ℕ)} {α : List (List ℕ)}
    (hM : Algorithm.IsTerminalMatching S.adj S.nonterminals S.terminals M)
    (hE : Algorithm.secondaryEdges S.adj M = some E)
    (hmin : IsMinCostSplitAssignment (liveGraph S.adj S.alive)
      (liveTerminalSet S.adj S.alive S.terminals)
      (fun v => capacityOf S.terminals S.capacities v.val)
      (fun v => S.weights.getD v.val 0)
      (fun v t => S.criticalityCost E v.val t.val)
      (fun v t => MaxFlow.entry α v.val t.val)) :
    ∃ e, E.find? (fun e => S.nonterminals.all fun v => S.terminals.all fun t =>
      !(0 < MaxFlow.entry α v t && Algorithm.isCritical S.adj S.terminals e v t)) = some e := by
  have ⟨hMW, _⟩ := matchPQ_isMatchingWithSecondary h hM hE
  have hTne : (liveTerminalSet S.adj S.alive S.terminals).Nonempty := by
    obtain ⟨t₀, ht₀⟩ := List.exists_mem_of_ne_nil S.terminals hne
    exact ⟨⟨⟨t₀, h.terminals_lt ht₀⟩, h.terminals_sub_alive t₀ ht₀⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀⟩⟩
  obtain ⟨t_i, ht_i, hnc_ti, _⟩ := lemma_5_5_removable (liveGraph S.adj S.alive)
    (liveTerminalSet S.adj S.alive S.terminals)
    (fun v => capacityOf S.terminals S.capacities v.val)
    (fun v => S.weights.getD v.val 0)
    (fun v t => MaxFlow.entry α v.val t.val) hTne hMW hmin.witness
    (min_potential_of_min_splitCost h hM hE hmin)
  have ht_i_mem : (t_i.val : ℕ) ∈ S.terminals := (Finset.mem_filter.mp ht_i).right
  have hiT : S.terminals.idxOf (t_i.val : ℕ) < S.terminals.length :=
    List.idxOf_lt_length_of_mem ht_i_mem
  have hiE : S.terminals.idxOf (t_i.val : ℕ) < E.length :=
    ((secondaryEdges_eq_some_length hE).trans (matching_length_eq hM)).symm ▸ hiT
  refine Option.isSome_iff_exists.mp (List.find?_isSome.mpr
    ⟨E[S.terminals.idxOf (t_i.val : ℕ)], List.getElem_mem hiE, ?_⟩)
  rw [List.all_eq_true]; intro v hv_nt
  rw [List.all_eq_true]; intro t ht_mem
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
  by_cases hpos : 0 < MaxFlow.entry α v t
  · right; rw [Bool.eq_false_iff]; intro hcrit_b
    have hv_alive : v ∈ S.alive := (mem_nonterminals_iff.mp hv_nt).left
    have hv_notT : v ∉ S.terminals := (mem_nonterminals_iff.mp hv_nt).right
    let vL : LiveV S := ⟨⟨v, h.adj_len.symm ▸ h.alive_lt v hv_alive⟩, hv_alive⟩
    let tL : LiveV S := ⟨⟨t, h.terminals_lt ht_mem⟩, h.terminals_sub_alive t ht_mem⟩
    have ht_eq : (⟨⟨S.terminals[S.terminals.idxOf (t_i.val : ℕ)],
        h.terminals_lt (List.getElem_mem hiT)⟩,
        h.terminals_sub_alive _ (List.getElem_mem hiT)⟩ : LiveV S) = t_i :=
      Subtype.ext (Fin.ext (List.getElem_idxOf hiT))
    have hcrit_l := (isCritical_at_idx_iff h hM hE hiT vL tL).mp hcrit_b
    rw [ht_eq] at hcrit_l
    exact hnc_ti vL
      (by simp only [liveTerminalSet, Finset.mem_filter, Finset.mem_univ, true_and, vL]
          exact hv_notT)
      tL
      (by simp only [liveTerminalSet, Finset.mem_filter, Finset.mem_univ, true_and, tL]
          exact ht_mem)
      hpos hcrit_l
  · exact Or.inl hpos

/-- Converting the boolean safe-edge predicate on `e` into graph-level non-criticality on
`liveGraph S.adj S.alive`. -/
private lemma noncritical_of_safeEdge_pred {I : WeightedInstance} {S : Algorithm.GLWState}
    (h : GLWInv I S) {α : List (List ℕ)} {a b : LiveV S}
    (hpred : (S.nonterminals.all fun v => S.terminals.all fun t =>
      !(0 < MaxFlow.entry α v t && Algorithm.isCritical S.adj S.terminals (a.1, b.1) v t)) = true) :
    ∀ v, v ∉ liveTerminalSet S.adj S.alive S.terminals →
      ∀ t ∈ liveTerminalSet S.adj S.alive S.terminals,
        0 < MaxFlow.entry α v.1 t.1 →
        ¬IsCritical (liveGraph S.adj S.alive) (liveTerminalSet S.adj S.alive S.terminals)
          a b v t := by
  intro v hv t ht hpos hcrit_l
  have hv_nt : (v.1 : ℕ) ∈ S.nonterminals :=
    mem_nonterminals_iff.mpr ⟨v.2, fun hm => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)⟩
  have ht_mem : (t.1 : ℕ) ∈ S.terminals := (Finset.mem_filter.mp ht).2
  have hall_v := List.all_eq_true.mp hpred v.1 hv_nt
  have hall_t := List.all_eq_true.mp hall_v t.1 ht_mem
  have hcrit_g := (isCritical_liveGraph_iff h.isLiveAdj
    (fun u hu => h.terminals_sub_alive u hu) a b v t).mp hcrit_l
  have hcrit_b := (Algorithm.isCritical_iff h.isNormalized.adj_lt
    h.isNormalized.terminals_empty (fun u hu => h.terminals_lt hu) a.1 b.1 v.1 t.1).mpr hcrit_g
  simp only [hpos, decide_true, hcrit_b, Bool.and_self, Bool.not_true,
    Bool.false_eq_true] at hall_t

/-- **Lemma 5.5** (Section 5, procedure part, Algorithm 4 lines 15–21), for any matching and
split-assignment oracles: on a state `S` satisfying `GLWInv I S` with nonempty terminal set, no
pre-terminal of out-degree one, and a saturating matching `M` returned by `matchOracle`,
`S.removeSafeEdgeWith assignOracle M` succeeds and returns `some S'` satisfying `GLWInv I S'` with
strictly smaller measure `glwMeasure S' < glwMeasure S`. -/
theorem lemma_5_5_with {I : WeightedInstance} {S : Algorithm.GLWState}
    {matchOracle : Algorithm.MatchingOracle} {assignOracle : Algorithm.SplitAssignmentOracle}
    (hMatch : IsMatchingOracle matchOracle) (hAssign : IsSplitAssignmentOracle assignOracle)
    (h : GLWInv I S) (hne : S.terminals ≠ [])
    (hleaf : Algorithm.findLeaf S.adj S.terminals S.nonterminals = none)
    {M : List (ℕ × ℕ)}
    (hM_eq : matchOracle S.adj S.nonterminals S.terminals = some M) :
    ∃ S', S.removeSafeEdgeWith assignOracle M = some S' ∧
      GLWInv I S' ∧ glwMeasure S' < glwMeasure S := by
  obtain ⟨hnt_nd, ht_nd, hdisj, hnt_lt, ht_lt⟩ := terminalMatching_hyps h
  have hM := hMatch.some_spec h.isNormalized hnt_nd ht_nd hdisj hnt_lt ht_lt hM_eq
  obtain ⟨E, hE⟩ := exists_secondaryEdges h hleaf hM
  have hvalidW : IsValidWState S :=
    ⟨h.isLiveAdj, h.alive_nodup, fun v hv => h.adj_len.symm ▸ h.alive_lt v hv,
      h.terminals_nodup, h.terminals_sub_alive, h.isNormalized.terminals_empty, h.capacities_len⟩
  have h36 := hAssign hvalidW (S.criticalityCost E) (fun v t _ =>
    (criticalityCost_le_terminals_length rfl hM hE v.1 t.1).trans
      (terminals_length_le_alive_length h))
  have hnot_none : assignOracle S (S.criticalityCost E) ≠ none :=
    fun hnone => (h36.eq_none_iff.mp hnone) h.split_cond
  obtain ⟨α, hα_eq⟩ := Option.ne_none_iff_exists'.mp hnot_none
  have hα_min := h36.some_spec α hα_eq
  obtain ⟨e, he_find⟩ := exists_find_safeEdge h hne hM hE hα_min
  have he_mem : e ∈ E := List.mem_of_find?_eq_some he_find
  obtain ⟨j, hjE, rfl⟩ := List.getElem_of_mem he_mem
  have hjM : j < M.length := (secondaryEdges_eq_some_length hE) ▸ hjE
  have hsec := secondaryEdges_eq_some_getElem hE hjM
  have ha_nt : E[j].1 ∈ S.nonterminals := hsec.fst_eq ▸ hM.fst_mem _ (List.getElem_mem hjM)
  have ha_alive : E[j].1 ∈ S.alive := (mem_nonterminals_iff.mp ha_nt).1
  have ha_lt : E[j].1 < S.adj.length := h.adj_len.symm ▸ h.alive_lt _ ha_alive
  have hb_adj : E[j].2 ∈ S.adj.getD E[j].1 [] := hsec.fst_eq ▸ hsec.mem_adj
  have hb_alive : E[j].2 ∈ S.alive := h.isLiveAdj.mem_live_getD hb_adj
  have hb_lt : E[j].2 < S.adj.length := h.adj_len.symm ▸ h.alive_lt _ hb_alive
  have he_pred := List.find?_some he_find
  have hnc := noncritical_of_safeEdge_pred h (a := ⟨⟨E[j].1, ha_lt⟩, ha_alive⟩)
    (b := ⟨⟨E[j].2, hb_lt⟩, hb_alive⟩) (Prod.eta E[j] ▸ he_pred)
  have hsplit' := splitCond_deleteArc_of_noncritical hα_min.witness hnc
  refine ⟨{ S with adj := Algorithm.deleteArc S.adj E[j].1 E[j].2 }, ?_,
    glwInv_deleteArc h hsplit', ?_⟩
  · rw [Algorithm.GLWState.removeSafeEdgeWith, hE]
    simp only [bind, Option.bind_some, hα_eq, he_find]
  · unfold glwMeasure
    dsimp only
    have hlt := numEdges_deleteArc_lt ha_lt hb_adj
    omega

/-- **Lemma 5.5** (Section 5, procedure part, Algorithm 4 lines 15–21):
On a state `S` satisfying `GLWInv I S` with nonempty terminal set, no pre-terminal of out-degree
one, and a saturating matching `M`, `S.removeSafeEdge M` succeeds and returns `some S'` satisfying
`GLWInv I S'` with strictly smaller measure `glwMeasure S' < glwMeasure S`. -/
theorem lemma_5_5 {I : WeightedInstance} {S : Algorithm.GLWState}
    (h : GLWInv I S) (hne : S.terminals ≠ [])
    (hleaf : Algorithm.findLeaf S.adj S.terminals S.nonterminals = none)
    {M : List (ℕ × ℕ)}
    (hM_eq : Algorithm.terminalMatching S.adj S.nonterminals S.terminals = some M) :
    ∃ S', S.removeSafeEdge M = some S' ∧ GLWInv I S' ∧ glwMeasure S' < glwMeasure S :=
  lemma_5_5_with terminalMatching_isMatchingOracle minCostSplitAssignment_isSplitAssignmentOracle
    h hne hleaf hM_eq

end Lemma55

end Papers.arxiv_2608_30945

end
