/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.GL.State
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Papers.arxiv_2608_30945.Bridge.Choices
import Papers.arxiv_2608_30945.Flow.EssentialSpec
import Papers.arxiv_2608_30945.Flow.Matching
import Papers.arxiv_2608_30945.GL.Cycle
import Papers.arxiv_2608_30945.Unweighted.Critical
import Papers.arxiv_2608_30945.Unweighted.Hall
import Papers.arxiv_2608_30945.Unweighted.Shift
import Papers.arxiv_2608_30945.Unweighted.Transfer

/-!
# Correctness of `ShiftAssignment` (Lemma 4.5, procedure part)

Formalizes the execution of `Algorithm.GLState.shiftAssignment` (Algorithm 3 of Section 4.1) and
proves Lemma 4.5 (existence of a non-critical edge returned within `k |V \ T| + 1` rounds):

* `exists_matching_and_secondaryEdges`: constructs the pre-terminal matching `M` (via Lemma 4.8
  and `terminalMatching_isSome`/`terminalMatching_spec`) and its secondary edges `E` (via
  `secondaryEdges_isSome_of_two_le_outDegree_liveGraph`), packaged as `IsMatchingWithSecondary`.
* `shiftRound_shift_spec`: one shifting round of `GLState.shiftRound` preserves
  `IsFlowEssentialAssignment` and strictly decreases `assignmentPotential` (Lemma 4.12, via
  `cycleFrom_spec`, Lemma 4.9, Lemma 4.13, and `criticalityCost_lt_of_isCritical`).
* `lemma_4_5`: on a valid nonempty state with positive capacities and no pre-terminal of
  out-degree one, `GLState.shiftAssignment` returns `some (σ', e)` satisfying
  `ShiftAssignmentSpec S σ' e`.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

section MatchingAndEdges

/-- A valid live matching and its secondary edges in `GLState`, packaging the correspondence
between the lists `M`, `E` and graph-level functions `p, q : LiveVert S → LiveVert S` satisfying
`IsMatchingWithSecondary`. -/
private structure SecondaryEdgeData (S : Algorithm.GLState) (E : List (ℕ × ℕ)) where
  p : LiveVert S → LiveVert S
  q : LiveVert S → LiveVert S
  isMatching : IsMatchingWithSecondary (liveGraph S.adj S.alive)
    (liveTerminalSet S.adj S.alive S.terminals) p q
  len_eq : E.length = S.terminals.length
  getElem_eq : ∀ u ∈ liveTerminalSet S.adj S.alive S.terminals,
    let idx := S.terminals.idxOf (u.val : ℕ)
    ∃ hidx : idx < E.length, E[idx]'hidx = ((p u).val.val, (q u).val.val)

/-- Lifting an `IsPreTerminalMatching` on `liveGraph` to a list `IsTerminalMatching`. -/
private theorem exists_terminalMatching_of_preTerminalMatching {S : Algorithm.GLState}
    (hS : GLStateInv S)
    (f : {u : LiveVert S // u ∈ liveTerminalSet S.adj S.alive S.terminals} → LiveVert S)
    (hf : IsPreTerminalMatching (liveGraph S.adj S.alive)
      (liveTerminalSet S.adj S.alive S.terminals) f) :
    ∃ M, Algorithm.IsTerminalMatching S.adj S.nonterminals S.terminals M := by
  let toSub : (t : ℕ) → t ∈ S.terminals →
      {u : LiveVert S // u ∈ liveTerminalSet S.adj S.alive S.terminals} :=
    fun t ht => ⟨⟨⟨t, hS.terminals_lt ht⟩, hS.terminals_sub_alive t ht⟩,
      mem_filter.mpr ⟨mem_univ _, ht⟩⟩
  let M : List (ℕ × ℕ) :=
    S.terminals.attach.map fun x => ((f (toSub x.val x.property)).val.val, x.val)
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · simp only [M, List.map_map]
    exact (List.attach_map_val (l := S.terminals) (f := id)).trans (List.map_id _)
  · simp only [M, List.map_map]
    refine (List.nodup_map_iff_inj_on (List.nodup_attach.mpr hS.terminals_nodup)).mpr ?_
    intro a _ b _ hEq
    have hfEq : f (toSub a.val a.property) = f (toSub b.val b.property) := Subtype.ext (Fin.ext hEq)
    exact Subtype.ext (congrArg (fun z => z.val.val.val) (hf.injective hfEq))
  · intro pt hpt
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hpt
    have hpt_mem := hf.mem_preTerminals (toSub x.val x.property)
    have hnot : ((f (toSub x.val x.property)).val : ℕ) ∉ S.terminals := by
      simpa only [liveTerminalSet, mem_filter, mem_univ, true_and] using hpt_mem.left
    exact GLStateInv.mem_nonterminals_iff.mpr ⟨(f (toSub x.val x.property)).property, hnot⟩
  · intro pt hpt
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hpt
    exact hf.adj (toSub x.val x.property)

/-- In a terminal matching `M`, the entry at index `S.terminals.idxOf u` has second component
equal to `u`. -/
private theorem matching_snd_eq {S : Algorithm.GLState} {M : List (ℕ × ℕ)}
    (hM_spec : Algorithm.IsTerminalMatching S.adj S.nonterminals S.terminals M)
    {u : LiveVert S} (hidx : S.terminals.idxOf (u.val : ℕ) < M.length) :
    (M[S.terminals.idxOf (u.val : ℕ)]'hidx).2 = (u.val : ℕ) := by
  have hM_len : M.length = S.terminals.length := by rw [← hM_spec.map_snd, List.length_map]
  have h1 : (M.map Prod.snd)[S.terminals.idxOf (u.val : ℕ)]'(by rw [List.length_map]; exact hidx) =
      S.terminals[S.terminals.idxOf (u.val : ℕ)]'(by rw [← hM_len]; exact hidx) := by
    simp only [hM_spec.map_snd]
  rw [List.getElem_map] at h1
  exact h1.trans (List.getElem_idxOf _)

/-- Different live terminals receive distinct matched pre-terminals in a valid matching `M`. -/
private theorem matching_fst_inj {S : Algorithm.GLState} {M : List (ℕ × ℕ)}
    (hM_spec : Algorithm.IsTerminalMatching S.adj S.nonterminals S.terminals M)
    {u₁ u₂ : LiveVert S}
    (hidx₁ : S.terminals.idxOf (u₁.val : ℕ) < M.length)
    (hidx₂ : S.terminals.idxOf (u₂.val : ℕ) < M.length)
    (hEq : (M[S.terminals.idxOf (u₁.val : ℕ)]'hidx₁).1 =
      (M[S.terminals.idxOf (u₂.val : ℕ)]'hidx₂).1) : u₁ = u₂ := by
  have hfst : (M.map Prod.fst)[S.terminals.idxOf (u₁.val : ℕ)]'(by
      rw [List.length_map]; exact hidx₁) =
      (M.map Prod.fst)[S.terminals.idxOf (u₂.val : ℕ)]'(by
        rw [List.length_map]; exact hidx₂) := by
    simp only [List.getElem_map]; exact hEq
  have hidx_eq : S.terminals.idxOf (u₁.val : ℕ) = S.terminals.idxOf (u₂.val : ℕ) :=
    (List.Nodup.getElem_inj_iff hM_spec.nodup_fst).mp hfst
  exact Subtype.ext (Fin.ext (by
    rw [← matching_snd_eq hM_spec hidx₁, ← matching_snd_eq hM_spec hidx₂]
    simp only [hidx_eq]))

/-- Building `SecondaryEdgeData` from a valid matching `M` and secondary edge list `E`. -/
private theorem mk_secondaryEdgeData {S : Algorithm.GLState} (hS : GLStateInv S)
    {M E : List (ℕ × ℕ)} (hM_spec : Algorithm.IsTerminalMatching S.adj S.nonterminals S.terminals M)
    (hE_eq : Algorithm.secondaryEdges S.adj M = some E) :
    Nonempty (SecondaryEdgeData S E) := by
  have hM_len : M.length = S.terminals.length := by rw [← hM_spec.map_snd, List.length_map]
  have hE_len : E.length = S.terminals.length := (secondaryEdges_eq_some_length hE_eq).trans hM_len
  have hidx_lt : ∀ {u : LiveVert S}, u ∈ liveTerminalSet S.adj S.alive S.terminals →
      S.terminals.idxOf (u.val : ℕ) < M.length := fun hu =>
    hM_len.symm ▸ List.idxOf_lt_length_iff.mpr (mem_filter.mp hu).right
  have hp_mem : ∀ {u : LiveVert S} (hu : u ∈ liveTerminalSet S.adj S.alive S.terminals),
      (M[S.terminals.idxOf (u.val : ℕ)]'(hidx_lt hu)).1 ∈ S.nonterminals := fun hu =>
    hM_spec.fst_mem _ (List.getElem_mem (hidx_lt hu))
  have hE_spec : ∀ {u : LiveVert S} (hu : u ∈ liveTerminalSet S.adj S.alive S.terminals),
      IsSecondaryEdge S.adj (M[S.terminals.idxOf (u.val : ℕ)]'(hidx_lt hu))
        (E[S.terminals.idxOf (u.val : ℕ)]'(hE_len.symm ▸ (hM_len ▸ hidx_lt hu))) := fun hu =>
    secondaryEdges_eq_some_getElem hE_eq (hidx_lt hu)
  let p : LiveVert S → LiveVert S := fun u =>
    if hu : u ∈ liveTerminalSet S.adj S.alive S.terminals then
      ⟨⟨(M[S.terminals.idxOf (u.val : ℕ)]'(hidx_lt hu)).1, hS.nonterminals_lt (hp_mem hu)⟩,
        (GLStateInv.mem_nonterminals_iff.mp (hp_mem hu)).left⟩
    else u
  let q : LiveVert S → LiveVert S := fun u =>
    if hu : u ∈ liveTerminalSet S.adj S.alive S.terminals then
      let e := E[S.terminals.idxOf (u.val : ℕ)]'(hE_len.symm ▸ (hM_len ▸ hidx_lt hu))
      have he_live : e.2 ∈ S.alive := hS.isLiveAdj.mem_live_getD (hE_spec hu).mem_adj
      ⟨⟨e.2, hS.alive_lt _ he_live⟩, he_live⟩
    else u
  refine ⟨⟨p, q, ⟨?_, ?_, ?_, ?_⟩, hE_len, fun u hu => ?_⟩⟩
  · intro u₁ hu₁ u₂ hu₂ hEq
    have hu₁' : u₁ ∈ liveTerminalSet S.adj S.alive S.terminals := hu₁
    have hu₂' : u₂ ∈ liveTerminalSet S.adj S.alive S.terminals := hu₂
    simp only [p, dite_eq_left_of_eq_true (eq_true hu₁'),
      dite_eq_left_of_eq_true (eq_true hu₂')] at hEq
    exact matching_fst_inj hM_spec (hidx_lt hu₁') (hidx_lt hu₂')
      (congrArg (fun z => (z.val : ℕ)) hEq)
  · intro u hu
    simp only [p, dite_eq_left_of_eq_true (eq_true hu)]
    have h1 := hM_spec.is_edge _ (List.getElem_mem (hidx_lt hu))
    rwa [matching_snd_eq hM_spec (hidx_lt hu)] at h1
  · intro u hu
    simp only [p, q, dite_eq_left_of_eq_true (eq_true hu)]
    exact (hE_spec hu).mem_adj
  · intro u hu hEq
    simp only [q, dite_eq_left_of_eq_true (eq_true hu)] at hEq
    exact (hE_spec hu).snd_ne
      ((congrArg (fun z => (z.val : ℕ)) hEq).trans (matching_snd_eq hM_spec (hidx_lt hu)).symm)
  · refine ⟨hE_len.symm ▸ (hM_len ▸ hidx_lt hu), ?_⟩
    simp only [p, q, dite_eq_left_of_eq_true (eq_true hu)]
    exact Prod.ext (hE_spec hu).fst_eq rfl

/-- Finding `M`, `E`, and `SecondaryEdgeData S E` on a state with positive capacities and no
out-degree-one pre-terminals. -/
private theorem exists_matching_and_secondaryEdges {S : Algorithm.GLState} (hS : GLStateInv S)
    (hcap : S.capacities.findIdx? (· = 0) = none)
    (hleaf : Algorithm.findLeaf S.adj S.terminals S.nonterminals = none) :
    ∃ M E, S.preTerminalMatching = some M ∧ Algorithm.secondaryEdges S.adj M = some E ∧
      Nonempty (SecondaryEdgeData S E) := by
  obtain ⟨f₀, hf₀⟩ := lemma_4_8 (liveGraph S.adj S.alive)
    (liveTerminalSet S.adj S.alive S.terminals) (liveCap S) (liveAssign S)
    hS.isFlowEssential (hS.pos_liveCap_of_findIdx?_none hcap)
  have hM_some : S.preTerminalMatching.isSome :=
    Algorithm.terminalMatching_isSome hS.terminals_nodup
      GLStateInv.disjoint_nonterminals_terminals
      (fun p hp => hS.nonterminals_lt hp) (fun t ht => hS.terminals_lt ht)
      (exists_terminalMatching_of_preTerminalMatching hS f₀ hf₀)
  obtain ⟨M, hM_eq⟩ := Option.isSome_iff_exists.mp hM_some
  have hM_spec : Algorithm.IsTerminalMatching S.adj S.nonterminals S.terminals M :=
    Algorithm.terminalMatching_spec hS.nonterminals_nodup hS.terminals_nodup
      GLStateInv.disjoint_nonterminals_terminals
      (fun p hp => hS.nonterminals_lt hp) (fun t ht => hS.terminals_lt ht) hM_eq
  have hdeg2 := (findLeaf_eq_none_iff_liveGraph hS.isNormalized hS.isLiveAdj hS.alive_lt).mp hleaf
  have hE_some : (Algorithm.secondaryEdges S.adj M).isSome := by
    refine secondaryEdges_isSome_of_two_le_outDegree_liveGraph hS.isLiveAdj fun pt hpt => ?_
    have hp_nt : pt.1 ∈ S.nonterminals := hM_spec.fst_mem pt hpt
    have ⟨hp_live, hp_not_t⟩ := GLStateInv.mem_nonterminals_iff.mp hp_nt
    have ht_mem : pt.2 ∈ S.terminals := by rw [← hM_spec.map_snd]; exact List.mem_map_of_mem hpt
    refine ⟨hS.alive_lt pt.1 hp_live, hp_live, hdeg2 ⟨⟨pt.1, hS.alive_lt pt.1 hp_live⟩, hp_live⟩ ?_⟩
    exact ⟨by simpa only [liveTerminalSet, mem_filter, mem_univ, true_and] using hp_not_t,
      ⟨⟨pt.2, hS.terminals_lt ht_mem⟩, hS.terminals_sub_alive pt.2 ht_mem⟩,
      mem_filter.mpr ⟨mem_univ _, ht_mem⟩, hM_spec.is_edge pt hpt⟩
  obtain ⟨E, hE_eq⟩ := Option.isSome_iff_exists.mp hE_some
  exact ⟨M, E, hM_eq, hE_eq, mk_secondaryEdgeData hS hM_spec hE_eq⟩

end MatchingAndEdges

section ShiftRound

/-- Equivalence between `S.criticalFor σ E[idx] v = true` and `IsCritical` on `liveGraph`. -/
private theorem criticalFor_iff_liveGraph {S : Algorithm.GLState} (hS : GLStateInv S)
    {E : List (ℕ × ℕ)} (D : SecondaryEdgeData S E)
    {σ : List ℕ}
    (hσ : IsFlowEssentialAssignment (liveGraph S.adj S.alive)
      (liveTerminalSet S.adj S.alive S.terminals) (liveCap S) (liveAssignOf S σ))
    {u : LiveVert S} (hu : u ∈ liveTerminalSet S.adj S.alive S.terminals)
    {v : LiveVert S} (hv : (v.1 : ℕ) ∉ S.terminals) :
    S.criticalFor σ (E[S.terminals.idxOf (u.1 : ℕ)]'(D.getElem_eq u hu).1) v.1 = true ↔
      IsCritical (liveGraph S.adj S.alive) (liveTerminalSet S.adj S.alive S.terminals)
        (D.p u) (D.q u) v (liveAssignOf S σ v) := by
  obtain ⟨hidx, hEeq⟩ := D.getElem_eq u hu
  have ⟨_, _, _, hσ_val⟩ := liveAssignOf_mem_terminals hσ hv
  unfold Algorithm.GLState.criticalFor
  rw [hEeq, ← hσ_val,
    Algorithm.isCritical_iff hS.isNormalized.adj_lt hS.isNormalized.terminals_empty
      (fun t ht => hS.terminals_lt ht) (D.p u).1 (D.q u).1 v.1 (liveAssignOf S σ v).1]
  exact (isCritical_liveGraph_iff hS.isLiveAdj hS.terminals_sub_alive
    (D.p u) (D.q u) v (liveAssignOf S σ v)).symm

/-- Live-edge and non-criticality specification for an edge returned by `shiftRound`. -/
private structure FoundEdgeSpec (S : Algorithm.GLState) (σ : List ℕ) (e : ℕ × ℕ) : Prop where
  fst_lt : e.1 < S.adj.length
  fst_live : e.1 ∈ S.alive
  snd_lt : e.2 < S.adj.length
  snd_live : e.2 ∈ S.alive
  is_edge : e.2 ∈ S.adj.getD e.1 []
  non_critical :
    ∀ v : LiveVert S, v ∉ liveTerminalSet S.adj S.alive S.terminals →
      ¬ IsCritical (liveGraph S.adj S.alive) (liveTerminalSet S.adj S.alive S.terminals)
        ⟨⟨e.1, fst_lt⟩, fst_live⟩ ⟨⟨e.2, snd_lt⟩, snd_live⟩ v (liveAssignOf S σ v)

/-- When `E.find?` succeeds in `shiftRound`, the returned edge is a live edge non-critical for
every live non-terminal under `σ`. -/
private theorem shiftRound_found_spec {S : Algorithm.GLState} (hS : GLStateInv S)
    {E : List (ℕ × ℕ)} (D : SecondaryEdgeData S E)
    {σ : List ℕ}
    (hσ : IsFlowEssentialAssignment (liveGraph S.adj S.alive)
      (liveTerminalSet S.adj S.alive S.terminals) (liveCap S) (liveAssignOf S σ))
    {e : ℕ × ℕ}
    (hfind : E.find? (fun e => S.nonterminals.all fun v => !S.criticalFor σ e v) = some e) :
    FoundEdgeSpec S σ e := by
  have hall : S.nonterminals.all (fun v => !S.criticalFor σ e v) = true :=
    List.find?_some (p := fun e => S.nonterminals.all fun v => !S.criticalFor σ e v) hfind
  obtain ⟨idx, hidx, he_eq⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some hfind)
  have hidx_ts : idx < S.terminals.length := D.len_eq ▸ hidx
  have ht_mem : S.terminals[idx]'hidx_ts ∈ S.terminals := List.getElem_mem hidx_ts
  let u : LiveVert S := ⟨⟨S.terminals[idx]'hidx_ts, hS.terminals_lt ht_mem⟩,
    hS.terminals_sub_alive _ ht_mem⟩
  have hu : u ∈ liveTerminalSet S.adj S.alive S.terminals := mem_filter.mpr ⟨mem_univ _, ht_mem⟩
  have hidx_eq : S.terminals.idxOf (u.val : ℕ) = idx :=
    List.Nodup.idxOf_getElem hS.terminals_nodup _ _
  obtain ⟨hidx', hE_u⟩ := D.getElem_eq u hu
  have he_fg : e = ((D.p u).val.val, (D.q u).val.val) := by
    rw [← he_eq, ← hE_u]; simp only [hidx_eq]
  have ha_eq : e.1 = (D.p u).val.val := congrArg Prod.fst he_fg
  have hb_eq : e.2 = (D.q u).val.val := congrArg Prod.snd he_fg
  have ha_lt : e.1 < S.adj.length := ha_eq ▸ (D.p u).val.isLt
  have ha_live : e.1 ∈ S.alive := ha_eq ▸ (D.p u).property
  have hb_lt : e.2 < S.adj.length := hb_eq ▸ (D.q u).val.isLt
  have hb_live : e.2 ∈ S.alive := hb_eq ▸ (D.q u).property
  refine ⟨ha_lt, ha_live, hb_lt, hb_live,
    by rw [ha_eq, hb_eq]; exact D.isMatching.adj_secondary u hu, fun v hv hcr => ?_⟩
  have hv_not : (v.val : ℕ) ∉ S.terminals := by
    simpa only [liveTerminalSet, mem_filter, mem_univ, true_and] using hv
  have hfalse : S.criticalFor σ e v.val = false := by
    have h1 :=
      List.all_eq_true.mp hall v.val (GLStateInv.mem_nonterminals_iff.mpr ⟨v.property, hv_not⟩)
    simpa only [Bool.not_eq_true'] using h1
  have htrue : S.criticalFor σ (E[S.terminals.idxOf (u.val : ℕ)]'hidx') v.val = true := by
    rw [criticalFor_iff_liveGraph hS D hσ hu hv_not]
    have h1 : (⟨⟨e.1, ha_lt⟩, ha_live⟩ : LiveVert S) = D.p u := Subtype.ext (Fin.ext ha_eq)
    have h2 : (⟨⟨e.2, hb_lt⟩, hb_live⟩ : LiveVert S) = D.q u := Subtype.ext (Fin.ext hb_eq)
    rwa [h1, h2] at hcr
  rw [show E[S.terminals.idxOf (u.val : ℕ)]'hidx' = e by rw [hE_u, he_fg], hfalse] at htrue
  exact Bool.false_ne_true htrue

/-- Data extracted from the `none` branch of `shiftRound`: each terminal `u` has a witness
non-terminal `label u` for which `(D.p u, D.q u)` is critical. -/
private theorem shiftRound_labels_spec {S : Algorithm.GLState} (hS : GLStateInv S)
    {E : List (ℕ × ℕ)} (D : SecondaryEdgeData S E)
    {σ : List ℕ}
    (hσ : IsFlowEssentialAssignment (liveGraph S.adj S.alive)
      (liveTerminalSet S.adj S.alive S.terminals) (liveCap S) (liveAssignOf S σ))
    (hnone : E.find? (fun e => S.nonterminals.all fun v => !S.criticalFor σ e v) = none)
    {u : LiveVert S} (hu : u ∈ liveTerminalSet S.adj S.alive S.terminals) :
    let labels := E.map fun e => (S.nonterminals.find? fun v => S.criticalFor σ e v).getD 0
    let w := labels.getD (S.terminals.idxOf (u.1 : ℕ)) 0
    ∃ (hw : w < S.adj.length) (hwl : w ∈ S.alive),
      w ∉ S.terminals ∧
      IsCritical (liveGraph S.adj S.alive) (liveTerminalSet S.adj S.alive S.terminals)
        (D.p u) (D.q u) ⟨⟨w, hw⟩, hwl⟩ (liveAssignOf S σ ⟨⟨w, hw⟩, hwl⟩) := by
  intro labels w
  obtain ⟨hidx, _⟩ := D.getElem_eq u hu
  set idx := S.terminals.idxOf (u.1 : ℕ)
  set e := E[idx]'hidx
  have hall_false : S.nonterminals.all (fun v => !S.criticalFor σ e v) = false := by
    have h1 := List.find?_eq_none.mp hnone e (List.getElem_mem hidx)
    cases h2 : S.nonterminals.all (fun v => !S.criticalFor σ e v) with
    | false => rfl
    | true => exact absurd h2 h1
  have hex : ∃ v ∈ S.nonterminals, S.criticalFor σ e v = true := by
    by_contra hno
    push Not at hno
    have hall_true : S.nonterminals.all (fun v => !S.criticalFor σ e v) = true :=
      List.all_eq_true.mpr fun v hv => by
        cases hcv : S.criticalFor σ e v with
        | false => rfl
        | true => exact absurd hcv (hno v hv)
    rw [hall_true] at hall_false
    exact Bool.false_ne_true hall_false.symm
  obtain ⟨v₀, hv₀_eq⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  have hw_eq : w = v₀ := by
    have hidx_l : idx < labels.length := by rw [List.length_map]; exact hidx
    dsimp only [w]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_l, Option.getD_some]
    simp only [labels, List.getElem_map, e, hv₀_eq, Option.getD_some]
  have ⟨hv₀_live, hv₀_not⟩ := GLStateInv.mem_nonterminals_iff.mp (List.mem_of_find?_eq_some hv₀_eq)
  rw [hw_eq]
  refine ⟨hS.alive_lt v₀ hv₀_live, hv₀_live, hv₀_not, ?_⟩
  exact (criticalFor_iff_liveGraph hS D hσ hu hv₀_not).mp (List.find?_some hv₀_eq)

/-- Pointwise values of `liveAssignOf S σ'` and `liveAssignOf S σ` on vertices labeled by a cycle
`C`. -/
private theorem liveAssign_shift_on_cycle {S : Algorithm.GLState} (hS : GLStateInv S)
    {σ σ' : List ℕ} {C : List ℕ} {label pred : ℕ → ℕ}
    (hC : CycleSpec pred S.terminals C)
    (hpred_def : ∀ t ∈ S.terminals, pred t = σ.getD (label t) 0)
    (hσ'_on : ∀ t ∈ C, σ'.getD (label t) 0 = t)
    {c : ℕ} (hc : c ∈ C) {v : LiveVert S} (hv : (v.1 : ℕ) = label c) :
    ((liveAssignOf S σ' v).1 : ℕ) = c ∧ ((liveAssignOf S σ v).1 : ℕ) = pred c := by
  have hc_ts : c ∈ S.terminals := hC.mem_ts c hc
  have hpc_ts : pred c ∈ S.terminals := hC.mem_ts _ (hC.pred_mem c hc)
  refine ⟨?_, ?_⟩
  · have h1 : σ'.getD v.1 0 = c := hv ▸ hσ'_on c hc
    rw [liveAssignOf_val (by rw [h1]; exact hS.terminals_lt hc_ts)
      (by rw [h1]; exact hS.terminals_sub_alive c hc_ts), h1]
  · have h1 : σ.getD v.1 0 = pred c := hv ▸ (hpred_def c hc_ts).symm
    rw [liveAssignOf_val (by rw [h1]; exact hS.terminals_lt hpc_ts)
      (by rw [h1]; exact hS.terminals_sub_alive _ hpc_ts), h1]

/-- Set-level swap identity for the vertices assigned to a cycle terminal `t` before and after
shifting along `C`: `t` gains `v_in = label t` and loses `v_out = label t_next`. -/
private theorem insert_assignedTo_shift_eq {S : Algorithm.GLState} (hS : GLStateInv S)
    {σ σ' : List ℕ} {C : List ℕ} {label pred : ℕ → ℕ}
    (hC : CycleSpec pred S.terminals C)
    (hpred_def : ∀ t ∈ S.terminals, pred t = σ.getD (label t) 0)
    (hσ'_on : ∀ t ∈ C, σ'.getD (label t) 0 = t)
    (hσ'_off : ∀ v, (∀ t ∈ C, label t ≠ v) → σ'.getD v 0 = σ.getD v 0)
    {t v_in v_out : LiveVert S} {t_next : ℕ}
    (htC : (t.val : ℕ) ∈ C) (ht_nextC : t_next ∈ C) (hpred_next : pred t_next = t.val)
    (hv_in_eq : (v_in.val : ℕ) = label t.val) (hv_out_eq : (v_out.val : ℕ) = label t_next)
    (hv_in_notT : v_in ∉ liveTerminalSet S.adj S.alive S.terminals)
    (hv_out_notT : v_out ∉ liveTerminalSet S.adj S.alive S.terminals) :
    insert v_out (assignedTo (liveTerminalSet S.adj S.alive S.terminals) (liveAssignOf S σ') t) =
      insert v_in
        (assignedTo (liveTerminalSet S.adj S.alive S.terminals) (liveAssignOf S σ) t) := by
  have hon : ∀ c ∈ C, ∀ v : LiveVert S, (v.val : ℕ) = label c →
      ((liveAssignOf S σ' v).val : ℕ) = c ∧ ((liveAssignOf S σ v).val : ℕ) = pred c :=
    fun _ hc _ hv => liveAssign_shift_on_cycle hS hC hpred_def hσ'_on hc hv
  ext v
  simp only [mem_insert, assignedTo, mem_filter, mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨hvT, hσ'v⟩)
    · exact Or.inr ⟨hv_out_notT,
        Subtype.ext (Fin.ext ((hon t_next ht_nextC v hv_out_eq).right.trans hpred_next))⟩
    · by_cases hlab : ∃ c ∈ C, label c = v.val
      · obtain ⟨c, hcC, hcv⟩ := hlab
        have hct : c = t.val :=
          (hon c hcC v hcv.symm).left.symm.trans (congrArg (fun z => (z.val : ℕ)) hσ'v)
        exact Or.inl (Subtype.ext (Fin.ext
          ((hcv.symm.trans (congrArg label hct)).trans hv_in_eq.symm)))
      · push Not at hlab
        exact Or.inr ⟨hvT, (by simp only [liveAssignOf, hσ'_off v.val hlab] :
          liveAssignOf S σ' v = liveAssignOf S σ v).symm.trans hσ'v⟩
  · rintro (rfl | ⟨hvT, hσv⟩)
    · exact Or.inr ⟨hv_in_notT, Subtype.ext (Fin.ext (hon t.val htC v hv_in_eq).left)⟩
    · by_cases hlab : ∃ c ∈ C, label c = v.val
      · obtain ⟨c, hcC, hcv⟩ := hlab
        have hpc : pred c = pred t_next :=
          ((hon c hcC v hcv.symm).right.symm.trans (congrArg (fun z => (z.val : ℕ)) hσv)).trans
            hpred_next.symm
        have hct : c = t_next := hC.pred_inj c hcC t_next ht_nextC hpc
        exact Or.inl (Subtype.ext (Fin.ext
          ((hcv.symm.trans (congrArg label hct)).trans hv_out_eq.symm)))
      · push Not at hlab
        exact Or.inr ⟨hvT, (by simp only [liveAssignOf, hσ'_off v.val hlab] :
          liveAssignOf S σ' v = liveAssignOf S σ v).trans hσv⟩

/-- Capacity preservation for a terminal `t` lying on the shifted cycle `C`. -/
private theorem card_assignedTo_shift_on_cycle {S : Algorithm.GLState} (hS : GLStateInv S)
    {σ σ' : List ℕ} {C : List ℕ} {label pred : ℕ → ℕ}
    (hC : CycleSpec pred S.terminals C)
    (hpred_def : ∀ t ∈ S.terminals, pred t = σ.getD (label t) 0)
    (hlabel_nt : ∀ t ∈ S.terminals, label t ∈ S.nonterminals)
    (hno_fix : ∀ t ∈ S.terminals, pred t ≠ t)
    (hσ'_on : ∀ t ∈ C, σ'.getD (label t) 0 = t)
    (hσ'_off : ∀ v, (∀ t ∈ C, label t ≠ v) → σ'.getD v 0 = σ.getD v 0)
    {t : LiveVert S} (ht_ts : (t.val : ℕ) ∈ S.terminals) (htC : (t.val : ℕ) ∈ C) :
    (assignedTo (liveTerminalSet S.adj S.alive S.terminals) (liveAssignOf S σ') t).card =
      (assignedTo (liveTerminalSet S.adj S.alive S.terminals) (liveAssignOf S σ) t).card := by
  set T := liveTerminalSet S.adj S.alive S.terminals
  obtain ⟨t_next, ht_nextC, hpred_next⟩ := hC.pred_surj t.val htC
  have hlt_in := hlabel_nt t.val ht_ts
  have hlt_out := hlabel_nt t_next (hC.mem_ts t_next ht_nextC)
  let v_in : LiveVert S :=
    ⟨⟨label t.val, hS.nonterminals_lt hlt_in⟩, (GLStateInv.mem_nonterminals_iff.mp hlt_in).left⟩
  let v_out : LiveVert S :=
    ⟨⟨label t_next, hS.nonterminals_lt hlt_out⟩, (GLStateInv.mem_nonterminals_iff.mp hlt_out).left⟩
  have hv_in_notT : v_in ∉ T := by
    simpa only [T, liveTerminalSet, mem_filter, mem_univ, true_and] using
      (GLStateInv.mem_nonterminals_iff.mp hlt_in).right
  have hv_out_notT : v_out ∉ T := by
    simpa only [T, liveTerminalSet, mem_filter, mem_univ, true_and] using
      (GLStateInv.mem_nonterminals_iff.mp hlt_out).right
  have hv_in_not : v_in ∉ assignedTo T (liveAssignOf S σ) t := fun hm => by
    obtain ⟨_, _, hEq⟩ := mem_filter.mp hm
    have hon := liveAssign_shift_on_cycle hS hC hpred_def hσ'_on htC (v := v_in) rfl
    exact hno_fix t.val ht_ts (hon.right.symm.trans (congrArg (fun z => (z.val : ℕ)) hEq))
  have hv_out_not' : v_out ∉ assignedTo T (liveAssignOf S σ') t := fun hm => by
    obtain ⟨_, _, hEq⟩ := mem_filter.mp hm
    have hon :=
      liveAssign_shift_on_cycle hS hC hpred_def hσ'_on ht_nextC (v := v_out) rfl
    have h1 : t_next = t.val := hon.left.symm.trans (congrArg (fun z => (z.val : ℕ)) hEq)
    exact hno_fix t_next (hC.mem_ts t_next ht_nextC) (hpred_next.trans h1.symm)
  have hset := insert_assignedTo_shift_eq hS hC hpred_def hσ'_on hσ'_off htC ht_nextC hpred_next
    (v_in := v_in) (v_out := v_out) rfl rfl hv_in_notT hv_out_notT
  have h1 := congrArg Finset.card hset
  rw [Finset.card_insert_of_notMem hv_out_not', Finset.card_insert_of_notMem hv_in_not] at h1
  omega

/-- Capacity preservation under shifting the assignment along a cycle `C`: every terminal `t`
retains the same number of assigned vertices. -/
private theorem card_assignedTo_shift_eq {S : Algorithm.GLState} (hS : GLStateInv S)
    {σ σ' : List ℕ} {C : List ℕ} {label pred : ℕ → ℕ}
    (hC : CycleSpec pred S.terminals C)
    (hpred_def : ∀ t ∈ S.terminals, pred t = σ.getD (label t) 0)
    (hlabel_nt : ∀ t ∈ S.terminals, label t ∈ S.nonterminals)
    (hno_fix : ∀ t ∈ S.terminals, pred t ≠ t)
    (hσ'_on : ∀ t ∈ C, σ'.getD (label t) 0 = t)
    (hσ'_off : ∀ v, (∀ t ∈ C, label t ≠ v) → σ'.getD v 0 = σ.getD v 0)
    (t : LiveVert S) (ht : t ∈ liveTerminalSet S.adj S.alive S.terminals) :
    (assignedTo (liveTerminalSet S.adj S.alive S.terminals) (liveAssignOf S σ') t).card =
      (assignedTo (liveTerminalSet S.adj S.alive S.terminals) (liveAssignOf S σ) t).card := by
  have ht_ts : (t.1 : ℕ) ∈ S.terminals := (mem_filter.mp ht).right
  by_cases htC : (t.1 : ℕ) ∈ C
  · exact card_assignedTo_shift_on_cycle hS hC hpred_def hlabel_nt hno_fix hσ'_on hσ'_off ht_ts htC
  · congr 1
    ext v
    simp only [assignedTo, mem_filter, mem_univ, true_and]
    refine and_congr_right fun _ => ?_
    by_cases hlab : ∃ c ∈ C, label c = v.1
    · obtain ⟨c, hcC, hcv⟩ := hlab
      have hon := liveAssign_shift_on_cycle hS hC hpred_def hσ'_on hcC hcv.symm
      have hne1 : liveAssignOf S σ' v ≠ t := fun hEq =>
        htC ((hon.left.symm.trans (congrArg (fun z => (z.1 : ℕ)) hEq)) ▸ hcC)
      have hne2 : liveAssignOf S σ v ≠ t := fun hEq =>
        htC ((hon.right.symm.trans (congrArg (fun z => (z.1 : ℕ)) hEq)) ▸ hC.pred_mem c hcC)
      exact iff_of_false hne1 hne2
    · push Not at hlab
      simp only [liveAssignOf, hσ'_off v.1 hlab]

/-- Strict decrease of `criticalityCost` at each vertex `v = label c` shifted along the
cycle `C`. -/
private theorem criticalityCost_shift_lt {S : Algorithm.GLState} (hS : GLStateInv S)
    {E : List (ℕ × ℕ)} (D : SecondaryEdgeData S E)
    {σ σ' : List ℕ} {C : List ℕ} {label pred : ℕ → ℕ}
    (hC : CycleSpec pred S.terminals C)
    (hσ'_on : ∀ t ∈ C, σ'.getD (label t) 0 = t)
    (hlabel_spec : ∀ t (ht : t ∈ S.terminals),
      let u : LiveVert S := ⟨⟨t, hS.terminals_lt ht⟩, hS.terminals_sub_alive t ht⟩
      ∃ (hw : label t < S.adj.length) (hwl : label t ∈ S.alive),
        label t ∉ S.terminals ∧
        IsCritical (liveGraph S.adj S.alive) (liveTerminalSet S.adj S.alive S.terminals)
          (D.p u) (D.q u) ⟨⟨label t, hw⟩, hwl⟩ (liveAssignOf S σ ⟨⟨label t, hw⟩, hwl⟩))
    {c : ℕ} (hcC : c ∈ C) {v : LiveVert S} (hcv : (v.val : ℕ) = label c) :
    criticalityCost (liveGraph S.adj S.alive) (liveTerminalSet S.adj S.alive S.terminals)
      D.p D.q v (liveAssignOf S σ' v) <
    criticalityCost (liveGraph S.adj S.alive) (liveTerminalSet S.adj S.alive S.terminals)
      D.p D.q v (liveAssignOf S σ v) := by
  have hc_ts := hC.mem_ts c hcC
  obtain ⟨hw, hwl, _, hcr⟩ := hlabel_spec c hc_ts
  let u : LiveVert S := ⟨⟨c, hS.terminals_lt hc_ts⟩, hS.terminals_sub_alive c hc_ts⟩
  have hu : u ∈ liveTerminalSet S.adj S.alive S.terminals := mem_filter.mpr ⟨mem_univ _, hc_ts⟩
  have hv_eq : (⟨⟨label c, hw⟩, hwl⟩ : LiveVert S) = v := Subtype.ext (Fin.ext hcv.symm)
  have hσ'v_eq : liveAssignOf S σ' v = u := by
    have h1 : σ'.getD v.val 0 = c := hcv ▸ hσ'_on c hcC
    apply Subtype.ext; apply Fin.ext
    rw [liveAssignOf_val (by rw [h1]; exact hS.terminals_lt hc_ts)
      (by rw [h1]; exact hS.terminals_sub_alive c hc_ts), h1]
  rw [hσ'v_eq]; rw [hv_eq] at hcr
  exact criticalityCost_lt_of_isCritical D.isMatching hu hcr

/-- Potential decrease along a cycle shift (Lemma 4.12). -/
private theorem assignmentPotential_shift_lt {S : Algorithm.GLState} (hS : GLStateInv S)
    {E : List (ℕ × ℕ)} (D : SecondaryEdgeData S E)
    {σ σ' : List ℕ} {C : List ℕ} {label pred : ℕ → ℕ}
    (hC : CycleSpec pred S.terminals C)
    (hσ'_on : ∀ t ∈ C, σ'.getD (label t) 0 = t)
    (hσ'_off : ∀ v, (∀ t ∈ C, label t ≠ v) → σ'.getD v 0 = σ.getD v 0)
    (hlabel_spec : ∀ t (ht : t ∈ S.terminals),
      let u : LiveVert S := ⟨⟨t, hS.terminals_lt ht⟩, hS.terminals_sub_alive t ht⟩
      ∃ (hw : label t < S.adj.length) (hwl : label t ∈ S.alive),
        label t ∉ S.terminals ∧
        IsCritical (liveGraph S.adj S.alive) (liveTerminalSet S.adj S.alive S.terminals)
          (D.p u) (D.q u) ⟨⟨label t, hw⟩, hwl⟩ (liveAssignOf S σ ⟨⟨label t, hw⟩, hwl⟩)) :
    assignmentPotential (liveGraph S.adj S.alive) (liveTerminalSet S.adj S.alive S.terminals)
      D.p D.q (liveAssignOf S σ') <
    assignmentPotential (liveGraph S.adj S.alive) (liveTerminalSet S.adj S.alive S.terminals)
      D.p D.q (liveAssignOf S σ) := by
  unfold assignmentPotential
  refine Finset.sum_lt_sum (fun v _ => ?_) ?_
  · by_cases hlab : ∃ c ∈ C, label c = v.val
    · obtain ⟨c, hcC, hcv⟩ := hlab
      exact Nat.le_of_lt (criticalityCost_shift_lt hS D hC hσ'_on hlabel_spec hcC hcv.symm)
    · push Not at hlab
      simp only [liveAssignOf, hσ'_off v.val hlab, Nat.le_refl]
  · obtain ⟨c, _, hC_eq⟩ := List.exists_cons_of_ne_nil hC.ne_nil
    have hcC : c ∈ C := hC_eq ▸ List.mem_cons_self
    obtain ⟨hw, hwl, hwnot, _⟩ := hlabel_spec c (hC.mem_ts c hcC)
    let v : LiveVert S := ⟨⟨label c, hw⟩, hwl⟩
    have hvT : v ∉ liveTerminalSet S.adj S.alive S.terminals := by
      simpa only [liveTerminalSet, mem_filter, mem_univ, true_and] using hwnot
    exact ⟨v, mem_filter.mpr ⟨mem_univ _, hvT⟩,
      criticalityCost_shift_lt hS D hC hσ'_on hlabel_spec hcC rfl⟩

/-- Preserving essentiality of every assigned terminal after shifting along the cycle `C`
(Lemma 4.9). -/
private theorem shiftRound_shift_essential {S : Algorithm.GLState} (hS : GLStateInv S)
    {E : List (ℕ × ℕ)} (D : SecondaryEdgeData S E)
    {σ σ' : List ℕ} {C : List ℕ} {label pred : ℕ → ℕ}
    (hσ : IsFlowEssentialAssignment (liveGraph S.adj S.alive)
      (liveTerminalSet S.adj S.alive S.terminals) (liveCap S) (liveAssignOf S σ))
    (hC : CycleSpec pred S.terminals C)
    (hσ'_on : ∀ t ∈ C, σ'.getD (label t) 0 = t)
    (hσ'_off : ∀ v, (∀ t ∈ C, label t ≠ v) → σ'.getD v 0 = σ.getD v 0)
    (hlabel_spec : ∀ t (ht : t ∈ S.terminals),
      let u : LiveVert S := ⟨⟨t, hS.terminals_lt ht⟩, hS.terminals_sub_alive t ht⟩
      ∃ (hw : label t < S.adj.length) (hwl : label t ∈ S.alive),
        label t ∉ S.terminals ∧
        IsCritical (liveGraph S.adj S.alive) (liveTerminalSet S.adj S.alive S.terminals)
          (D.p u) (D.q u) ⟨⟨label t, hw⟩, hwl⟩ (liveAssignOf S σ ⟨⟨label t, hw⟩, hwl⟩)) :
    ∀ v : LiveVert S, v ∉ liveTerminalSet S.adj S.alive S.terminals →
      IsEssential (liveGraph S.adj S.alive) (liveTerminalSet S.adj S.alive S.terminals)
        (liveAssignOf S σ' v) v := by
  intro v hv
  by_cases hlab : ∃ c ∈ C, label c = v.val
  · obtain ⟨c, hcC, hcv⟩ := hlab
    have hc_ts := hC.mem_ts c hcC
    obtain ⟨hw, hwl, _, hcr⟩ := hlabel_spec c hc_ts
    let u : LiveVert S := ⟨⟨c, hS.terminals_lt hc_ts⟩, hS.terminals_sub_alive c hc_ts⟩
    have hu : u ∈ liveTerminalSet S.adj S.alive S.terminals := mem_filter.mpr ⟨mem_univ _, hc_ts⟩
    have h1 : σ'.getD v.val 0 = c := hcv ▸ hσ'_on c hcC
    rw [show liveAssignOf S σ' v = u from Subtype.ext (Fin.ext (by
      rw [liveAssignOf_val (by rw [h1]; exact hS.terminals_lt hc_ts)
        (by rw [h1]; exact hS.terminals_sub_alive c hc_ts), h1]))]
    rw [show (⟨⟨label c, hw⟩, hwl⟩ : LiveVert S) = v from Subtype.ext (Fin.ext hcv)] at hcr
    exact lemma_4_9 _ _ hu (D.isMatching.adj_matching u hu) (D.isMatching.secondary_ne u hu) hcr
  · push Not at hlab
    simpa only [liveAssignOf, hσ'_off v.val hlab] using hσ.left v hv

/-- Postcondition of one cycle-shifting round of `GLState.shiftRound`. -/
private structure ShiftStepSpec (S : Algorithm.GLState) {E : List (ℕ × ℕ)}
    (D : SecondaryEdgeData S E) (σ σ' : List ℕ) : Prop where
  step_eq : S.shiftRound E (σ, none) = (σ', none)
  length_eq : σ'.length = S.adj.length
  isFlowEssential :
    IsFlowEssentialAssignment (liveGraph S.adj S.alive)
      (liveTerminalSet S.adj S.alive S.terminals) (liveCap S) (liveAssignOf S σ')
  potential_lt :
    assignmentPotential (liveGraph S.adj S.alive) (liveTerminalSet S.adj S.alive S.terminals)
      D.p D.q (liveAssignOf S σ') <
    assignmentPotential (liveGraph S.adj S.alive) (liveTerminalSet S.adj S.alive S.terminals)
      D.p D.q (liveAssignOf S σ)

/-- Under `shiftRound`'s labeling, `pred t = σ(label t)` has no fixed points (Lemma 4.13). -/
private theorem shiftRound_pred_no_fix {S : Algorithm.GLState} (hS : GLStateInv S)
    {E : List (ℕ × ℕ)} (D : SecondaryEdgeData S E) {σ : List ℕ} {label : ℕ → ℕ}
    (hσ : IsFlowEssentialAssignment (liveGraph S.adj S.alive)
      (liveTerminalSet S.adj S.alive S.terminals) (liveCap S) (liveAssignOf S σ))
    (hlabel_spec : ∀ t (ht : t ∈ S.terminals),
      let u : LiveVert S := ⟨⟨t, hS.terminals_lt ht⟩, hS.terminals_sub_alive t ht⟩
      ∃ (hw : label t < S.adj.length) (hwl : label t ∈ S.alive),
        label t ∉ S.terminals ∧
        IsCritical (liveGraph S.adj S.alive) (liveTerminalSet S.adj S.alive S.terminals)
          (D.p u) (D.q u) ⟨⟨label t, hw⟩, hwl⟩ (liveAssignOf S σ ⟨⟨label t, hw⟩, hwl⟩))
    {t : ℕ} (ht : t ∈ S.terminals) : σ.getD (label t) 0 ≠ t := by
  intro hEq
  obtain ⟨hw, hwl, hwnot, hcr⟩ := hlabel_spec t ht
  let u : LiveVert S := ⟨⟨t, hS.terminals_lt ht⟩, hS.terminals_sub_alive t ht⟩
  have hu : u ∈ liveTerminalSet S.adj S.alive S.terminals := mem_filter.mpr ⟨mem_univ _, ht⟩
  obtain ⟨_, _, _, hσ_val⟩ := liveAssignOf_mem_terminals hσ (v := ⟨⟨label t, hw⟩, hwl⟩) hwnot
  rw [show liveAssignOf S σ ⟨⟨label t, hw⟩, hwl⟩ = u from
    Subtype.ext (Fin.ext (hσ_val.trans hEq))] at hcr
  exact lemma_4_13 _ _ (D.isMatching.adj_matching u hu) (D.isMatching.secondary_ne u hu) hcr

/-- One step of `GLState.shiftRound` when no non-critical edge is found yet: preserves
`σ.length = S.adj.length` and `IsFlowEssentialAssignment`, and strictly decreases
`assignmentPotential` (Lemma 4.12). -/
private theorem shiftRound_shift_spec {S : Algorithm.GLState} (hS : GLStateInv S)
    (halive : S.alive ≠ []) {E : List (ℕ × ℕ)} (D : SecondaryEdgeData S E)
    {σ : List ℕ} (hσ_len : σ.length = S.adj.length)
    (hσ : IsFlowEssentialAssignment (liveGraph S.adj S.alive)
      (liveTerminalSet S.adj S.alive S.terminals) (liveCap S) (liveAssignOf S σ))
    (hnone : E.find? (fun e => S.nonterminals.all fun v => !S.criticalFor σ e v) = none) :
    ∃ σ', ShiftStepSpec S D σ σ' := by
  let labels := E.map fun e => (S.nonterminals.find? fun v => S.criticalFor σ e v).getD 0
  let label (t : ℕ) : ℕ := labels.getD (S.terminals.idxOf t) 0
  let pred (t : ℕ) : ℕ := σ.getD (label t) 0
  let k := S.terminals.length
  let C := Algorithm.GLState.cycleFrom pred (pred^[k] (S.terminals.headD 0)) k
  let σ' := C.foldl (fun σ t => σ.set (label t) t) σ
  have hlabel_spec : ∀ t (ht : t ∈ S.terminals),
      let u : LiveVert S := ⟨⟨t, hS.terminals_lt ht⟩, hS.terminals_sub_alive t ht⟩
      ∃ (hw : label t < S.adj.length) (hwl : label t ∈ S.alive),
        label t ∉ S.terminals ∧
        IsCritical (liveGraph S.adj S.alive) (liveTerminalSet S.adj S.alive S.terminals)
          (D.p u) (D.q u) ⟨⟨label t, hw⟩, hwl⟩ (liveAssignOf S σ ⟨⟨label t, hw⟩, hwl⟩) :=
    fun t ht => shiftRound_labels_spec hS D hσ hnone
      (u := ⟨⟨t, hS.terminals_lt ht⟩, hS.terminals_sub_alive t ht⟩)
      (mem_filter.mpr ⟨mem_univ _, ht⟩)
  have hlabel_nt : ∀ t ∈ S.terminals, label t ∈ S.nonterminals := fun t ht => by
    obtain ⟨_, hwl, hwnot, _⟩ := hlabel_spec t ht
    exact GLStateInv.mem_nonterminals_iff.mpr ⟨hwl, hwnot⟩
  have hclosed : ∀ t ∈ S.terminals, pred t ∈ S.terminals := fun t ht => by
    obtain ⟨hw, hwl, hwnot, _⟩ := hlabel_spec t ht
    obtain ⟨_, _, hts, _⟩ := liveAssignOf_mem_terminals hσ (v := ⟨⟨label t, hw⟩, hwl⟩) hwnot
    exact hts
  have hno_fix : ∀ t ∈ S.terminals, pred t ≠ t := fun _ ht =>
    shiftRound_pred_no_fix hS D hσ hlabel_spec ht
  have hC : CycleSpec pred S.terminals C :=
    cycleFrom_spec hS.terminals_nodup (hS.terminals_ne_nil halive) hclosed
  have hσ'_on : ∀ t ∈ C, σ'.getD (label t) 0 = t := fun t ht =>
    getD_foldl_set_of_mem C label σ hC.nodup
      (fun c hc => hσ_len.symm ▸ hS.nonterminals_lt (hlabel_nt c (hC.mem_ts c hc)))
      (fun t₁ ht₁ t₂ ht₂ hEq => hC.pred_inj t₁ ht₁ t₂ ht₂ (congrArg (fun a => σ.getD a 0) hEq)) ht
  have hσ'_off : ∀ v, (∀ t ∈ C, label t ≠ v) → σ'.getD v 0 = σ.getD v 0 := fun v hne =>
    getD_foldl_set_of_ne C label σ hne
  refine ⟨σ', by simp only [Algorithm.GLState.shiftRound, hnone, labels, label, pred, k, C, σ'],
    (length_foldl_set C label σ).trans hσ_len,
    ⟨shiftRound_shift_essential hS D hσ hC hσ'_on hσ'_off hlabel_spec, fun t ht =>
      (card_assignedTo_shift_eq hS hC (fun _ _ => rfl) hlabel_nt hno_fix hσ'_on hσ'_off t ht).trans
        (hσ.right t ht)⟩,
    assignmentPotential_shift_lt hS D hC hσ'_on hσ'_off hlabel_spec⟩

/-- Iterating `GLState.shiftRound` preserves a found edge `(σ, some e)`. -/
private theorem iterate_shiftRound_some (S : Algorithm.GLState) (E : List (ℕ × ℕ))
    (σ : List ℕ) (e : ℕ × ℕ) :
    ∀ n, (S.shiftRound E)^[n] (σ, some e) = (σ, some e)
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply]
    exact iterate_shiftRound_some S E σ e n

/-- The postcondition of `Algorithm.GLState.shiftAssignment` (Lemma 4.5): the returned assignment
`σ'` has length `S.adj.length` and witnesses the Flow-Essential Assignment Condition, and the
returned edge `e` is a live edge of `S` that is non-critical for `(v, σ'(v))` for every live
non-terminal `v`. -/
structure ShiftAssignmentSpec (S : Algorithm.GLState) (σ' : List ℕ) (e : ℕ × ℕ) : Prop where
  /-- The updated assignment list keeps length `n = S.adj.length`. -/
  assignment_length : σ'.length = S.adj.length
  /-- The updated assignment witnesses the Flow-Essential Assignment Condition on `liveGraph`. -/
  isFlowEssential :
    IsFlowEssentialAssignment (liveGraph S.adj S.alive)
      (liveTerminalSet S.adj S.alive S.terminals) (liveCap S) (liveAssignOf S σ')
  /-- Source endpoint is `< S.adj.length`. -/
  fst_lt : e.1 < S.adj.length
  /-- Source endpoint is live. -/
  fst_live : e.1 ∈ S.alive
  /-- Target endpoint is `< S.adj.length`. -/
  snd_lt : e.2 < S.adj.length
  /-- Target endpoint is live. -/
  snd_live : e.2 ∈ S.alive
  /-- `e` is a directed edge in `S.adj`. -/
  is_edge : e.2 ∈ S.adj.getD e.1 []
  /-- `e` is critical for no `(v, σ'(v))` among live non-terminals `v`. -/
  non_critical :
    ∀ v : LiveVert S, v ∉ liveTerminalSet S.adj S.alive S.terminals →
      ¬ IsCritical (liveGraph S.adj S.alive) (liveTerminalSet S.adj S.alive S.terminals)
        ⟨⟨e.1, fst_lt⟩, fst_live⟩ ⟨⟨e.2, snd_lt⟩, snd_live⟩ v (liveAssignOf S σ' v)

/-- Bounded termination of `GLState.shiftRound`: when `assignmentPotential ≤ r`, running `r + 1`
rounds always terminates with `(σ', some e)` where `σ'` is flow-essential and `e` is
non-critical. -/
private theorem iterate_shiftRound_spec {S : Algorithm.GLState} (hS : GLStateInv S)
    (halive : S.alive ≠ []) {E : List (ℕ × ℕ)} (D : SecondaryEdgeData S E) :
    ∀ r (σ : List ℕ), σ.length = S.adj.length →
      IsFlowEssentialAssignment (liveGraph S.adj S.alive)
        (liveTerminalSet S.adj S.alive S.terminals) (liveCap S) (liveAssignOf S σ) →
      assignmentPotential (liveGraph S.adj S.alive) (liveTerminalSet S.adj S.alive S.terminals)
        D.p D.q (liveAssignOf S σ) ≤ r →
      ∃ σ' e, (S.shiftRound E)^[r + 1] (σ, none) = (σ', some e) ∧
        ShiftAssignmentSpec S σ' e
  | r, σ, hσ_len, hσ, hpot => by
    rw [Function.iterate_succ_apply]
    cases hfind : E.find? (fun e => S.nonterminals.all fun v => !S.criticalFor σ e v) with
    | some e =>
      have h1 : S.shiftRound E (σ, none) = (σ, some e) := by
        simp only [Algorithm.GLState.shiftRound, hfind]
      rw [h1, iterate_shiftRound_some]
      have hf := shiftRound_found_spec hS D hσ hfind
      exact ⟨σ, e, rfl, hσ_len, hσ, hf.fst_lt, hf.fst_live, hf.snd_lt, hf.snd_live,
        hf.is_edge, hf.non_critical⟩
    | none =>
      obtain ⟨σ₁, hstep⟩ := shiftRound_shift_spec hS halive D hσ_len hσ hfind
      cases r with
      | zero => exact absurd hstep.potential_lt (by omega)
      | succ r' =>
        rw [hstep.step_eq]
        exact iterate_shiftRound_spec hS halive D r' σ₁ hstep.length_eq hstep.isFlowEssential
          (by have := hstep.potential_lt; omega)

end ShiftRound

section Lemma45

/-- **Lemma 4.5** (Section 4.2, Existence of a non-critical edge — procedure part): on a valid
nonempty state `S` whose capacities are all positive and which has no pre-terminal of out-degree
one, `Algorithm.GLState.shiftAssignment` terminates within its `k |V \ T| + 1` rounds and returns
`some (σ', e)` satisfying `ShiftAssignmentSpec S σ' e`. -/
theorem lemma_4_5 {S : Algorithm.GLState} (hS : GLStateInv S)
    (halive : S.alive ≠ [])
    (hcap : S.capacities.findIdx? (· = 0) = none)
    (hleaf : Algorithm.findLeaf S.adj S.terminals S.nonterminals = none) :
    ∃ σ' e, S.shiftAssignment = some (σ', e) ∧ ShiftAssignmentSpec S σ' e := by
  obtain ⟨M, E, hM, hE, ⟨D⟩⟩ := exists_matching_and_secondaryEdges hS hcap hleaf
  have hcard_T : (liveTerminalSet S.adj S.alive S.terminals).card = S.terminals.length := by
    have hbij : (liveTerminalSet S.adj S.alive S.terminals).card = S.terminals.toFinset.card := by
      refine Finset.card_bij (fun v _ => (v.val : ℕ)) ?_ ?_ ?_
      · intro v hv; exact List.mem_toFinset.mpr (mem_filter.mp hv).right
      · intro a _ b _ hab; exact Subtype.ext (Fin.ext hab)
      · intro t ht
        have hts : t ∈ S.terminals := List.mem_toFinset.mp ht
        exact ⟨⟨⟨t, hS.terminals_lt hts⟩, hS.terminals_sub_alive t hts⟩,
          mem_filter.mpr ⟨mem_univ _, hts⟩, rfl⟩
    rw [hbij, List.toFinset_card_of_nodup hS.terminals_nodup]
  have hpot_le : assignmentPotential (liveGraph S.adj S.alive)
      (liveTerminalSet S.adj S.alive S.terminals) D.p D.q (liveAssign S) ≤
      S.terminals.length * S.nonterminals.length := by
    rw [← hcard_T, ← hS.card_nonterminals]
    exact assignmentPotential_le _ _ D.p D.q (liveAssign S)
  obtain ⟨σ', e, hiter, hspec⟩ :=
    iterate_shiftRound_spec hS halive D
      (S.terminals.length * S.nonterminals.length) S.assignment hS.assignment_length
      hS.isFlowEssential hpot_le
  refine ⟨σ', e, ?_, hspec⟩
  simp only [Algorithm.GLState.shiftAssignment, bind, hM, Option.bind_some, hE, hiter]

end Lemma45

end Papers.arxiv_2608_30945

end
