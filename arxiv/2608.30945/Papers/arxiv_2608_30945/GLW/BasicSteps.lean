/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.GLW.Invariant
import Papers.arxiv_2608_30945.Bridge.Choices
import Papers.arxiv_2608_30945.Bridge.Iso
import Papers.arxiv_2608_30945.GL.Cycle
import Papers.arxiv_2608_30945.GL.State
import Papers.arxiv_2608_30945.Weighted.Contraction
import Papers.arxiv_2608_30945.Weighted.DeleteTerminal

/-!
# Zero-capacity removal and leaf contraction steps of `GLWeightedPartition`

Proves that the first two operations of `Algorithm.GLWState.step` (Algorithm 4, lines 3–14)
preserve `GLWInv I` and strictly decrease `glwMeasure`:

* `removeTerminal_step`: removing a terminal with capacity zero (Lemma 5.1).
* `contract_step`: contracting a pre-terminal of out-degree one into its unique terminal
  out-neighbour (Lemma 5.2).
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

section RemoveTerminalStep

/-- Membership in `ts.eraseIdx i` for a duplicate-free list `ts`. -/
private lemma mem_eraseIdx_iff_of_nodup {ts : List ℕ} (hnd : ts.Nodup) {i : ℕ}
    (hi : i < ts.length) (x : ℕ) :
    x ∈ ts.eraseIdx i ↔ x ∈ ts ∧ x ≠ ts[i] := by
  constructor
  · intro hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    rw [List.length_eraseIdx_of_lt hi] at hj
    rw [List.getElem_eraseIdx]
    split_ifs with hlt
    · refine ⟨List.getElem_mem (by omega), fun heq => ?_⟩
      have := (List.Nodup.getElem_inj_iff hnd).mp heq
      omega
    · refine ⟨List.getElem_mem (by omega), fun heq => ?_⟩
      have := (List.Nodup.getElem_inj_iff hnd).mp heq
      omega
  · rintro ⟨hx, hne⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hji : j ≠ i := fun h => hne (by subst h; rfl)
    by_cases hlt : j < i
    · have hj' : j < (ts.eraseIdx i).length := by rw [List.length_eraseIdx_of_lt hi]; omega
      have hget : (ts.eraseIdx i)[j] = ts[j] := by
        simp only [List.getElem_eraseIdx, hlt, ↓reduceDIte]
      exact hget ▸ List.getElem_mem hj'
    · have hj' : j - 1 < (ts.eraseIdx i).length := by rw [List.length_eraseIdx_of_lt hi]; omega
      have hget : (ts.eraseIdx i)[j - 1] = ts[j] := by
        have hnot : ¬(j - 1 < i) := by omega
        simp only [List.getElem_eraseIdx, hnot, ↓reduceDIte]
        congr 1; omega
      exact hget ▸ List.getElem_mem hj'

/-- Helper: transporting `SatisfiesSplitAssignmentCondition` across `removeTerminal i` via
Lemma 5.1. -/
private lemma removeTerminal_splitCond {I : WeightedInstance} {S : Algorithm.GLWState}
    (h : GLWInv I S) {i : ℕ} (hi : i < S.terminals.length)
    (hcap0 : S.capacities[i]'(h.capacities_len.symm ▸ hi) = 0) :
    let S' := S.removeTerminal i
    SatisfiesSplitAssignmentCondition (liveGraph S'.adj S'.alive)
      (liveTerminalSet S'.adj S'.alive S'.terminals)
      (fun v => capacityOf S'.terminals S'.capacities v.1)
      (fun v => S'.weights.getD v.1 0) := by
  intro S'
  set t := S.terminals[i]
  have ht_eq : S.terminals.getD i 0 = t := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have ht_mem : t ∈ S.terminals := List.getElem_mem hi
  have ht_lt : t < S.adj.length := h.terminals_lt ht_mem
  have ht_alive : t ∈ S.alive := h.terminals_sub_alive t ht_mem
  let tL : {v : Fin S.adj.length // (v : ℕ) ∈ S.alive} := ⟨⟨t, ht_lt⟩, ht_alive⟩
  have htL_mem : tL ∈ liveTerminalSet S.adj S.alive S.terminals :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_mem⟩
  have hcap_tL : capacityOf S.terminals S.capacities tL.1 = 0 :=
    (capacityOf_getElem h.terminals_nodup h.capacities_len hi ht_lt).trans hcap0
  have h51 := (lemma_5_1 (liveGraph S.adj S.alive) (liveTerminalSet S.adj S.alive S.terminals)
    (fun v => capacityOf S.terminals S.capacities v.1) (fun v => S.weights.getD v.1 0)
    h.split_cond htL_mem hcap_tL).1
  let iso := liveGraphDeleteVertexIso S.adj S.alive h.alive_nodup tL
  have hT_iff : ∀ x, x ∈ S.terminals.eraseIdx i ↔ x ∈ S.terminals ∧ x ≠ t :=
    mem_eraseIdx_iff_of_nodup h.terminals_nodup hi
  have hres : ∀ t', t' = t →
      SatisfiesSplitAssignmentCondition
        (liveGraph (Algorithm.deleteVertex S.adj t') (S.alive.erase t'))
        (liveTerminalSet (Algorithm.deleteVertex S.adj t') (S.alive.erase t')
          (S.terminals.eraseIdx i))
        (fun v => capacityOf (S.terminals.eraseIdx i) (S.capacities.eraseIdx i) v.1)
        (fun v => S.weights.getD v.1 0) := by
    rintro t' rfl
    refine (satisfiesSplitAssignmentCondition_map_iff iso _ _ _).mp ?_
    rw [liveTerminalSet_map_deleteVertex S.adj S.alive h.alive_nodup tL S.terminals
      (S.terminals.eraseIdx i) hT_iff]
    refine satisfiesSplitAssignmentCondition_congr ?_ (fun _ _ => rfl) h51
    intro x hx
    have hxT : (x.val.val : ℕ) ∈ S.terminals := (Finset.mem_filter.mp (Finset.mem_subtype.mp hx)).2
    have hxne : (x.val.val : ℕ) ≠ t := fun heq => x.property (Subtype.ext (Fin.ext heq))
    exact (capacityOf_eraseIdx h.terminals_nodup h.capacities_len hi hxT hxne).symm
  exact hres (S.terminals.getD i 0) ht_eq

/-- Helper: `edge_lift` preservation under `S.removeTerminal i`. -/
private lemma removeTerminal_edge_lift {I : WeightedInstance} {S : Algorithm.GLWState}
    (h : GLWInv I S) {i : ℕ} (hi : i < S.terminals.length)
    (ht_eq : S.terminals.getD i 0 = S.terminals[i])
    (hT_iff : ∀ x, x ∈ S.terminals.eraseIdx i ↔ x ∈ S.terminals ∧ x ≠ S.terminals[i]) :
    ∀ u v, u < I.n → v < I.n → v ∈ (S.removeTerminal i).adj.getD u [] →
      (v ∉ (S.removeTerminal i).terminals → v ∈ I.adj.getD u []) ∧
      (v ∈ (S.removeTerminal i).terminals →
        ∃ w < I.n, w ∈ I.adj.getD u [] ∧
          (w = v ∨ (w ∉ (S.removeTerminal i).alive ∧ (S.removeTerminal i).part.getD w 0 = v))) := by
  set t := S.terminals[i]
  have ht_alive : t ∈ S.alive := h.terminals_sub_alive t (List.getElem_mem hi)
  intro u v hu hv huv
  dsimp only [Algorithm.GLWState.removeTerminal] at huv ⊢
  rw [ht_eq, deleteVertex_getD] at huv
  split_ifs at huv with hut
  · exact absurd huv List.not_mem_nil
  · obtain ⟨huv_S, hvt_b⟩ := List.mem_filter.mp huv
    have hvt : v ≠ t := decide_eq_true_iff.mp hvt_b
    have hvT_iff : v ∈ S.terminals.eraseIdx i ↔ v ∈ S.terminals := by
      rw [hT_iff v, and_iff_left hvt]
    have hlift := h.edge_lift u v hu hv huv_S
    refine ⟨fun hvnot => hlift.left (fun hm => hvnot (hvT_iff.mpr hm)), fun hvT => ?_⟩
    obtain ⟨w, hw_lt, hw_adj, hw_case⟩ := hlift.right (hvT_iff.mp hvT)
    refine ⟨w, hw_lt, hw_adj, ?_⟩
    rcases hw_case with rfl | ⟨hw_dead, hw_part⟩
    · exact Or.inl rfl
    · have hwt : w ≠ t := fun heq => hw_dead (heq ▸ ht_alive)
      refine Or.inr ⟨fun hm => hw_dead (List.mem_of_mem_erase hm), ?_⟩
      rw [ht_eq, getD_set_ne S.part (Ne.symm hwt), hw_part]

/-- Helper: `part_connected` preservation under `S.removeTerminal i`. -/
private lemma removeTerminal_part_connected {I : WeightedInstance} {S : Algorithm.GLWState}
    (h : GLWInv I S) {i : ℕ} (hi : i < S.terminals.length)
    (ht_eq : S.terminals.getD i 0 = S.terminals[i]) :
    ∀ u < I.n, u ∉ (S.removeTerminal i).alive →
      ∃ p : List ℕ, p.Nodup ∧ p.head? = some u ∧
        p.getLast? = some ((S.removeTerminal i).part.getD u 0) ∧
        p.IsChain (fun a b => b ∈ I.adj.getD a []) ∧
        ∀ x ∈ p, x < I.n ∧ (x = (S.removeTerminal i).part.getD u 0 ∨
          (x ∉ (S.removeTerminal i).alive ∧
            (S.removeTerminal i).part.getD x 0 = (S.removeTerminal i).part.getD u 0)) := by
  set t := S.terminals[i]
  have ht_alive : t ∈ S.alive := h.terminals_sub_alive t (List.getElem_mem hi)
  have ht_lt : t < I.n := h.alive_lt t ht_alive
  intro u hu hu_dead
  dsimp only [Algorithm.GLWState.removeTerminal] at hu_dead ⊢
  rw [ht_eq] at hu_dead ⊢
  by_cases hut : u = t
  · rw [hut, getD_set_self S.part (h.part_len.symm ▸ ht_lt)]
    refine ⟨[t], List.nodup_singleton t, rfl, rfl, List.isChain_singleton t, fun x hx => ?_⟩
    rw [List.mem_singleton.mp hx]
    exact ⟨ht_lt, Or.inl rfl⟩
  · have hu_dead_S : u ∉ S.alive := fun hm =>
      hu_dead (h.alive_nodup.mem_erase_iff.mpr ⟨hut, hm⟩)
    rw [getD_set_ne S.part (Ne.symm hut)]
    obtain ⟨p, hnd, hhead, hlast, hchain, hpmem⟩ := h.part_connected u hu hu_dead_S
    refine ⟨p, hnd, hhead, hlast, hchain, fun x hx => ?_⟩
    obtain ⟨hx_lt, hx_case⟩ := hpmem x hx
    refine ⟨hx_lt, ?_⟩
    rcases hx_case with rfl | ⟨hx_dead, hx_part⟩
    · exact Or.inl rfl
    · have hxt : x ≠ t := fun heq => hx_dead (heq ▸ ht_alive)
      refine Or.inr ⟨fun hm => hx_dead (List.mem_of_mem_erase hm), ?_⟩
      rw [getD_set_ne S.part (Ne.symm hxt), hx_part]

/-- Helper: `dead_weight_le` preservation under `S.removeTerminal i`. -/
private lemma removeTerminal_dead_weight_le {I : WeightedInstance} {S : Algorithm.GLWState}
    (hpos : HasPositiveWeights I) (h : GLWInv I S) {i : ℕ}
    (hi : i < S.terminals.length) (hiC : i < S.capacities.length)
    (hcap0 : S.capacities[i]'hiC = 0)
    (hT_iff : ∀ x, x ∈ S.terminals.eraseIdx i ↔ x ∈ S.terminals ∧ x ≠ S.terminals[i])
    (hwt_eq : ∀ u, glwAssignedWeight I (S.removeTerminal i) u = glwAssignedWeight I S u) :
    ∀ x ∈ I.terminals, x ∉ (S.removeTerminal i).terminals →
      glwAssignedWeight I (S.removeTerminal i) x ≤
        I.capacities.getD (I.terminals.idxOf x) 0 +
          listMaxWeight I.n I.terminals I.weights - 1 := by
  set t := S.terminals[i]
  have ht_mem : t ∈ S.terminals := List.getElem_mem hi
  intro x hx hx_notT'
  rw [hwt_eq x]
  by_cases hxT : x ∈ S.terminals
  · have hxt : x = t := by
      by_contra hne
      exact hx_notT' ((hT_iff x).mpr ⟨hxT, hne⟩)
    rw [hxt]
    have hlive := h.live_weight_eq t ht_mem
    have hcap_t : S.capacities.getD (S.terminals.idxOf t) 0 = 0 := by
      have hidx : S.terminals.idxOf t = i := List.Nodup.idxOf_getElem h.terminals_nodup i hi
      rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiC, Option.getD_some]
      exact hcap0
    rw [hcap_t, Nat.add_zero] at hlive
    by_cases hwmax : listMaxWeight I.n I.terminals I.weights = 0
    · have hallT : ∀ v < I.n, v ∈ I.terminals :=
        fun _ hv => mem_terminals_of_listMaxWeight_eq_zero hpos hwmax hv
      have hzero : glwAssignedWeight I S t = 0 := by
        unfold glwAssignedWeight
        have hnil : ((List.range I.n).filter fun v =>
            v ∉ S.alive ∧ v ∉ I.terminals ∧ S.part.getD v 0 = t) = [] := by
          rw [List.filter_eq_nil_iff]
          intro v hv
          have hvT := hallT v (List.mem_range.mp hv)
          simp only [hvT, not_true_eq_false, false_and, and_false, decide_false,
            Bool.false_eq_true, not_false_eq_true]
        rw [hnil, List.map_nil, List.sum_nil]
      rw [hzero]
      exact Nat.zero_le _
    · omega
  · exact h.dead_weight_le x hx hxT

/-- Removing a zero-capacity terminal leaves every terminal's assigned non-terminal weight
unchanged. -/
private lemma removeTerminal_assignedWeight_eq {I : WeightedInstance} {S : Algorithm.GLWState}
    (h : GLWInv I S) {i : ℕ} (hi : i < S.terminals.length)
    (ht_eq : S.terminals.getD i 0 = S.terminals[i]) (u : ℕ) :
    glwAssignedWeight I (S.removeTerminal i) u = glwAssignedWeight I S u := by
  have ht_orig : S.terminals[i] ∈ I.terminals := h.terminals_sub_orig (List.getElem_mem hi)
  refine glwAssignedWeight_congr fun v _ hvorig => ?_
  have hvt : v ≠ S.terminals[i] := fun heq => hvorig (heq ▸ ht_orig)
  dsimp only [Algorithm.GLWState.removeTerminal]
  rw [ht_eq, h.alive_nodup.mem_erase_iff, getD_set_ne S.part (Ne.symm hvt)]
  simp only [ne_eq, hvt, not_false_eq_true, true_and]

/-- Partition-membership invariants (`part_mem_orig` and `part_dead_term_self`) after removing
terminal `i`. -/
private lemma removeTerminal_part_props {I : WeightedInstance} {S : Algorithm.GLWState}
    (h : GLWInv I S) {i : ℕ} (hi : i < S.terminals.length)
    (ht_eq : S.terminals.getD i 0 = S.terminals[i]) :
    (∀ u < I.n, u ∉ (S.removeTerminal i).alive → (S.removeTerminal i).part.getD u 0 ∈ I.terminals) ∧
      (∀ x ∈ I.terminals, x ∉ (S.removeTerminal i).alive →
        (S.removeTerminal i).part.getD x 0 = x) := by
  set t := S.terminals[i]
  have ht_mem : t ∈ S.terminals := List.getElem_mem hi
  have ht_lt : t < I.n := h.alive_lt t (h.terminals_sub_alive t ht_mem)
  have ht_orig : t ∈ I.terminals := h.terminals_sub_orig ht_mem
  refine ⟨fun u hu hu_dead => ?_, fun x hx hx_dead => ?_⟩
  · dsimp only [Algorithm.GLWState.removeTerminal] at hu_dead ⊢
    rw [ht_eq] at hu_dead ⊢
    by_cases hut : u = t
    · rw [hut, getD_set_self S.part (h.part_len.symm ▸ ht_lt)]; exact ht_orig
    · rw [getD_set_ne S.part (Ne.symm hut)]
      exact h.part_mem_orig u hu (fun hm => hu_dead (h.alive_nodup.mem_erase_iff.mpr ⟨hut, hm⟩))
  · dsimp only [Algorithm.GLWState.removeTerminal] at hx_dead ⊢
    rw [ht_eq] at hx_dead ⊢
    by_cases hxt : x = t
    · rw [hxt, getD_set_self S.part (h.part_len.symm ▸ ht_lt)]
    · rw [getD_set_ne S.part (Ne.symm hxt)]
      exact h.part_dead_term_self x hx
        (fun hm => hx_dead (h.alive_nodup.mem_erase_iff.mpr ⟨hxt, hm⟩))

/-- Remaining live terminals preserve their weight-plus-capacity invariant after removing terminal
`i`. -/
private lemma removeTerminal_live_weight_eq {I : WeightedInstance} {S : Algorithm.GLWState}
    (h : GLWInv I S) {i : ℕ} (hi : i < S.terminals.length)
    (ht_eq : S.terminals.getD i 0 = S.terminals[i])
    (hT_iff : ∀ x, x ∈ S.terminals.eraseIdx i ↔ x ∈ S.terminals ∧ x ≠ S.terminals[i]) :
    ∀ x ∈ (S.removeTerminal i).terminals,
      glwAssignedWeight I (S.removeTerminal i) x +
          (S.removeTerminal i).capacities.getD ((S.removeTerminal i).terminals.idxOf x) 0 =
        I.capacities.getD (I.terminals.idxOf x) 0 := by
  intro x hx
  rw [removeTerminal_assignedWeight_eq h hi ht_eq x]
  obtain ⟨hxT, hxne⟩ := (hT_iff x).mp hx
  have hcap_eq : (S.capacities.eraseIdx i).getD ((S.terminals.eraseIdx i).idxOf x) 0 =
      S.capacities.getD (S.terminals.idxOf x) 0 :=
    capacityOf_eraseIdx h.terminals_nodup h.capacities_len hi (v := ⟨x, h.terminals_lt hxT⟩)
      hxT hxne
  dsimp only [Algorithm.GLWState.removeTerminal]
  rw [hcap_eq]
  exact h.live_weight_eq x hxT

/-- **Zero-capacity terminal removal step** (Algorithm 4, lines 3–8, Lemma 5.1):
preserves `GLWInv I` and strictly decreases `glwMeasure`. -/
theorem removeTerminal_step {I : WeightedInstance} {S : Algorithm.GLWState}
    (hpos : HasPositiveWeights I) (h : GLWInv I S) {i : ℕ}
    (hfind : S.capacities.findIdx? (· = 0) = some i) :
    GLWInv I (S.removeTerminal i) ∧ glwMeasure (S.removeTerminal i) < glwMeasure S := by
  obtain ⟨hiC, hcap0_b, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hfind
  have hi : i < S.terminals.length := h.capacities_len ▸ hiC
  have hcap0 : S.capacities[i]'hiC = 0 := decide_eq_true_iff.mp hcap0_b
  set t := S.terminals[i]
  have ht_eq : S.terminals.getD i 0 = t := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have ht_alive : t ∈ S.alive := h.terminals_sub_alive t (List.getElem_mem hi)
  have hT_iff : ∀ x, x ∈ S.terminals.eraseIdx i ↔ x ∈ S.terminals ∧ x ≠ t :=
    mem_eraseIdx_iff_of_nodup h.terminals_nodup hi
  have hwt_eq := removeTerminal_assignedWeight_eq h hi ht_eq
  obtain ⟨hpm, hpds⟩ := removeTerminal_part_props h hi ht_eq
  have hinv' : GLWInv I (S.removeTerminal i) :=
    { adj_len := by
        dsimp only [Algorithm.GLWState.removeTerminal]; rw [deleteVertex_length, h.adj_len]
      weights_eq := h.weights_eq
      part_len := by
        dsimp only [Algorithm.GLWState.removeTerminal]; rw [List.length_set, h.part_len]
      alive_nodup := h.alive_nodup.erase _
      alive_lt := fun v hv => h.alive_lt v (List.mem_of_mem_erase hv)
      terminals_nodup := h.terminals_nodup.eraseIdx i
      terminals_sub_alive := fun x hx => by
        dsimp only [Algorithm.GLWState.removeTerminal] at hx ⊢
        rw [ht_eq, h.alive_nodup.mem_erase_iff]
        obtain ⟨hxT, hxne⟩ := (hT_iff x).mp hx
        exact ⟨hxne, h.terminals_sub_alive x hxT⟩
      terminals_iff_orig := fun v hv => by
        dsimp only [Algorithm.GLWState.removeTerminal] at hv ⊢
        rw [ht_eq, h.alive_nodup.mem_erase_iff] at hv
        rw [hT_iff v, and_iff_left hv.left]
        exact h.terminals_iff_orig v hv.right
      capacities_len := by
        dsimp only [Algorithm.GLWState.removeTerminal]
        rw [List.length_eraseIdx_of_lt hiC, List.length_eraseIdx_of_lt hi, h.capacities_len]
      isLiveAdj := h.isLiveAdj.deleteVertex _
      isNormalized := h.isNormalized.deleteVertex _ (fun x hx => ((hT_iff x).mp hx).left)
      split_cond := removeTerminal_splitCond h hi hcap0
      edge_lift := removeTerminal_edge_lift h hi ht_eq hT_iff
      part_mem_orig := hpm
      part_dead_term_self := hpds
      part_connected := removeTerminal_part_connected h hi ht_eq
      live_weight_eq := removeTerminal_live_weight_eq h hi ht_eq hT_iff
      dead_weight_le := removeTerminal_dead_weight_le hpos h hi hiC hcap0 hT_iff hwt_eq }
  refine ⟨hinv', ?_⟩
  unfold glwMeasure Algorithm.GLWState.removeTerminal; dsimp only
  rw [ht_eq, List.length_erase_of_mem ht_alive]
  have hpos_len : 0 < S.alive.length := List.length_pos_of_mem ht_alive
  have hle_edges := numEdges_deleteVertex_le S.adj t
  omega

end RemoveTerminalStep

section ContractStep

/-- Helper: transporting `SatisfiesSplitAssignmentCondition` across `contract p t` via Lemma 5.2,
together with `w_p ≤ c_t`. -/
private lemma contract_splitCond {I : WeightedInstance} {S : Algorithm.GLWState} (h : GLWInv I S)
    {p : ℕ} (hleaf : Algorithm.findLeaf S.adj S.terminals S.nonterminals = some p) :
    let t := (S.adj.getD p []).headD 0
    let S' := S.contract p t
    I.weights.getD p 0 ≤ S.capacities.getD (S.terminals.idxOf t) 0 ∧
      SatisfiesSplitAssignmentCondition (liveGraph S'.adj S'.alive)
        (liveTerminalSet S'.adj S'.alive S'.terminals)
        (fun v => capacityOf S'.terminals S'.capacities v.1)
        (fun v => S'.weights.getD v.1 0) := by
  intro t S'
  obtain ⟨_, _, ht_mem⟩ := findLeaf_eq_some_mem hleaf
  obtain ⟨hp_lt, hp_alive, ht_lt, ht_alive, hchoice⟩ :=
    findLeaf_eq_some_liveGraph h.isNormalized h.isLiveAdj
      (fun u hu => h.adj_len.symm ▸ h.alive_lt u hu) hleaf
  let pL : {v : Fin S.adj.length // (v : ℕ) ∈ S.alive} := ⟨⟨p, hp_lt⟩, hp_alive⟩
  let tL : {v : Fin S.adj.length // (v : ℕ) ∈ S.alive} := ⟨⟨t, ht_lt⟩, ht_alive⟩
  have h52 := lemma_5_2 (liveGraph S.adj S.alive) (liveTerminalSet S.adj S.alive S.terminals)
    (fun v => capacityOf S.terminals S.capacities v.1) (fun v => S.weights.getD v.1 0)
    h.split_cond hchoice.isPreTerminal hchoice.adj hchoice.outDegree_eq_one
  refine ⟨h.weights_eq ▸ h52.weight_le_cap, ?_⟩
  let iso := liveGraphContractIso S.adj S.alive h.alive_nodup pL tL
  dsimp only [S', Algorithm.GLWState.contract]
  refine (satisfiesSplitAssignmentCondition_map_iff iso _ _ _).mp ?_
  rw [liveTerminalSet_map_contract S.adj S.alive h.alive_nodup pL tL S.terminals]
  refine satisfiesSplitAssignmentCondition_congr ?_ (fun _ _ => rfl) h52.satisfies_condition
  intro x _
  have hval_eq : ((iso.symm x).val : ℕ) = (x.val.val : ℕ) := rfl
  dsimp only [Function.comp_apply]
  rw [capacityOf_modify h.capacities_len ht_mem (· - S.weights.getD p 0) (iso.symm x).val]
  unfold weightedContractCap capacityOf
  rw [hval_eq]
  by_cases hxt : x.val = ⟨⟨(S.adj.getD p []).headD 0, ht_lt⟩, ht_alive⟩
  · simp only [hxt, ↓reduceIte]
  · have hval : (x.val.val : ℕ) ≠ (S.adj.getD p []).headD 0 := fun heq =>
      hxt (Subtype.ext (Fin.ext heq))
    simp only [hxt, hval, ↓reduceIte]

/-- Helper: `edge_lift` preservation under `S.contract p t`. -/
private lemma contract_edge_lift {I : WeightedInstance} {S : Algorithm.GLWState} (h : GLWInv I S)
    {p t : ℕ} (hp_alive : p ∈ S.alive) (hp_notT : p ∉ S.terminals) (ht_mem : t ∈ S.terminals) :
    ∀ u v, u < I.n → v < I.n → v ∈ (S.contract p t).adj.getD u [] →
      (v ∉ (S.contract p t).terminals → v ∈ I.adj.getD u []) ∧
      (v ∈ (S.contract p t).terminals →
        ∃ w < I.n, w ∈ I.adj.getD u [] ∧
          (w = v ∨ (w ∉ (S.contract p t).alive ∧ (S.contract p t).part.getD w 0 = v))) := by
  have hp_lt : p < I.n := h.alive_lt p hp_alive
  intro u v hu hv huv
  dsimp only [Algorithm.GLWState.contract] at huv ⊢
  rw [contractInto_getD] at huv
  split_ifs at huv with hup
  · exact absurd huv List.not_mem_nil
  · obtain ⟨x, hx_adj, hxv⟩ := List.mem_map.mp (List.mem_eraseDups.mp huv)
    by_cases hxp : x = p
    · subst hxp
      simp only [↓reduceIte] at hxv
      subst hxv
      refine ⟨fun hvnot => absurd ht_mem hvnot, fun _ => ?_⟩
      refine ⟨x, hp_lt, (h.edge_lift u x hu hp_lt hx_adj).left hp_notT, Or.inr ?_⟩
      refine ⟨(h.alive_nodup.mem_erase_iff).not.mpr (fun hc => hc.left rfl), ?_⟩
      exact getD_set_self S.part (h.part_len.symm ▸ hp_lt)
    · simp only [hxp, ↓reduceIte] at hxv
      subst hxv
      have hlift := h.edge_lift u x hu hv hx_adj
      refine ⟨hlift.left, fun hvT => ?_⟩
      obtain ⟨w, hw_lt, hw_adj, hw_case⟩ := hlift.right hvT
      refine ⟨w, hw_lt, hw_adj, ?_⟩
      rcases hw_case with rfl | ⟨hw_dead, hw_part⟩
      · exact Or.inl rfl
      · have hwp : w ≠ p := fun heq => hw_dead (heq ▸ hp_alive)
        refine Or.inr ⟨fun hm => hw_dead (List.mem_of_mem_erase hm), ?_⟩
        rw [getD_set_ne S.part (Ne.symm hwp), hw_part]

/-- Helper: `part_connected` preservation under `S.contract p t`. -/
private lemma contract_part_connected {I : WeightedInstance} {S : Algorithm.GLWState}
    (h : GLWInv I S) {p t : ℕ} (hp_alive : p ∈ S.alive) (hp_notT : p ∉ S.terminals)
    (ht_mem : t ∈ S.terminals) (hpt_adj : t ∈ S.adj.getD p []) :
    ∀ u < I.n, u ∉ (S.contract p t).alive →
      ∃ q : List ℕ, q.Nodup ∧ q.head? = some u ∧
        q.getLast? = some ((S.contract p t).part.getD u 0) ∧
        q.IsChain (fun a b => b ∈ I.adj.getD a []) ∧
        ∀ x ∈ q, x < I.n ∧ (x = (S.contract p t).part.getD u 0 ∨
          (x ∉ (S.contract p t).alive ∧
            (S.contract p t).part.getD x 0 = (S.contract p t).part.getD u 0)) := by
  have hp_lt : p < I.n := h.alive_lt p hp_alive
  intro u hu hu_dead
  dsimp only [Algorithm.GLWState.contract] at hu_dead ⊢
  by_cases hup : u = p
  · subst hup
    have hp_part' : (S.contract u t).part.getD u 0 = t :=
      getD_set_self S.part (h.part_len.symm ▸ hp_lt)
    rw [getD_set_self S.part (h.part_len.symm ▸ hp_lt)]
    exact h.prependPath hp_alive hp_notT ht_mem hpt_adj
      (fun x hx => List.mem_of_mem_erase hx) hu_dead hp_part'
      (fun x _ hx_dead => getD_set_ne S.part (i := u) (v := x)
        (fun heq => hx_dead (heq ▸ hp_alive)))
  · have hu_dead_S : u ∉ S.alive := fun hm =>
      hu_dead (h.alive_nodup.mem_erase_iff.mpr ⟨hup, hm⟩)
    rw [getD_set_ne S.part (Ne.symm hup)]
    obtain ⟨q, hnd, hhead, hlast, hchain, hqmem⟩ := h.part_connected u hu hu_dead_S
    refine ⟨q, hnd, hhead, hlast, hchain, fun x hx => ?_⟩
    obtain ⟨hx_lt, hx_case⟩ := hqmem x hx
    refine ⟨hx_lt, ?_⟩
    rcases hx_case with rfl | ⟨hx_dead, hx_part⟩
    · exact Or.inl rfl
    · have hxp : x ≠ p := fun heq => hx_dead (heq ▸ hp_alive)
      refine Or.inr ⟨fun hm => hx_dead (List.mem_of_mem_erase hm), ?_⟩
      rw [getD_set_ne S.part (Ne.symm hxp), hx_part]

/-- Helper: assigned weight to any terminal `x ≠ t` is unchanged under `S.contract p t`. -/
private lemma contract_assignedWeight_ne {I : WeightedInstance} {S : Algorithm.GLWState}
    (h : GLWInv I S) {p t x : ℕ} (hp_alive : p ∈ S.alive) (hxt : x ≠ t) :
    glwAssignedWeight I (S.contract p t) x = glwAssignedWeight I S x := by
  have hp_lt : p < I.n := h.alive_lt p hp_alive
  refine glwAssignedWeight_congr fun v _ _ => ?_
  dsimp only [Algorithm.GLWState.contract]
  by_cases hvp : v = p
  · subst hvp
    rw [getD_set_self S.part (h.part_len.symm ▸ hp_lt)]
    simp only [hp_alive, not_true_eq_false, false_and, Ne.symm hxt, and_false]
  · rw [h.alive_nodup.mem_erase_iff, getD_set_ne S.part (Ne.symm hvp)]
    simp only [ne_eq, hvp, not_false_eq_true, true_and]

/-- Helper: `live_weight_eq` preservation under `S.contract p t`. -/
private lemma contract_live_weight_eq {I : WeightedInstance} {S : Algorithm.GLWState}
    (h : GLWInv I S) {p t : ℕ} (hp_alive : p ∈ S.alive) (hp_notOrig : p ∉ I.terminals)
    (ht_mem : t ∈ S.terminals)
    (hw_le : S.weights.getD p 0 ≤ S.capacities.getD (S.terminals.idxOf t) 0) :
    ∀ x ∈ (S.contract p t).terminals,
      glwAssignedWeight I (S.contract p t) x +
          (S.contract p t).capacities.getD ((S.contract p t).terminals.idxOf x) 0 =
        I.capacities.getD (I.terminals.idxOf x) 0 := by
  have hp_lt : p < I.n := h.alive_lt p hp_alive
  intro x hx
  have hcap_mod : (S.contract p t).capacities.getD ((S.contract p t).terminals.idxOf x) 0 =
      if x = t then S.capacities.getD (S.terminals.idxOf x) 0 - S.weights.getD p 0
      else S.capacities.getD (S.terminals.idxOf x) 0 :=
    capacityOf_modify h.capacities_len ht_mem (· - S.weights.getD p 0) ⟨x, h.terminals_lt hx⟩
  rw [hcap_mod]
  by_cases hxt : x = t
  · rw [hxt]
    have hwt_add : glwAssignedWeight I (S.contract p t) t =
        glwAssignedWeight I S t + I.weights.getD p 0 := by
      refine glwAssignedWeight_add_one hp_lt hp_notOrig hp_alive
        ((h.alive_nodup.mem_erase_iff).not.mpr (fun hc => hc.left rfl))
        (getD_set_self S.part (h.part_len.symm ▸ hp_lt)) ?_
      intro v _ _ hvp
      dsimp only [Algorithm.GLWState.contract]
      rw [h.alive_nodup.mem_erase_iff, getD_set_ne S.part (Ne.symm hvp)]
      simp only [ne_eq, hvp, not_false_eq_true, true_and]
    have hlive := h.live_weight_eq t ht_mem
    have hw_le' : I.weights.getD p 0 ≤ S.capacities.getD (S.terminals.idxOf t) 0 :=
      h.weights_eq ▸ hw_le
    rw [hwt_add]
    simp only [↓reduceIte, h.weights_eq]
    omega
  · simp only [hxt, ↓reduceIte]
    rw [contract_assignedWeight_ne h hp_alive hxt]
    exact h.live_weight_eq x hx

/-- Partition-membership invariants (`part_mem_orig` and `part_dead_term_self`) after contracting
pre-terminal `p` into terminal `t`. -/
private lemma contract_part_props {I : WeightedInstance} {S : Algorithm.GLWState} (h : GLWInv I S)
    {p t : ℕ} (hp_alive : p ∈ S.alive) (hp_notOrig : p ∉ I.terminals) (ht_mem : t ∈ S.terminals) :
    (∀ u < I.n, u ∉ (S.contract p t).alive → (S.contract p t).part.getD u 0 ∈ I.terminals) ∧
      (∀ x ∈ I.terminals, x ∉ (S.contract p t).alive → (S.contract p t).part.getD x 0 = x) := by
  have hp_lt : p < I.n := h.alive_lt p hp_alive
  have ht_orig : t ∈ I.terminals := h.terminals_sub_orig ht_mem
  refine ⟨fun u hu hu_dead => ?_, fun x hx hx_dead => ?_⟩
  · dsimp only [Algorithm.GLWState.contract] at hu_dead ⊢
    by_cases hup : u = p
    · rw [hup, getD_set_self S.part (h.part_len.symm ▸ hp_lt)]; exact ht_orig
    · rw [getD_set_ne S.part (Ne.symm hup)]
      exact h.part_mem_orig u hu (fun hm => hu_dead (h.alive_nodup.mem_erase_iff.mpr ⟨hup, hm⟩))
  · dsimp only [Algorithm.GLWState.contract] at hx_dead ⊢
    have hxp : x ≠ p := fun heq => hp_notOrig (heq ▸ hx)
    rw [getD_set_ne S.part (Ne.symm hxp)]
    exact h.part_dead_term_self x hx
      (fun hm => hx_dead (h.alive_nodup.mem_erase_iff.mpr ⟨hxp, hm⟩))

/-- **Contraction step** (Algorithm 4, lines 9–14, Lemma 5.2):
contracting a pre-terminal `p` of out-degree one into its unique out-neighbour `t` preserves
`GLWInv I` and strictly decreases `glwMeasure`. -/
theorem contract_step {I : WeightedInstance} {S : Algorithm.GLWState} (h : GLWInv I S)
    {p : ℕ} (hleaf : Algorithm.findLeaf S.adj S.terminals S.nonterminals = some p) :
    let t := (S.adj.getD p []).headD 0
    GLWInv I (S.contract p t) ∧ glwMeasure (S.contract p t) < glwMeasure S := by
  intro t
  obtain ⟨hp_nt, hrow_p, ht_mem⟩ := findLeaf_eq_some_mem hleaf
  have hp_alive : p ∈ S.alive := (List.mem_filter.mp hp_nt).left
  have hp_notT : p ∉ S.terminals := decide_eq_true_iff.mp (List.mem_filter.mp hp_nt).right
  have hp_notOrig : p ∉ I.terminals := fun hm => hp_notT ((h.terminals_iff_orig p hp_alive).mpr hm)
  have ht_alive : t ∈ S.alive := h.terminals_sub_alive t ht_mem
  have hpt_ne : p ≠ t := fun heq => hp_notT (heq ▸ ht_mem)
  have hpt_adj : t ∈ S.adj.getD p [] := by rw [hrow_p]; exact List.mem_singleton_self t
  obtain ⟨hw_le, hsplit'⟩ := contract_splitCond h hleaf
  obtain ⟨hpm, hpds⟩ := contract_part_props h hp_alive hp_notOrig ht_mem
  have hinv' : GLWInv I (S.contract p t) :=
    { adj_len := by dsimp only [Algorithm.GLWState.contract]; rw [contractInto_length, h.adj_len]
      weights_eq := h.weights_eq
      part_len := by dsimp only [Algorithm.GLWState.contract]; rw [List.length_set, h.part_len]
      alive_nodup := h.alive_nodup.erase p
      alive_lt := fun v hv => h.alive_lt v (List.mem_of_mem_erase hv)
      terminals_nodup := h.terminals_nodup
      terminals_sub_alive := fun x hx => by
        dsimp only [Algorithm.GLWState.contract]
        rw [h.alive_nodup.mem_erase_iff]
        exact ⟨fun heq => hp_notT (heq ▸ hx), h.terminals_sub_alive x hx⟩
      terminals_iff_orig := fun v hv => h.terminals_iff_orig v (List.mem_of_mem_erase hv)
      capacities_len := by
        dsimp only [Algorithm.GLWState.contract]; rw [List.length_modify, h.capacities_len]
      isLiveAdj := h.isLiveAdj.contractInto ht_alive hpt_ne
      isNormalized := h.isNormalized.contractInto p ht_mem (h.terminals_lt ht_mem)
      split_cond := hsplit'
      edge_lift := contract_edge_lift h hp_alive hp_notT ht_mem
      part_mem_orig := hpm
      part_dead_term_self := hpds
      part_connected := contract_part_connected h hp_alive hp_notT ht_mem hpt_adj
      live_weight_eq := contract_live_weight_eq h hp_alive hp_notOrig ht_mem (h.weights_eq ▸ hw_le)
      dead_weight_le := fun x hx hx_notT => by
        dsimp only [Algorithm.GLWState.contract] at hx_notT
        have hxt : x ≠ t := fun heq => hx_notT (heq ▸ ht_mem)
        rw [contract_assignedWeight_ne h hp_alive hxt]
        exact h.dead_weight_le x hx hx_notT }
  refine ⟨hinv', ?_⟩
  unfold glwMeasure Algorithm.GLWState.contract; dsimp only
  rw [List.length_erase_of_mem hp_alive]
  have hpos_len : 0 < S.alive.length := List.length_pos_of_mem hp_alive
  have hle_edges := numEdges_contractInto_le S.adj p t
  omega

end ContractStep

end Papers.arxiv_2608_30945

end
