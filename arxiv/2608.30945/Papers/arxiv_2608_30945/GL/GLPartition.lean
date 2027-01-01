/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.GL.State
import Mathlib.Data.Fintype.Fin
import Papers.arxiv_2608_30945.Bridge.Choices
import Papers.arxiv_2608_30945.GL.Cycle
import Papers.arxiv_2608_30945.GL.ShiftAssignment
import Papers.arxiv_2608_30945.Unweighted.Contraction
import Papers.arxiv_2608_30945.Unweighted.Removal

/-!
# Correctness of `GLPartition` (Theorem 6, correctness part)

Proves that `Algorithm.glPartition` (Algorithm 2 of Section 4.1) terminates within its
`|V(G)| + |E(G)|` step budget and returns a valid Győri–Lovász partition whenever the input
satisfies the Flow-Essential Assignment Condition (Theorem 6, second conjunct of
`Theorem6Statement`).

Following the paper's proof of Theorem 6, we proceed by strong induction on
`S.alive.length + Algorithm.numEdges S.adj`:

* `step_removeTerminal`: handles lines 3–8 (removing a zero-capacity terminal) via Lemma 4.2.
* `step_contract`: handles lines 9–15 (contracting an out-degree-one pre-terminal) via Lemma 4.4.
* `step_shift`: handles lines 16–19 (shifting the assignment and deleting a non-critical edge) via
  Lemma 4.5 (`lemma_4_5`).
* `glPartition_run`: strong induction on the step measure establishing `GLRunResult S S_end`.
* `theorem_6_correct`: applies `glPartition_run` to `Algorithm.initialState x` and transfers the
  resulting partition back to `x.graph` through normalization.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

section Helpers

/-- Postcondition of running `GLState.step` to completion from state `S`, reaching an empty
live state `S_end`. -/
structure GLRunResult (S S_end : Algorithm.GLState) : Prop where
  /-- No live vertices remain at the end of the run. -/
  alive_nil : S_end.alive = []
  /-- The output partition list has length `S.adj.length`. -/
  part_length : S_end.part.length = S.adj.length
  /-- Vertices already dead in `S` keep their recorded part entries. -/
  part_dead : ∀ v, v ∉ S.alive → S_end.part.getD v 0 = S.part.getD v 0
  /-- Every live vertex of `S` is placed in the part of a terminal of `S`. -/
  part_live_mem : ∀ v ∈ S.alive, S_end.part.getD v 0 ∈ S.terminals
  /-- Restricted to `S.alive`, `S_end.part` is a valid Győri–Lovász partition of `liveGraph`. -/
  isGLPartition :
    IsGLPartition (liveGraph S.adj S.alive) (liveTerminalSet S.adj S.alive S.terminals)
      (liveCap S) (livePart S S_end.part)

/-- `IsFlowEssentialAssignment` depends on `c` only on `T` and on `σ` only on `V \ T`. -/
private theorem isFlowEssentialAssignment_congr {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {T : Finset V} {c₁ c₂ : V → ℕ} {σ₁ σ₂ : V → V}
    (hc : ∀ t ∈ T, c₁ t = c₂ t) (hσ : ∀ v, v ∉ T → σ₁ v = σ₂ v)
    (h : IsFlowEssentialAssignment G T c₁ σ₁) :
    IsFlowEssentialAssignment G T c₂ σ₂ := by
  refine ⟨fun v hv => hσ v hv ▸ h.left v hv, fun t ht => ?_⟩
  rw [← hc t ht, ← h.right t ht]
  congr 1
  ext v
  simp only [assignedTo, mem_filter, mem_univ, true_and]
  exact and_congr_right fun hv => by rw [hσ v hv]

/-- `IsGLPartition` depends on `c` only on `T` and respects equality of the partition function. -/
private theorem isGLPartition_congr {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {T : Finset V} {c₁ c₂ : V → ℕ} {p₁ p₂ : V → V}
    (hc : ∀ t ∈ T, c₁ t = c₂ t) (hp : ∀ v, p₁ v = p₂ v)
    (h : IsGLPartition G T c₁ p₁) :
    IsGLPartition G T c₂ p₂ := by
  have hp_eq : p₁ = p₂ := funext hp
  subst hp_eq
  exact ⟨h.isConnectedPartition, fun t ht => (h.card_partOf t ht).trans (by rw [hc t ht])⟩

/-- Adding edges preserves `IsGLPartition`. -/
private theorem isGLPartition_mono_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ G₂ : Digraph V} {T : Finset V} {c : V → ℕ} {part : V → V}
    (hsub : ∀ x y, G₁.Adj x y → G₂.Adj x y) (h : IsGLPartition G₁ T c part) :
    IsGLPartition G₂ T c part := by
  refine ⟨⟨h.isConnectedPartition.mem, h.isConnectedPartition.self, fun t ht u hu => ?_⟩,
    h.card_partOf⟩
  obtain ⟨p, ⟨hnd, hhead, hlast, hchain⟩, hpS⟩ := h.isConnectedPartition.connected t ht u hu
  exact ⟨p, ⟨hnd, hhead, hlast, hchain.imp hsub⟩, hpS⟩

/-- Membership in `ts.eraseIdx i` for a duplicate-free list `ts`. -/
private theorem mem_eraseIdx_iff_of_nodup {ts : List ℕ} (hnd : ts.Nodup) {i : ℕ}
    (hi : i < ts.length) (x : ℕ) :
    x ∈ ts.eraseIdx i ↔ x ∈ ts ∧ x ≠ ts[i] := by
  constructor
  · intro hx
    obtain ⟨k, hk, hval⟩ := List.getElem_of_mem hx
    by_cases hki : k < i
    · have hk' : k < ts.length := by omega
      have hget : ts[k]'hk' = x := by rw [← hval, List.getElem_eraseIdx_of_lt hk hki]
      refine ⟨hget ▸ List.getElem_mem hk', fun hEq => ?_⟩
      have hki' : k = i := (List.Nodup.getElem_inj_iff hnd).mp (hget.trans hEq)
      omega
    · have hge : i ≤ k := Nat.le_of_not_lt hki
      have hk' : k + 1 < ts.length := by rw [List.length_eraseIdx_of_lt hi] at hk; omega
      have hget : ts[k + 1]'hk' = x := by rw [← hval, List.getElem_eraseIdx_of_ge hk hge]
      refine ⟨hget ▸ List.getElem_mem hk', fun hEq => ?_⟩
      have hki' : k + 1 = i := (List.Nodup.getElem_inj_iff hnd).mp (hget.trans hEq)
      omega
  · rintro ⟨hx, hne⟩
    obtain ⟨j, hj, hval⟩ := List.getElem_of_mem hx
    have hji : j ≠ i := fun h => hne (hval.symm.trans (by simp only [h]))
    by_cases hlt : j < i
    · have hj' : j < (ts.eraseIdx i).length := by rw [List.length_eraseIdx_of_lt hi]; omega
      rw [← hval, ← List.getElem_eraseIdx_of_lt hj' hlt]
      exact List.getElem_mem hj'
    · have hj' : j - 1 < (ts.eraseIdx i).length := by rw [List.length_eraseIdx_of_lt hi]; omega
      have hget : (ts.eraseIdx i)[j - 1]'hj' = ts[j] := by
        rw [List.getElem_eraseIdx_of_ge hj' (by omega)]
        congr 1; omega
      rw [← hval, ← hget]
      exact List.getElem_mem hj'

/-- `livePart` at a live vertex equals `S_end.part.getD v.1 0` when the stored entry is a live
terminal of `S`. -/
private theorem livePart_val_of_mem_terminals {S : Algorithm.GLState} (hS : GLStateInv S)
    {part : List ℕ} (hmem : ∀ v ∈ S.alive, part.getD v 0 ∈ S.terminals) (v : LiveVert S) :
    ((livePart S part v).1 : ℕ) = part.getD v.1 0 := by
  have hts : part.getD v.1 0 ∈ S.terminals := hmem v.1 v.2
  exact livePart_val (hS.terminals_lt hts) (hS.terminals_sub_alive _ hts)

/-- Postcondition of a single non-terminal step of `GLState.step`: preserves `GLStateInv`,
strictly lowers `alive.length + numEdges adj`, and lifts completed runs back to `S`. -/
private structure GLStepSpec (S S' : Algorithm.GLState) : Prop where
  inv : GLStateInv S'
  measure_lt :
    S'.alive.length + Algorithm.numEdges S'.adj < S.alive.length + Algorithm.numEdges S.adj
  lift : ∀ S_end, GLRunResult S' S_end → GLRunResult S S_end

end Helpers

section StepRemoveTerminal

/-- Preserving the Flow-Essential Assignment Condition when removing a zero-capacity terminal `t`
at index `i` (Lemma 4.2, assignment part). -/
private theorem removeTerminal_isFlowEssential {S : Algorithm.GLState} (hS : GLStateInv S) {i : ℕ}
    (hi_ts : i < S.terminals.length) (ht_eq : S.terminals.getD i 0 = S.terminals[i]'hi_ts)
    (ht_ts : S.terminals.getD i 0 ∈ S.terminals) (ht_alive : S.terminals.getD i 0 ∈ S.alive)
    (ht_lt : S.terminals.getD i 0 < S.adj.length)
    (hcap_tL : liveCap S ⟨⟨S.terminals.getD i 0, ht_lt⟩, ht_alive⟩ = 0)
    (hts'_iff : ∀ x, x ∈ S.terminals.eraseIdx i ↔ x ∈ S.terminals ∧ x ≠ S.terminals.getD i 0) :
    let S' := S.removeTerminal i
    IsFlowEssentialAssignment (liveGraph S'.adj S'.alive)
      (liveTerminalSet S'.adj S'.alive S'.terminals) (liveCap S') (liveAssign S') := by
  intro S'
  set t := S.terminals.getD i 0
  let tL : LiveVert S := ⟨⟨t, ht_lt⟩, ht_alive⟩
  have hlen_adj : S'.adj.length = S.adj.length := deleteVertex_length S.adj t
  let e := liveGraphDeleteVertexIso S.adj S.alive hS.alive_nodup tL
  have hTmap := liveTerminalSet_map_deleteVertex S.adj S.alive hS.alive_nodup tL
    S.terminals (S.terminals.eraseIdx i) hts'_iff
  refine (isFlowEssentialAssignment_map_iff e (liveTerminalSet S'.adj S'.alive S'.terminals)
    (liveCap S') (liveAssign S')).mp ?_
  rw [show (liveTerminalSet S'.adj S'.alive S'.terminals).map e.toEquiv.toEmbedding =
      (liveTerminalSet S.adj S.alive S.terminals).subtype (· ≠ tL) from hTmap]
  refine isFlowEssentialAssignment_congr
    (c₁ := fun x => liveCap S x.val) (σ₁ := deleteVertexAssignment (liveAssign S) tL) ?_ ?_
    (lemma_4_2_assignment hS.isFlowEssential (mem_filter.mpr ⟨mem_univ _, ht_ts⟩) hcap_tL)
  · intro x hx
    have hx_ts : (x.val.val : ℕ) ∈ S.terminals := (mem_filter.mp (mem_subtype.mp hx)).right
    have hx_ne : (x.val.val : ℕ) ≠ S.terminals[i]'hi_ts := fun hEq =>
      x.property (Subtype.ext (Fin.ext (hEq.trans ht_eq.symm)))
    exact (capacityOf_eraseIdx hS.terminals_nodup hS.capacities_length hi_ts hx_ts hx_ne).symm
  · intro x hx
    have hx_notT : x.val ∉ liveTerminalSet S.adj S.alive S.terminals := fun h =>
      hx (mem_subtype.mpr h)
    have hx_not_ts : (x.val.val : ℕ) ∉ S.terminals := by
      simpa only [liveTerminalSet, mem_filter, mem_univ, true_and] using hx_notT
    have ⟨ha_lt, ha_alive, _, ha_val⟩ := liveAssignOf_mem_terminals hS.isFlowEssential hx_not_ts
    have ha_ne_tL : liveAssign S x.val ≠ tL := fun hEq => by
      have hpos :
          0 < (assignedTo (liveTerminalSet S.adj S.alive S.terminals) (liveAssign S) tL).card :=
        Finset.card_pos.mpr ⟨x.val, mem_filter.mpr ⟨mem_univ _, hx_notT, hEq⟩⟩
      rw [hS.isFlowEssential.right tL (mem_filter.mpr ⟨mem_univ _, ht_ts⟩), hcap_tL] at hpos
      omega
    have ha_ne_t : S.assignment.getD x.val.val 0 ≠ t := fun hEq =>
      ha_ne_tL (Subtype.ext (Fin.ext (ha_val.trans hEq)))
    have hval' := liveAssignOf_val (S := S') (σ := S'.assignment) (v := e.symm x)
      (Nat.lt_of_lt_of_eq ha_lt hlen_adj.symm) ((List.mem_erase_of_ne ha_ne_t).mpr ha_alive)
    rw [deleteVertexAssignment, dite_eq_left_of_eq_true (eq_true ha_ne_tL)]
    apply Subtype.ext; apply Subtype.ext; apply Fin.ext
    exact ha_val.trans hval'.symm

/-- Lifting a completed run on `S.removeTerminal i` back to `S` (Lemma 4.2, partition part). -/
private theorem removeTerminal_lift {S S_end : Algorithm.GLState} (hS : GLStateInv S) {i : ℕ}
    (hinv' : GLStateInv (S.removeTerminal i))
    (hi_ts : i < S.terminals.length) (ht_eq : S.terminals.getD i 0 = S.terminals[i]'hi_ts)
    (ht_ts : S.terminals.getD i 0 ∈ S.terminals) (ht_alive : S.terminals.getD i 0 ∈ S.alive)
    (ht_lt : S.terminals.getD i 0 < S.adj.length)
    (hcap_tL : liveCap S ⟨⟨S.terminals.getD i 0, ht_lt⟩, ht_alive⟩ = 0)
    (hts'_iff : ∀ x, x ∈ S.terminals.eraseIdx i ↔ x ∈ S.terminals ∧ x ≠ S.terminals.getD i 0)
    (hres' : GLRunResult (S.removeTerminal i) S_end) :
    GLRunResult S S_end := by
  set S' := S.removeTerminal i; set t := S.terminals.getD i 0
  let tL : LiveVert S := ⟨⟨t, ht_lt⟩, ht_alive⟩
  let e := liveGraphDeleteVertexIso S.adj S.alive hS.alive_nodup tL
  have hlen_adj : S'.adj.length = S.adj.length := deleteVertex_length S.adj t
  have hTmap := liveTerminalSet_map_deleteVertex S.adj S.alive hS.alive_nodup tL
    S.terminals (S.terminals.eraseIdx i) hts'_iff
  have hpart_t : S_end.part.getD t 0 = t := by
    rw [hres'.part_dead t fun hm => (hS.alive_nodup.mem_erase_iff.mp hm).left rfl]
    exact getD_set_self S.part (hS.part_length.symm ▸ ht_lt)
  have hpart_live : ∀ v ∈ S.alive, S_end.part.getD v 0 ∈ S.terminals := fun v hv => by
    by_cases hvt : v = t
    · rw [hvt, hpart_t]; exact ht_ts
    · exact ((hts'_iff _).mp (hres'.part_live_mem v ((List.mem_erase_of_ne hvt).mpr hv))).left
  have hpart_mapped : IsGLPartition (deleteVertex (liveGraph S.adj S.alive) tL)
      ((liveTerminalSet S.adj S.alive S.terminals).subtype (· ≠ tL))
      (fun x => liveCap S x.val) (fun x => e (livePart S' S_end.part (e.symm x))) := by
    have h1 := (isGLPartition_map_iff e (liveTerminalSet S'.adj S'.alive S'.terminals)
      (liveCap S') (livePart S' S_end.part)).mpr hres'.isGLPartition
    dsimp only [S', Algorithm.GLState.removeTerminal] at h1; rw [hTmap] at h1
    refine isGLPartition_congr (fun x hx => capacityOf_eraseIdx hS.terminals_nodup
      hS.capacities_length hi_ts (mem_filter.mp (mem_subtype.mp hx)).right fun hEq =>
        x.property (Subtype.ext (Fin.ext (hEq.trans ht_eq.symm)))) (fun _ => rfl) h1
  have hgl := lemma_4_2_partition (mem_filter.mpr ⟨mem_univ tL, ht_ts⟩) hcap_tL hpart_mapped
  refine ⟨hres'.alive_nil, hlen_adj ▸ hres'.part_length, fun v hv => ?_, hpart_live,
    isGLPartition_congr (fun _ _ => rfl) (fun v => ?_) hgl⟩
  · rw [hres'.part_dead v fun hm => hv (List.mem_of_mem_erase hm)]
    exact getD_set_ne S.part fun hEq => hv (hEq.symm ▸ ht_alive)
  · apply Subtype.ext; apply Fin.ext
    rw [livePart_val_of_mem_terminals hS hpart_live v]
    by_cases hvt : v = tL
    · rw [hvt, extendPartitionBySingleton, dite_eq_left_of_eq_true (eq_true rfl)]
      exact hpart_t.symm
    · rw [extendPartitionBySingleton, dite_eq_right_of_eq_false (eq_false hvt)]
      exact livePart_val_of_mem_terminals hinv' hres'.part_live_mem (e.symm ⟨v, hvt⟩)

/-- Removing a zero-capacity terminal (lines 3–8) preserves `GLStateInv`, strictly lowers the
measure, and lifts any completed run on `S.removeTerminal i` back to `S` (Lemma 4.2). -/
private theorem step_removeTerminal {S : Algorithm.GLState} (hS : GLStateInv S) {i : ℕ}
    (hfind : S.capacities.findIdx? (· = 0) = some i) :
    GLStepSpec S (S.removeTerminal i) := by
  set S' := S.removeTerminal i
  obtain ⟨hi_cap, hcap_dec, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hfind
  have hi_ts : i < S.terminals.length := hS.capacities_length ▸ hi_cap
  have hcap_zero : S.capacities[i]'hi_cap = 0 := decide_eq_true_iff.mp hcap_dec
  set t := S.terminals.getD i 0
  have ht_eq : t = S.terminals[i]'hi_ts := by
    simp only [t, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_ts, Option.getD_some]
  have ht_ts : t ∈ S.terminals := ht_eq ▸ List.getElem_mem hi_ts
  have ht_alive : t ∈ S.alive := hS.terminals_sub_alive t ht_ts
  have ht_lt : t < S.adj.length := hS.alive_lt t ht_alive
  let tL : LiveVert S := ⟨⟨t, ht_lt⟩, ht_alive⟩
  have hcap_tL : liveCap S tL = 0 := by
    have h1 := capacityOf_getElem (n := S.adj.length) hS.terminals_nodup hS.capacities_length hi_ts
      (ht_eq ▸ ht_lt)
    rw [show (⟨S.terminals[i]'hi_ts, ht_eq ▸ ht_lt⟩ : Fin S.adj.length) = tL.val from
      Fin.ext ht_eq.symm] at h1
    exact h1.trans hcap_zero
  have hts'_iff : ∀ x, x ∈ S.terminals.eraseIdx i ↔ x ∈ S.terminals ∧ x ≠ t := fun x =>
    ht_eq ▸ mem_eraseIdx_iff_of_nodup hS.terminals_nodup hi_ts x
  have hlen_adj : S'.adj.length = S.adj.length := deleteVertex_length S.adj t
  have hinv' : GLStateInv S' :=
    ⟨hS.isNormalized.deleteVertex t fun x hx => ((hts'_iff x).mp hx).left,
      hS.isLiveAdj.deleteVertex t, hS.alive_nodup.erase t,
      fun v hv => hlen_adj.symm ▸ hS.alive_lt v (List.mem_of_mem_erase hv),
      hS.terminals_nodup.eraseIdx i,
      fun x hx => (List.mem_erase_of_ne ((hts'_iff x).mp hx).right).mpr
        (hS.terminals_sub_alive x ((hts'_iff x).mp hx).left),
      by simp only [S', Algorithm.GLState.removeTerminal, List.length_eraseIdx_of_lt hi_cap,
          List.length_eraseIdx_of_lt hi_ts, hS.capacities_length],
      by rw [hlen_adj]; exact hS.assignment_length,
      by simp only [S', Algorithm.GLState.removeTerminal, List.length_set, hS.part_length,
          deleteVertex_length],
      removeTerminal_isFlowEssential hS hi_ts ht_eq ht_ts ht_alive ht_lt hcap_tL hts'_iff⟩
  have hmeas : S'.alive.length + Algorithm.numEdges S'.adj <
      S.alive.length + Algorithm.numEdges S.adj := by
    have h1 : S'.alive.length = S.alive.length - 1 := List.length_erase_of_mem ht_alive
    have h2 : 0 < S.alive.length := List.length_pos_of_mem ht_alive
    have h3 : Algorithm.numEdges S'.adj ≤ Algorithm.numEdges S.adj :=
      numEdges_deleteVertex_le S.adj t
    omega
  exact ⟨hinv', hmeas, fun _ hres' =>
    removeTerminal_lift hS hinv' hi_ts ht_eq ht_ts ht_alive ht_lt hcap_tL hts'_iff hres'⟩

end StepRemoveTerminal

section StepContract

/-- Transporting `liveCap` across `liveGraphContractIso` matches `contractCap`. -/
private theorem contract_cap_agree {S : Algorithm.GLState} (hS : GLStateInv S)
    {v t : ℕ} {hv_lt : v < S.adj.length} {hv_alive : v ∈ S.alive}
    {ht_lt : t < S.adj.length} {ht_alive : t ∈ S.alive} (ht_ts : t ∈ S.terminals)
    (x : {y : LiveVert S // y ≠ ⟨⟨v, hv_lt⟩, hv_alive⟩}) :
    let vL : LiveVert S := ⟨⟨v, hv_lt⟩, hv_alive⟩
    let tL : LiveVert S := ⟨⟨t, ht_lt⟩, ht_alive⟩
    let e := liveGraphContractIso S.adj S.alive hS.alive_nodup vL tL
    (liveCap (S.contract v t) ∘ e.symm) x = contractCap (liveCap S) vL tL x := by
  intro vL tL e
  simp only [Function.comp_apply, liveCap, Algorithm.GLState.contract, contractCap]
  rw [capacityOf_modify hS.capacities_length ht_ts (· - 1)]
  have heval : (((e.symm x).val : Fin _) : ℕ) = (x.val.val : ℕ) := rfl
  have hcap_eq : capacityOf S.terminals S.capacities (e.symm x).val =
      capacityOf S.terminals S.capacities x.val.val := by
    unfold capacityOf; rw [heval]
  rw [heval, hcap_eq]
  by_cases hxt : x.val = tL
  · have hval : (x.val.val : ℕ) = t := congrArg (fun z => (z.val : ℕ)) hxt
    rw [ite_eq_left_of_eq_true _ _ (eq_true hval), ite_eq_left_of_eq_true _ _ (eq_true hxt), hxt]
  · have hval : (x.val.val : ℕ) ≠ t := fun h => hxt (Subtype.ext (Fin.ext h))
    rw [ite_eq_right_of_eq_false _ _ (eq_false hval),
      ite_eq_right_of_eq_false _ _ (eq_false hxt)]

/-- Preserving the Flow-Essential Assignment Condition under contracting a pre-terminal `v` of
out-degree one into `t` (Lemma 4.4, assignment part). -/
private theorem contract_isFlowEssential {S : Algorithm.GLState} (hS : GLStateInv S)
    {v t : ℕ} {hv_lt : v < S.adj.length} {hv_alive : v ∈ S.alive}
    {ht_lt : t < S.adj.length} {ht_alive : t ∈ S.alive}
    (ht_ts : t ∈ S.terminals) (hv_not_ts : v ∉ S.terminals)
    (h44_assign : IsFlowEssentialAssignment
      (contract (liveGraph S.adj S.alive) ⟨⟨v, hv_lt⟩, hv_alive⟩ ⟨⟨t, ht_lt⟩, ht_alive⟩)
      ((liveTerminalSet S.adj S.alive S.terminals).subtype (· ≠ ⟨⟨v, hv_lt⟩, hv_alive⟩))
      (contractCap (liveCap S) ⟨⟨v, hv_lt⟩, hv_alive⟩ ⟨⟨t, ht_lt⟩, ht_alive⟩)
      (restrictAssignment (liveAssign S) ⟨⟨v, hv_lt⟩, hv_alive⟩)) :
    let S' := S.contract v t
    IsFlowEssentialAssignment (liveGraph S'.adj S'.alive)
      (liveTerminalSet S'.adj S'.alive S'.terminals) (liveCap S') (liveAssign S') := by
  intro S'
  let vL : LiveVert S := ⟨⟨v, hv_lt⟩, hv_alive⟩
  let tL : LiveVert S := ⟨⟨t, ht_lt⟩, ht_alive⟩
  have hlen_adj : S'.adj.length = S.adj.length := contractInto_length S.adj v t
  let e := liveGraphContractIso S.adj S.alive hS.alive_nodup vL tL
  have hTmap := liveTerminalSet_map_contract S.adj S.alive hS.alive_nodup vL tL S.terminals
  refine (isFlowEssentialAssignment_map_iff e (liveTerminalSet S'.adj S'.alive S'.terminals)
    (liveCap S') (liveAssign S')).mp ?_
  rw [show (liveTerminalSet S'.adj S'.alive S'.terminals).map e.toEquiv.toEmbedding =
      (liveTerminalSet S.adj S.alive S.terminals).subtype (· ≠ vL) from hTmap]
  refine isFlowEssentialAssignment_congr
    (c₁ := contractCap (liveCap S) vL tL) (σ₁ := restrictAssignment (liveAssign S) vL)
    (fun x _ => (contract_cap_agree hS ht_ts x).symm) ?_ h44_assign
  intro x hx
  have hx_notT : x.val ∉ liveTerminalSet S.adj S.alive S.terminals := fun h =>
    hx (mem_subtype.mpr h)
  have hx_not_ts : (x.val.val : ℕ) ∉ S.terminals := by
    simpa only [liveTerminalSet, mem_filter, mem_univ, true_and] using hx_notT
  have ⟨ha_lt, ha_alive, ha_ts, ha_val⟩ := liveAssignOf_mem_terminals hS.isFlowEssential hx_not_ts
  have ha_ne_v : S.assignment.getD x.val.val 0 ≠ v := fun hEq => hv_not_ts (hEq ▸ ha_ts)
  have ha_ne_vL : liveAssign S x.val ≠ vL := fun hEq =>
    ha_ne_v (ha_val.symm.trans (congrArg (fun z => (z.val : ℕ)) hEq))
  have hval' := liveAssignOf_val (S := S') (σ := S'.assignment) (v := e.symm x)
    (Nat.lt_of_lt_of_eq ha_lt hlen_adj.symm) ((List.mem_erase_of_ne ha_ne_v).mpr ha_alive)
  rw [restrictAssignment, dite_eq_left_of_eq_true (eq_true ha_ne_vL)]
  apply Subtype.ext; apply Subtype.ext; apply Fin.ext
  exact ha_val.trans hval'.symm

/-- Lifting a completed run on `S.contract v t` back to `S` (Lemma 4.4, partition part). -/
private theorem contract_lift {S S_end : Algorithm.GLState} (hS : GLStateInv S)
    {v t : ℕ} {hv_lt : v < S.adj.length} {hv_alive : v ∈ S.alive}
    {ht_lt : t < S.adj.length} {ht_alive : t ∈ S.alive}
    (ht_ts : t ∈ S.terminals) (hinv' : GLStateInv (S.contract v t))
    (h44_part : ∀ part',
      IsGLPartition
        (contract (liveGraph S.adj S.alive) ⟨⟨v, hv_lt⟩, hv_alive⟩ ⟨⟨t, ht_lt⟩, ht_alive⟩)
        ((liveTerminalSet S.adj S.alive S.terminals).subtype (· ≠ ⟨⟨v, hv_lt⟩, hv_alive⟩))
        (contractCap (liveCap S) ⟨⟨v, hv_lt⟩, hv_alive⟩ ⟨⟨t, ht_lt⟩, ht_alive⟩) part' →
      IsGLPartition (liveGraph S.adj S.alive) (liveTerminalSet S.adj S.alive S.terminals)
        (liveCap S) (extendPartition ⟨⟨v, hv_lt⟩, hv_alive⟩ ⟨⟨t, ht_lt⟩, ht_alive⟩ part'))
    (hres' : GLRunResult (S.contract v t) S_end) :
    GLRunResult S S_end := by
  set S' := S.contract v t
  let vL : LiveVert S := ⟨⟨v, hv_lt⟩, hv_alive⟩; let tL : LiveVert S := ⟨⟨t, ht_lt⟩, ht_alive⟩
  let e := liveGraphContractIso S.adj S.alive hS.alive_nodup vL tL
  have hlen_adj : S'.adj.length = S.adj.length := contractInto_length S.adj v t
  have hTmap := liveTerminalSet_map_contract S.adj S.alive hS.alive_nodup vL tL S.terminals
  have hpart_v : S_end.part.getD v 0 = t := by
    rw [hres'.part_dead v fun hm => (hS.alive_nodup.mem_erase_iff.mp hm).left rfl]
    exact getD_set_self S.part (hS.part_length.symm ▸ hv_lt)
  have hpart_live : ∀ u ∈ S.alive, S_end.part.getD u 0 ∈ S.terminals := fun u hu => by
    by_cases huv : u = v
    · rw [huv, hpart_v]; exact ht_ts
    · exact hres'.part_live_mem u ((List.mem_erase_of_ne huv).mpr hu)
  have hpart_mapped : IsGLPartition (contract (liveGraph S.adj S.alive) vL tL)
      ((liveTerminalSet S.adj S.alive S.terminals).subtype (· ≠ vL))
      (contractCap (liveCap S) vL tL) (fun x => e (livePart S' S_end.part (e.symm x))) := by
    have h1 := (isGLPartition_map_iff e (liveTerminalSet S'.adj S'.alive S'.terminals)
      (liveCap S') (livePart S' S_end.part)).mpr hres'.isGLPartition
    dsimp only [S', Algorithm.GLState.contract] at h1; rw [hTmap] at h1
    exact isGLPartition_congr (fun x _ => contract_cap_agree hS ht_ts x) (fun _ => rfl) h1
  refine ⟨hres'.alive_nil, hlen_adj ▸ hres'.part_length, fun u hu => ?_, hpart_live,
    isGLPartition_congr (fun _ _ => rfl) (fun u => ?_) (h44_part _ hpart_mapped)⟩
  · rw [hres'.part_dead u fun hm => hu (List.mem_of_mem_erase hm)]
    exact getD_set_ne S.part fun hEq => hu (hEq.symm ▸ hv_alive)
  · apply Subtype.ext; apply Fin.ext
    rw [livePart_val_of_mem_terminals hS hpart_live u]
    by_cases huv : u = vL
    · rw [huv, extendPartition, dite_eq_left_of_eq_true (eq_true rfl)]
      exact hpart_v.symm
    · rw [extendPartition, dite_eq_right_of_eq_false (eq_false huv)]
      exact livePart_val_of_mem_terminals hinv' hres'.part_live_mem (e.symm ⟨u, huv⟩)

/-- Contracting a pre-terminal `v` of out-degree one into `t` (lines 9–15) preserves `GLStateInv`,
strictly lowers the measure, and lifts any completed run on `S.contract v t` back to `S`
(Lemma 4.4). -/
private theorem step_contract {S : Algorithm.GLState} (hS : GLStateInv S) {v : ℕ}
    (hfind : Algorithm.findLeaf S.adj S.terminals S.nonterminals = some v) :
    GLStepSpec S (S.contract v ((S.adj.getD v []).headD 0)) := by
  set t := (S.adj.getD v []).headD 0
  set S' := S.contract v t
  obtain ⟨hv_lt, hv_alive, ht_lt, ht_alive, hleaf⟩ :=
    findLeaf_eq_some_liveGraph hS.isNormalized hS.isLiveAdj hS.alive_lt hfind
  have ht_ts : t ∈ S.terminals := (mem_filter.mp hleaf.target_mem).right
  have hv_not_ts : v ∉ S.terminals := by
    simpa only [liveTerminalSet, mem_filter, mem_univ, true_and] using hleaf.isPreTerminal.left
  have hvt_ne : v ≠ t := fun hEq => hv_not_ts (hEq ▸ ht_ts)
  have hlen_adj : S'.adj.length = S.adj.length := contractInto_length S.adj v t
  obtain ⟨h44_assign, h44_part⟩ := lemma_4_4 (liveGraph S.adj S.alive)
    (liveTerminalSet S.adj S.alive S.terminals) (liveCap S) (liveAssign S)
    hS.isFlowEssential hleaf.isPreTerminal hleaf.adj hleaf.outDegree_eq_one
  have hinv' : GLStateInv S' :=
    ⟨hS.isNormalized.contractInto v ht_ts ht_lt,
      hS.isLiveAdj.contractInto ht_alive hvt_ne,
      hS.alive_nodup.erase v,
      fun u hu => hlen_adj.symm ▸ hS.alive_lt u (List.mem_of_mem_erase hu),
      hS.terminals_nodup,
      fun u hu => (List.mem_erase_of_ne (fun (h : u = v) => hv_not_ts (h ▸ hu))).mpr
        (hS.terminals_sub_alive u hu),
      by simp only [S', Algorithm.GLState.contract, List.length_modify, hS.capacities_length],
      by rw [hlen_adj]; exact hS.assignment_length,
      by simp only [S', Algorithm.GLState.contract, List.length_set, hS.part_length,
          contractInto_length],
      contract_isFlowEssential hS ht_ts hv_not_ts h44_assign⟩
  have hmeas : S'.alive.length + Algorithm.numEdges S'.adj <
      S.alive.length + Algorithm.numEdges S.adj := by
    have h1 : S'.alive.length = S.alive.length - 1 := List.length_erase_of_mem hv_alive
    have h2 : 0 < S.alive.length := List.length_pos_of_mem hv_alive
    have h3 : Algorithm.numEdges S'.adj ≤ Algorithm.numEdges S.adj :=
      numEdges_contractInto_le S.adj v t
    omega
  exact ⟨hinv', hmeas, fun _ hres' => contract_lift hS ht_ts hinv' h44_part hres'⟩

end StepContract

section StepShift

/-- Deleting a non-critical edge `(e_arc.1, e_arc.2)` under the shifted assignment `σ'` preserves
`IsFlowEssentialAssignment` on the updated live graph. -/
private theorem shift_isFlowEssential {S : Algorithm.GLState} {σ' : List ℕ} {e_arc : ℕ × ℕ}
    (hspec : ShiftAssignmentSpec S σ' e_arc) :
    let S' : Algorithm.GLState :=
      { S with assignment := σ', adj := Algorithm.deleteArc S.adj e_arc.1 e_arc.2 }
    IsFlowEssentialAssignment (liveGraph S'.adj S'.alive)
      (liveTerminalSet S'.adj S'.alive S'.terminals) (liveCap S') (liveAssign S') := by
  intro S'
  have hlen_adj : S'.adj.length = S.adj.length := deleteArc_length S.adj e_arc.1 e_arc.2
  let aL : LiveVert S := ⟨⟨e_arc.1, hspec.fst_lt⟩, hspec.fst_live⟩
  let bL : LiveVert S := ⟨⟨e_arc.2, hspec.snd_lt⟩, hspec.snd_live⟩
  let iso := liveGraphDeleteArcIso S.adj S.alive aL bL
  have hTmap := liveTerminalSet_map_deleteArc S.adj S.alive aL bL S.terminals
  have hfe_del : IsFlowEssentialAssignment (deleteEdge (liveGraph S.adj S.alive) aL bL)
      (liveTerminalSet S.adj S.alive S.terminals) (liveCap S) (liveAssignOf S σ') := by
    refine ⟨fun v hv => ?_, hspec.isFlowEssential.right⟩
    by_contra hnot
    exact hspec.non_critical v hv ⟨hspec.isFlowEssential.left v hv, hnot⟩
  refine (isFlowEssentialAssignment_map_iff iso (liveTerminalSet S'.adj S'.alive S'.terminals)
    (liveCap S') (liveAssign S')).mp ?_
  rw [show (liveTerminalSet S'.adj S'.alive S'.terminals).map iso.toEquiv.toEmbedding =
      liveTerminalSet S.adj S.alive S.terminals from hTmap]
  refine isFlowEssentialAssignment_congr (c₁ := liveCap S) (σ₁ := liveAssignOf S σ')
    (fun _ _ => rfl) (fun v _ => ?_) hfe_del
  apply Subtype.ext; apply Fin.ext
  simp only [liveAssign, liveAssignOf, iso, liveGraphDeleteArcIso, S',
    RelIso.coe_fn_mk, Equiv.coe_fn_mk, RelIso.coe_fn_symm_mk, Equiv.coe_fn_symm_mk,
    Fin.val_cast, hlen_adj]
  split_ifs <;> rfl

/-- Lifting a completed run after deleting an edge `(e_arc.1, e_arc.2)` back to `S` by
monotonicity of `IsGLPartition` under adding edges. -/
private theorem shift_lift {S S_end : Algorithm.GLState} {σ' : List ℕ} {e_arc : ℕ × ℕ}
    (hspec : ShiftAssignmentSpec S σ' e_arc)
    (hres' : GLRunResult
      { S with assignment := σ', adj := Algorithm.deleteArc S.adj e_arc.1 e_arc.2 } S_end) :
    GLRunResult S S_end := by
  let S' : Algorithm.GLState :=
    { S with assignment := σ', adj := Algorithm.deleteArc S.adj e_arc.1 e_arc.2 }
  have hlen_adj : S'.adj.length = S.adj.length := deleteArc_length S.adj e_arc.1 e_arc.2
  let aL : LiveVert S := ⟨⟨e_arc.1, hspec.fst_lt⟩, hspec.fst_live⟩
  let bL : LiveVert S := ⟨⟨e_arc.2, hspec.snd_lt⟩, hspec.snd_live⟩
  let iso := liveGraphDeleteArcIso S.adj S.alive aL bL
  have hTmap := liveTerminalSet_map_deleteArc S.adj S.alive aL bL S.terminals
  have hpart_del : IsGLPartition (deleteEdge (liveGraph S.adj S.alive) aL bL)
      (liveTerminalSet S.adj S.alive S.terminals) (liveCap S) (livePart S S_end.part) := by
    have h1 := (isGLPartition_map_iff iso (liveTerminalSet S'.adj S'.alive S'.terminals)
      (liveCap S') (livePart S' S_end.part)).mpr hres'.isGLPartition
    dsimp only [S'] at h1
    rw [hTmap] at h1
    refine isGLPartition_congr (fun _ _ => rfl) (fun v => ?_) h1
    apply Subtype.ext; apply Fin.ext
    simp only [livePart, iso, liveGraphDeleteArcIso, S',
      RelIso.coe_fn_mk, Equiv.coe_fn_mk, RelIso.coe_fn_symm_mk, Equiv.coe_fn_symm_mk,
      Fin.val_cast, hlen_adj]
    split_ifs <;> rfl
  exact ⟨hres'.alive_nil, hlen_adj ▸ hres'.part_length, hres'.part_dead, hres'.part_live_mem,
    isGLPartition_mono_adj (G₁ := deleteEdge (liveGraph S.adj S.alive) aL bL)
      (fun _ _ h => h.left) hpart_del⟩

/-- Shifting the assignment and deleting the returned non-critical edge (lines 16–19) preserves
`GLStateInv`, strictly lowers the measure, and lifts any completed run back to `S` (Lemma 4.5). -/
private theorem step_shift {S : Algorithm.GLState} (hS : GLStateInv S)
    (halive : S.alive ≠ [])
    (hcap : S.capacities.findIdx? (· = 0) = none)
    (hleaf : Algorithm.findLeaf S.adj S.terminals S.nonterminals = none) :
    ∃ S', S.step = some S' ∧ GLStepSpec S S' := by
  obtain ⟨σ', e_arc, hsh, hspec⟩ := lemma_4_5 hS halive hcap hleaf
  let S' : Algorithm.GLState :=
    { S with assignment := σ', adj := Algorithm.deleteArc S.adj e_arc.1 e_arc.2 }
  have hstep : S.step = some S' := by
    simp only [Algorithm.GLState.step, halive, ↓reduceIte, hcap, hleaf, hsh, Option.map_some, S']
  have hlen_adj : S'.adj.length = S.adj.length := deleteArc_length S.adj e_arc.1 e_arc.2
  have hinv' : GLStateInv S' :=
    ⟨hS.isNormalized.deleteArc e_arc.1 e_arc.2, hS.isLiveAdj.deleteArc e_arc.1 e_arc.2,
      hS.alive_nodup, fun u hu => hlen_adj.symm ▸ hS.alive_lt u hu,
      hS.terminals_nodup, hS.terminals_sub_alive, hS.capacities_length,
      hlen_adj.symm ▸ hspec.assignment_length, hlen_adj.symm ▸ hS.part_length,
      shift_isFlowEssential hspec⟩
  have hmeas : S'.alive.length + Algorithm.numEdges S'.adj <
      S.alive.length + Algorithm.numEdges S.adj :=
    Nat.add_lt_add_left (numEdges_deleteArc_lt hspec.fst_lt hspec.is_edge) S.alive.length
  exact ⟨S', hstep, hinv', hmeas, fun _ hres' => shift_lift hspec hres'⟩

end StepShift

section RunAndTheorem6

/-- Once `S.alive = []`, `GLState.step` fixes `some S` for any number of remaining iterations. -/
private theorem iterate_bindStep_nil {S : Algorithm.GLState} (h : S.alive = []) :
    ∀ b, (fun s : Option Algorithm.GLState => s.bind Algorithm.GLState.step)^[b] (some S) = some S
  | 0 => rfl
  | b + 1 => by
    rw [Function.iterate_succ_apply]
    have h1 : (some S).bind Algorithm.GLState.step = some S := by
      simp only [Option.bind_some, Algorithm.GLState.step, h, ↓reduceIte]
    rw [h1]
    exact iterate_bindStep_nil h b

/-- Combining the three branches of `GLState.step` on a nonempty valid state into a single step
specification. -/
private theorem glPartition_step {S : Algorithm.GLState} (hS : GLStateInv S)
    (halive : S.alive ≠ []) :
    ∃ S', (some S).bind Algorithm.GLState.step = some S' ∧ GLStepSpec S S' := by
  cases hcap : S.capacities.findIdx? (· = 0) with
  | some i =>
    refine ⟨S.removeTerminal i, ?_, step_removeTerminal hS hcap⟩
    simp only [Option.bind_some, Algorithm.GLState.step, halive, ↓reduceIte, hcap]
  | none =>
    cases hleaf : Algorithm.findLeaf S.adj S.terminals S.nonterminals with
    | some v =>
      refine ⟨S.contract v ((S.adj.getD v []).headD 0), ?_, step_contract hS hleaf⟩
      simp only [Option.bind_some, Algorithm.GLState.step, halive, ↓reduceIte, hcap, hleaf]
    | none =>
      obtain ⟨S', hstep', hspec⟩ := step_shift hS halive hcap hleaf
      exact ⟨S', by simp only [Option.bind_some, hstep'], hspec⟩

/-- Running `GLState.step` for at least `S.alive.length + Algorithm.numEdges S.adj` steps from any
valid state `S` reaches an empty live state satisfying `GLRunResult S S_end`. -/
theorem glPartition_run :
    ∀ m (S : Algorithm.GLState) (b : ℕ),
      GLStateInv S → S.alive.length + Algorithm.numEdges S.adj ≤ m → m ≤ b →
      ∃ S_end,
        (fun s : Option Algorithm.GLState => s.bind Algorithm.GLState.step)^[b] (some S) =
          some S_end ∧
        GLRunResult S S_end := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S b hS hmeas hmb
    by_cases halive : S.alive = []
    · have hdead : ∀ v : LiveVert S, False := fun ⟨_, hv⟩ => by
        rw [halive] at hv; exact List.not_mem_nil hv
      refine ⟨S, iterate_bindStep_nil halive b, halive, hS.part_length, fun _ _ => rfl,
        fun v hv => by rw [halive] at hv; exact absurd hv List.not_mem_nil,
        ⟨⟨fun v => (hdead v).elim, fun t => (hdead t).elim, fun t => (hdead t).elim⟩,
        fun t => (hdead t).elim⟩⟩
    · have hpos : 0 < S.alive.length := List.length_pos_iff.mpr halive
      cases b with
      | zero => omega
      | succ b' =>
        rw [Function.iterate_succ_apply]
        obtain ⟨S', hstep, hspec⟩ := glPartition_step hS halive
        rw [hstep]
        have hlt := hspec.measure_lt
        obtain ⟨S_end, hrun, hres'⟩ := ih (m - 1) (by omega) S' b' hspec.inv (by omega) (by omega)
        exact ⟨S_end, hrun, hspec.lift S_end hres'⟩

/-- Transfers `GLRunResult (Algorithm.initialState x) S_end` from the live normalized graph back to
`x.graph`. -/
private theorem glPartition_transfer_norm (x : AssignedInstance) {S_end : Algorithm.GLState}
    (hinv₀ : GLStateInv (Algorithm.initialState x))
    (hres : GLRunResult (Algorithm.initialState x) S_end)
    (hpart_len : S_end.part.length = x.n)
    (hpart_lt : ∀ a ∈ S_end.part, a < x.n) :
    IsGLPartition x.graph x.terminalSet x.capacity (partitionOf x.n S_end.part) := by
  set S₀ := Algorithm.initialState x
  have hlen : (Algorithm.normalize x.adj x.terminals).length = x.adj.length :=
    normalize_length x.adj x.terminals
  let part := partitionOf x.n S_end.part
  let e : (liveGraph S₀.adj S₀.alive).Iso (graphOf (Algorithm.normalize x.adj x.terminals)) :=
    { toEquiv :=
        { toFun := Subtype.val
          invFun := fun v => ⟨v, List.mem_range.mpr (hlen ▸ v.2)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      map_rel_iff' := by intro _ _; rfl }
  have hTmap : (liveTerminalSet S₀.adj S₀.alive S₀.terminals).map e.toEquiv.toEmbedding =
      terminalSetOf (Algorithm.normalize x.adj x.terminals).length x.terminals := by
    ext v
    simp only [mem_map_equiv, liveTerminalSet, terminalSetOf, mem_filter, mem_univ, true_and]
    rfl
  have hgl_norm : IsGLPartition (graphOf (Algorithm.normalize x.adj x.terminals))
      (terminalSetOf (Algorithm.normalize x.adj x.terminals).length x.terminals)
      (fun v => x.capacity (v.cast hlen))
      (fun v => (part (v.cast hlen)).cast hlen.symm) := by
    have h1 := (isGLPartition_map_iff e (liveTerminalSet S₀.adj S₀.alive S₀.terminals)
      (liveCap S₀) (livePart S₀ S_end.part)).mpr hres.isGLPartition
    rw [hTmap] at h1
    refine isGLPartition_congr (fun _ _ => rfl) (fun v => ?_) h1
    apply Fin.ext
    have hv_val := livePart_val_of_mem_terminals hinv₀ hres.part_live_mem (e.symm v)
    have hp_val := partitionOf_val hpart_len hpart_lt (v.cast hlen)
    exact hv_val.trans hp_val.symm
  exact (isGLPartition_graphOf_normalize_iff x.adj x.terminals x.capacity part).mp hgl_norm

/-- **Theorem 6** (Section 4.2, correctness part — second conjunct of `Theorem6Statement`):
if `(G, T, c, σ)` satisfies the Flow-Essential Assignment Condition, then `Algorithm.glPartition`
terminates within its `|V(G)| + |E(G)|` step budget (`returns some out`) and `out` describes a
valid Győri–Lovász partition of `(G, T, c)`. -/
theorem theorem_6_correct :
    ∀ x : AssignedInstance, x.IsValid →
      IsFlowEssentialAssignment x.graph x.terminalSet x.capacity x.assignmentMap →
      ∃ out, Algorithm.glPartition x = some out ∧
        ∃ part : Fin x.n → Fin x.n, describesPartition out part ∧
          IsGLPartition x.graph x.terminalSet x.capacity part := by
  intro x hvalid hσ
  set S₀ := Algorithm.initialState x
  have hinv₀ : GLStateInv S₀ := glStateInv_initialState x hvalid hσ
  have hlen : (Algorithm.normalize x.adj x.terminals).length = x.adj.length :=
    normalize_length x.adj x.terminals
  have hmeas : S₀.alive.length + Algorithm.numEdges S₀.adj = Algorithm.glBudget x := by
    simp only [S₀, Algorithm.initialState, List.length_range, Algorithm.glBudget]
  obtain ⟨S_end, hrun, hres⟩ :=
    glPartition_run (Algorithm.glBudget x) S₀ (Algorithm.glBudget x) hinv₀
      (Nat.le_of_eq hmeas) (Nat.le_refl _)
  have hout : Algorithm.glPartition x = some S_end.part := by
    unfold Algorithm.glPartition
    rw [hrun]
    simp only [hres.alive_nil, ↓reduceIte]
  have hpart_len : S_end.part.length = x.n := hres.part_length.trans hlen
  have hpart_lt : ∀ a ∈ S_end.part, a < x.n := by
    intro a ha
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ha
    have hidx' : idx < x.n := hpart_len ▸ hidx
    have hmem : S_end.part.getD idx 0 ∈ x.terminals :=
      hres.part_live_mem idx (List.mem_range.mpr hidx')
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some] at hmem
    exact hvalid.data.terminals_lt _ hmem
  exact ⟨S_end.part, hout, partitionOf x.n S_end.part,
    describesPartition_partitionOf hpart_len hpart_lt,
    glPartition_transfer_norm x hinv₀ hres hpart_len hpart_lt⟩

end RunAndTheorem6

end Papers.arxiv_2608_30945

end
