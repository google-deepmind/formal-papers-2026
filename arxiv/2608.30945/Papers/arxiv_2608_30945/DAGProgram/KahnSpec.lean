/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.DAG.TopoSort
public import Papers.arxiv_2608_30945.DAGProgram.RevSpec

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup

/-!
# Pure Kahn queue invariant for the word-RAM topological sort

This file proves the `KahnValid` invariant for `initKahnState`, `kahnRelaxNeighbors`, and
`kahnStep` (`Papers.arxiv_2608_30945.DAG.Algorithm`):
* The FIFO queue and emitted prefix `revOrder.reverse ++ queue` are duplicate-free lists of
  non-terminal vertices `< n`, so `revOrder.length + queue.length ≤ n` throughout the run.
* Summing out-degrees over all unemitted vertices gives an exact edge budget for `kahnMainLoop`.
* Once `queue = []`, iterating `kahnStep` fixes the state, so the emitted list followed by
  `I.terminals` equals `canonicalTopoOrder I.adj I.terminals`.
-/

public section

namespace Papers.arxiv_2608_30945.DAGProgram

/-- Structural invariant on `KahnState` ensuring the FIFO queue never overflows `n` and no vertex
is dequeued twice. -/
structure KahnValid (n : ℕ) (ts : List ℕ) (st : KahnState) : Prop where
  /-- `inDeg` has length `n`. -/
  inDeg_len : st.inDeg.length = n
  /-- Every queued vertex is a non-terminal `< n` with in-degree `0`. -/
  queue_spec : ∀ u ∈ st.queue, u < n ∧ u ∉ ts ∧ st.inDeg.getD u 0 = 0
  /-- Every emitted vertex is a non-terminal `< n` with in-degree `0`. -/
  rev_spec : ∀ u ∈ st.revOrder, u < n ∧ u ∉ ts ∧ st.inDeg.getD u 0 = 0
  /-- Emitted and queued vertices are pairwise distinct. -/
  nodup : (st.revOrder.reverse ++ st.queue).Nodup
  /-- Every non-terminal `< n` of in-degree `0` is already emitted or queued. -/
  zero_mem : ∀ v, v < n → v ∉ ts → st.inDeg.getD v 0 = 0 → v ∈ st.revOrder ∨ v ∈ st.queue

/-- A duplicate-free list of naturals `< n` has length at most `n`. -/
theorem length_le_of_nodup_lt {l : List ℕ} {n : ℕ} (hnd : l.Nodup) (hlt : ∀ x ∈ l, x < n) :
    l.length ≤ n := by
  have hsub : l.toFinset ⊆ Finset.range n := fun x hx =>
    Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, Finset.card_range] at hc
  exact hc

/-- Under `KahnValid`, the total number of emitted plus queued vertices is at most `n`. -/
theorem KahnValid.total_le {n : ℕ} {ts : List ℕ} {st : KahnState} (h : KahnValid n ts st) :
    st.revOrder.length + st.queue.length ≤ n := by
  have hlen := length_le_of_nodup_lt h.nodup fun x hx => by
    rcases List.mem_append.mp hx with hr | hq
    · exact (h.rev_spec x (List.mem_reverse.mp hr)).1
    · exact (h.queue_spec x hq).1
  simpa only [List.length_append, List.length_reverse] using hlen

/-- `initKahnState adj ts` satisfies `KahnValid`. -/
theorem kahnValid_init (adj : List (List ℕ)) (ts : List ℕ) :
    KahnValid adj.length ts (initKahnState adj ts) := by
  have hlen : (nonTerminalInDegrees adj ts).length = adj.length :=
    length_inDegPrefix adj ts adj.length
  refine ⟨hlen, ?_, (fun _ hu => nomatch hu), ?_, ?_⟩
  · intro u hu
    simp only [initKahnState, List.mem_filter, List.mem_range, Bool.and_eq_true,
      Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem, beq_iff_eq] at hu
    obtain ⟨h1, h2, h3⟩ := hu
    exact ⟨h1, h2, h3⟩
  · simp only [initKahnState, List.reverse_nil, List.nil_append]
    exact List.nodup_range.filter _
  · intro v hv hvt hd0
    right
    simp only [initKahnState, List.mem_filter, List.mem_range, Bool.and_eq_true,
      Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem, beq_iff_eq]
    exact ⟨hv, hvt, hd0⟩

/-- Unfolding `kahnRelaxNeighbors` on `w :: ws`. -/
theorem kahnRelaxNeighbors_cons (n : ℕ) (ts : List ℕ) (w : ℕ) (ws inDeg queue : List ℕ) :
    kahnRelaxNeighbors n ts (w :: ws) inDeg queue =
      if w < n ∧ !(ts.contains w) then
        let d := inDeg.getD w 0
        kahnRelaxNeighbors n ts ws (inDeg.set w (d - 1))
          (if d == 1 then queue ++ [w] else queue)
      else kahnRelaxNeighbors n ts ws inDeg queue := by
  unfold kahnRelaxNeighbors
  simp only [List.foldl_cons]
  split_ifs <;> rfl

/-- Queue-membership invariant after relaxing a single non-terminal vertex `w`. -/
private theorem kahnValid_relax_one_queue_spec {n : ℕ} {ts : List ℕ} {w : ℕ} {st : KahnState}
    (h : KahnValid n ts st) (hw : w < n) (hwt : w ∉ ts) :
    let d' := st.inDeg.set w (st.inDeg.getD w 0 - 1)
    let q' := if st.inDeg.getD w 0 == 1 then st.queue ++ [w] else st.queue
    ∀ u ∈ q', u < n ∧ u ∉ ts ∧ d'.getD u 0 = 0 := by
  intro d' q' u hu
  have hget' : ∀ z, z < n →
      d'.getD z 0 = if z = w then st.inDeg.getD w 0 - 1 else st.inDeg.getD z 0 := fun z hz =>
    getD_set_eq st.inDeg (by rw [h.inDeg_len]; exact hw) (by rw [h.inDeg_len]; exact hz) _ 0
  dsimp only [q'] at hu
  split_ifs at hu with hd1
  · rcases List.mem_append.mp hu with hq | hsing
    · obtain ⟨hs1, hs2, hs3⟩ := h.queue_spec u hq
      refine ⟨hs1, hs2, ?_⟩
      rw [hget' u hs1]; split_ifs with huw
      · subst huw; simp only [beq_iff_eq] at hd1; omega
      · exact hs3
    · have huw : u = w := List.mem_singleton.mp hsing
      subst huw; refine ⟨hw, hwt, ?_⟩
      rw [hget' u hw]; simp only [↓reduceIte]; simp only [beq_iff_eq] at hd1; omega
  · obtain ⟨hs1, hs2, hs3⟩ := h.queue_spec u hu
    refine ⟨hs1, hs2, ?_⟩
    rw [hget' u hs1]; split_ifs with huw
    · subst huw; omega
    · exact hs3

/-- Zero-in-degree completeness after relaxing a single non-terminal vertex `w`. -/
private theorem kahnValid_relax_one_zero_mem {n : ℕ} {ts : List ℕ} {w : ℕ} {st : KahnState}
    (h : KahnValid n ts st) (hw : w < n) :
    let d' := st.inDeg.set w (st.inDeg.getD w 0 - 1)
    let q' := if st.inDeg.getD w 0 == 1 then st.queue ++ [w] else st.queue
    ∀ v < n, v ∉ ts → d'.getD v 0 = 0 → v ∈ st.revOrder ∨ v ∈ q' := by
  intro d' q' v hv hvt hd0
  have hget' : d'.getD v 0 = if v = w then st.inDeg.getD w 0 - 1 else st.inDeg.getD v 0 :=
    getD_set_eq st.inDeg (by rw [h.inDeg_len]; exact hw) (by rw [h.inDeg_len]; exact hv) _ 0
  rw [hget'] at hd0
  by_cases hvw : v = w
  · subst hvw; simp only [↓reduceIte] at hd0
    by_cases h1 : st.inDeg.getD v 0 = 1
    · right; dsimp only [q']
      simp only [h1, beq_self_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton, or_true]
    · rcases h.zero_mem v hv hvt (by omega) with hr | hq
      · exact Or.inl hr
      · right; dsimp only [q']; split_ifs
        · exact List.mem_append_left _ hq
        · exact hq
  · simp only [hvw, ↓reduceIte] at hd0
    rcases h.zero_mem v hv hvt hd0 with hr | hq
    · exact Or.inl hr
    · right; dsimp only [q']; split_ifs
      · exact List.mem_append_left _ hq
      · exact hq

/-- One relaxation step preserves `KahnValid` when `revOrder` already holds the emitted prefix. -/
private theorem kahnValid_relax_one {n : ℕ} {ts : List ℕ} {w : ℕ} {st : KahnState}
    (h : KahnValid n ts st) :
    let res := kahnRelaxNeighbors n ts [w] st.inDeg st.queue
    KahnValid n ts { queue := res.2, inDeg := res.1, revOrder := st.revOrder } := by
  intro res
  by_cases hcond : w < n ∧ (!ts.contains w) = true
  · have hw : w < n := hcond.left
    have hwt : w ∉ ts := by
      have h1 := hcond.right
      simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem] at h1
      exact h1
    have hres : res = (st.inDeg.set w (st.inDeg.getD w 0 - 1),
        if st.inDeg.getD w 0 == 1 then st.queue ++ [w] else st.queue) := by
      simp only [res, kahnRelaxNeighbors_cons, kahnRelaxNeighbors, List.foldl_nil, hcond,
        and_self, ↓reduceIte]
    have hget' : ∀ z, z < n →
        res.1.getD z 0 = if z = w then st.inDeg.getD w 0 - 1 else st.inDeg.getD z 0 := by
      intro z hz; rw [hres]
      exact getD_set_eq st.inDeg (by rw [h.inDeg_len]; exact hw) (by rw [h.inDeg_len]; exact hz) _ 0
    refine ⟨by rw [hres]; simp only [List.length_set, h.inDeg_len],
      by rw [hres]; exact kahnValid_relax_one_queue_spec h hw hwt, ?_, ?_,
      by rw [hres]; exact kahnValid_relax_one_zero_mem h hw⟩
    · intro u hu
      obtain ⟨hs1, hs2, hs3⟩ := h.rev_spec u hu
      refine ⟨hs1, hs2, ?_⟩
      rw [hget' u hs1]; split_ifs with huw
      · subst huw; omega
      · exact hs3
    · rw [hres]; dsimp only
      split_ifs with hd1
      · rw [← List.append_assoc]
        refine List.nodup_append.mpr ⟨h.nodup, List.nodup_singleton w, fun x hx y hy => ?_⟩
        rw [List.mem_singleton.mp hy]; intro hxw; subst hxw
        rcases List.mem_append.mp hx with hr | hq
        · obtain ⟨_, _, hz⟩ := h.rev_spec x (List.mem_reverse.mp hr)
          simp only [beq_iff_eq] at hd1; omega
        · obtain ⟨_, _, hz⟩ := h.queue_spec x hq
          simp only [beq_iff_eq] at hd1; omega
      · exact h.nodup
  · have hres : res = (st.inDeg, st.queue) := by
      simp only [res, kahnRelaxNeighbors, List.foldl_cons, List.foldl_nil, hcond, ↓reduceIte]
    rw [hres]; exact h

/-- `kahnRelaxNeighbors` preserves `KahnValid` over any neighbour list `ws`. -/
theorem kahnValid_relax {n : ℕ} {ts : List ℕ} (ws : List ℕ) :
    ∀ (st : KahnState), KahnValid n ts st →
      let res := kahnRelaxNeighbors n ts ws st.inDeg st.queue
      KahnValid n ts { queue := res.2, inDeg := res.1, revOrder := st.revOrder } := by
  induction ws with
  | nil => intro st h; exact h
  | cons w ws ih =>
    intro st h
    have h1 := kahnValid_relax_one (w := w) h
    have heq : kahnRelaxNeighbors n ts (w :: ws) st.inDeg st.queue =
        let r1 := kahnRelaxNeighbors n ts [w] st.inDeg st.queue
        kahnRelaxNeighbors n ts ws r1.1 r1.2 := by
      simp only [kahnRelaxNeighbors, List.foldl_cons, List.foldl_nil]
    rw [heq]
    exact ih _ h1

/-- Moving the head of `st.queue` onto `st.revOrder` preserves `KahnValid`. -/
theorem kahnValid_dequeue {n : ℕ} {ts : List ℕ} {u : ℕ} {rest inDeg revOrder : List ℕ}
    (h : KahnValid n ts { queue := u :: rest, inDeg := inDeg, revOrder := revOrder }) :
    KahnValid n ts { queue := rest, inDeg := inDeg, revOrder := u :: revOrder } := by
  refine ⟨h.inDeg_len, fun v hv => h.queue_spec v (List.mem_cons_of_mem u hv), ?_, ?_, ?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hr
    · exact h.queue_spec v List.mem_cons_self
    · exact h.rev_spec v hr
  · have hnd := h.nodup
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hnd
  · intro v hv hvt hd0
    rcases h.zero_mem v hv hvt hd0 with hr | hq
    · exact Or.inl (List.mem_cons_of_mem u hr)
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact Or.inl List.mem_cons_self
      · exact Or.inr hq'

/-- `kahnStep` preserves `KahnValid`. -/
theorem kahnValid_step (adj : List (List ℕ)) (ts : List ℕ) {st : KahnState}
    (h : KahnValid adj.length ts st) : KahnValid adj.length ts (kahnStep adj ts st) := by
  cases st with
  | mk q inDeg revOrder =>
    cases q with
    | nil => exact h
    | cons u rest =>
      simp only [kahnStep]
      exact kahnValid_relax (adj.getD u []) _ (kahnValid_dequeue h)

/-- Iterating `kahnStep` from an empty queue leaves the state unchanged. -/
theorem kahnStep_iterate_of_queue_nil (adj : List (List ℕ)) (ts : List ℕ) {st : KahnState}
    (hq : st.queue = []) (t : ℕ) : (kahnStep adj ts)^[t] st = st := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, show kahnStep adj ts st = st by simp only [kahnStep, hq]]
    exact ih

/-- Total out-degree of all vertices not yet in `emitted` (`≤ m`). -/
@[expose] def unemittedEdges (adj : List (List ℕ)) (emitted : List ℕ) : ℕ :=
  ((List.range adj.length).filter fun v => !(emitted.contains v)).map
    (fun v => (adj.getD v []).length) |>.sum

/-- `unemittedEdges adj [] = (adj.map List.length).sum`. -/
theorem unemittedEdges_nil (adj : List (List ℕ)) :
    unemittedEdges adj [] = (adj.map List.length).sum := by
  unfold unemittedEdges
  have hfilt : (List.range adj.length).filter (fun v => !([].contains v)) =
      List.range adj.length := by
    simp only [List.contains_nil, Bool.not_false, List.filter_true]
  rw [hfilt]
  congr 1
  refine List.ext_getElem (by simp only [List.length_map, List.length_range]) fun j hj _ => ?_
  simp only [List.length_map, List.length_range] at hj
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj, Option.getD_some]

/-- Adding a fresh vertex `u < adj.length` (`u ∉ emitted`) to `emitted` reduces `unemittedEdges`
by `adj[u].length`. -/
theorem unemittedEdges_cons (adj : List (List ℕ)) {u : ℕ} {emitted : List ℕ}
    (hu : u < adj.length) (hnot : u ∉ emitted) :
    unemittedEdges adj emitted = adj[u].length + unemittedEdges adj (u :: emitted) := by
  unfold unemittedEdges
  have hgen : ∀ (l : List ℕ), l.Nodup → u ∈ l →
      (l.filter (fun v => !(emitted.contains v)) |>.map fun v => (adj.getD v []).length).sum =
        (adj.getD u []).length +
          (l.filter (fun v => !((u :: emitted).contains v)) |>.map
            fun v => (adj.getD v []).length).sum := by
    intro l hnd hmem
    induction l with
    | nil => cases hmem
    | cons a t ih =>
      obtain ⟨hat, htnd⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hmem with rfl | hmt
      · have hnot_em : (!emitted.contains u) = true := by
          simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
          exact hnot
        have hfilt_t : t.filter (fun v => !((u :: emitted).contains v)) =
            t.filter (fun v => !(emitted.contains v)) := by
          refine List.filter_congr fun v hv => ?_
          have hne : v ≠ u := fun h => hat (h ▸ hv)
          simp only [List.contains_cons, beq_eq_false_iff_ne.mpr hne, Bool.false_or]
        rw [List.filter_cons, List.filter_cons, hfilt_t]
        simp only [hnot_em, List.contains_cons, beq_self_eq_true, Bool.true_or, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
      · have hne : a ≠ u := fun h => hat (h ▸ hmt)
        have hcont : (!((u :: emitted).contains a)) = !(emitted.contains a) := by
          simp only [List.contains_cons, beq_eq_false_iff_ne.mpr hne, Bool.false_or]
        have h1 := ih htnd hmt
        simp only [List.filter_cons, hcont]
        split_ifs
        · simp only [List.map_cons, List.sum_cons]; omega
        · exact h1
  have hget : adj.getD u [] = adj[u] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
  rw [← hget]
  exact hgen (List.range adj.length) List.nodup_range (List.mem_range.mpr hu)

end Papers.arxiv_2608_30945.DAGProgram

end
