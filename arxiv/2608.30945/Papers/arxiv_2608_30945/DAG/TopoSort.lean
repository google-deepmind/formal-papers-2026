/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.DAG.Algorithm
public import Papers.arxiv_2608_30945.DAG.Structure

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Correctness of Kahn's canonical topological sort and in-neighbour lists

This file proves the specifications of the two linear-time preprocessing routines of
`glDAGPartition` (`Papers.arxiv_2608_30945.DAG.Algorithm`):

* `canonicalTopoOrder adj ts` produces a duplicate-free permutation of `0, …, n - 1` whose
  induced linear order on `Fin n` is a canonical topological order (`IsCanonicalTopoOrder`,
  Definition 6.2) of `removeTerminalOutEdges (graphOf adj) (terminalSetOf n ts)`.
* `nonTerminalInNeighbors adj ts` lists, at each vertex `v < n`, precisely the non-terminal
  in-neighbours `u < n` (`u ∉ ts`) with `v ∈ adj[u]`.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

/-! ### Helper lemmas for `nonTerminalInDegrees` -/

/-- `!(ts.contains w) = true` if and only if `w ∉ ts`. -/
private theorem not_contains_iff_not_mem (ts : List ℕ) (w : ℕ) :
    (!(ts.contains w)) = true ↔ w ∉ ts := by
  simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem]

/-- The inner `foldl` of `nonTerminalInDegrees` preserves list length and adds `l.count w` to each
non-terminal entry `w < n`. -/
private theorem inDeg_inner_foldl (n : ℕ) (ts : List ℕ) (l : List ℕ) :
    ∀ acc : List ℕ, acc.length = n →
      let res := l.foldl (fun a w =>
        if w < n ∧ !(ts.contains w) then a.set w (a.getD w 0 + 1) else a) acc
      res.length = n ∧
        ∀ w < n, res.getD w 0 = acc.getD w 0 + if !(ts.contains w) then l.count w else 0 := by
  induction l with
  | nil =>
    intro acc hlen
    refine ⟨hlen, fun w _ => ?_⟩
    simp only [List.foldl_nil, List.count_nil, ite_self, Nat.add_zero]
  | cons a t ih =>
    intro acc hlen
    dsimp only [List.foldl_cons]
    by_cases ha : a < n ∧ !(ts.contains a)
    · simp only [ha, and_self, ↓reduceIte]
      have hlen' : (acc.set a (acc.getD a 0 + 1)).length = n := by
        rw [List.length_set, hlen]
      obtain ⟨hres_len, hres_get⟩ := ih (acc.set a (acc.getD a 0 + 1)) hlen'
      refine ⟨hres_len, fun w hw => ?_⟩
      rw [hres_get w hw]
      by_cases hwa : w = a
      · subst hwa
        simp only [ha.right, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_set_self (hlen ▸ hw), Option.getD_some, List.count_cons_self]
        omega
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hwa)]
        rw [List.count_cons_of_ne (Ne.symm hwa)]
    · simp only [ha, ↓reduceIte]
      obtain ⟨hres_len, hres_get⟩ := ih acc hlen
      refine ⟨hres_len, fun w hw => ?_⟩
      rw [hres_get w hw]
      by_cases hwt : !(ts.contains w)
      · have hwa : w ≠ a := fun h => ha ⟨h ▸ hw, h ▸ hwt⟩
        simp only [hwt, ↓reduceIte, List.count_cons_of_ne (Ne.symm hwa)]
      · simp only [hwt, Bool.false_eq_true, ↓reduceIte]

/-- Adding a terminal `k ∈ ts` does not change the filtered set of non-terminals below `k`. -/
private theorem filter_lt_succ_nonTerminal_of_mem (n : ℕ) (ts : List ℕ) {k : ℕ} (hkt : k ∈ ts) :
    univ.filter (fun u : Fin n => u.val < k ∧ u.val ∉ ts) =
      univ.filter (fun u : Fin n => u.val < k + 1 ∧ u.val ∉ ts) := by
  ext u
  simp only [mem_filter, mem_univ, true_and, Nat.lt_succ_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨le_of_lt h1, h2⟩, fun ⟨h1, h2⟩ =>
    ⟨lt_of_le_of_ne h1 fun heq => h2 (heq ▸ hkt), h2⟩⟩

/-- Adding a non-terminal `k < n` inserts `⟨k, hk⟩` into the filtered set of non-terminals. -/
private theorem filter_lt_succ_nonTerminal_of_notMem {n k : ℕ} (ts : List ℕ) (hk : k < n)
    (hkt : k ∉ ts) :
    univ.filter (fun u : Fin n => u.val < k + 1 ∧ u.val ∉ ts) =
      insert ⟨k, hk⟩ (univ.filter fun u : Fin n => u.val < k ∧ u.val ∉ ts) := by
  ext u
  simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, Nat.lt_succ_iff]
  constructor
  · intro ⟨h1, h2⟩
    rcases eq_or_lt_of_le h1 with heq | hlt
    · exact Or.inl heq
    · exact Or.inr ⟨hlt, h2⟩
  · rintro (heq | ⟨hlt, h2⟩)
    · exact ⟨le_of_eq heq, heq ▸ hkt⟩
    · exact ⟨le_of_lt hlt, h2⟩

/-- Prefix invariant for `nonTerminalInDegrees` over `List.range k`. -/
private theorem inDeg_outer_foldl (adj : List (List ℕ)) (ts : List ℕ) :
    ∀ k ≤ adj.length,
      let res := (List.range k).foldl (fun inDeg u =>
        if ts.contains u then inDeg
        else (adj.getD u []).foldl (fun acc w =>
          if w < adj.length ∧ !(ts.contains w) then acc.set w (acc.getD w 0 + 1) else acc) inDeg)
        (List.replicate adj.length 0)
      res.length = adj.length ∧
        ∀ w < adj.length, w ∉ ts →
          res.getD w 0 =
            ∑ u ∈ univ.filter (fun u : Fin adj.length => u.val < k ∧ u.val ∉ ts),
              (adj.getD u.val []).count w := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨List.length_replicate, fun w hw _ => ?_⟩
    simp only [List.range_zero, List.foldl_nil, List.getD_eq_getElem?_getD,
      List.getElem?_replicate, hw, ↓reduceIte, Option.getD_some, Nat.not_lt_zero, false_and,
      filter_false, sum_empty]
  | succ k ih =>
    intro hk
    have hk_lt : k < adj.length := Nat.lt_of_succ_le hk
    obtain ⟨hlen, hget⟩ := ih (Nat.le_of_succ_le hk)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hkt : ts.contains k
    · simp only [hkt, ↓reduceIte]
      refine ⟨hlen, fun w hw hwt => ?_⟩
      rw [hget w hw hwt,
        filter_lt_succ_nonTerminal_of_mem adj.length ts (List.contains_iff_mem.mp hkt)]
    · simp only [hkt, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hlen', hget'⟩ := inDeg_inner_foldl adj.length ts (adj.getD k []) _ hlen
      refine ⟨hlen', fun w hw hwt => ?_⟩
      rw [hget' w hw, hget w hw hwt]
      have hwt' : (!ts.contains w) = true := (not_contains_iff_not_mem ts w).mpr hwt
      rw [ite_eq_left_of_eq_true _ _ (eq_true hwt')]
      have hk_nt : k ∉ ts := fun h => hkt (List.contains_iff_mem.mpr h)
      have hnotmem : (⟨k, hk_lt⟩ : Fin adj.length) ∉
          univ.filter (fun u : Fin adj.length => u.val < k ∧ u.val ∉ ts) :=
        fun h => lt_irrefl k (mem_filter.mp h).right.left
      rw [filter_lt_succ_nonTerminal_of_notMem ts hk_lt hk_nt, sum_insert hnotmem, Nat.add_comm]

/-- `nonTerminalInDegrees adj ts` has length `adj.length` and counts non-terminal incoming edges
with multiplicity for each non-terminal `w < adj.length`. -/
private theorem nonTerminalInDegrees_spec (adj : List (List ℕ)) (ts : List ℕ) :
    (nonTerminalInDegrees adj ts).length = adj.length ∧
      ∀ w < adj.length, w ∉ ts →
        (nonTerminalInDegrees adj ts).getD w 0 =
          ∑ u ∈ univ.filter (fun u : Fin adj.length => u.val ∉ ts),
            (adj.getD u.val []).count w := by
  obtain ⟨hlen, hget⟩ := inDeg_outer_foldl adj ts adj.length le_rfl
  refine ⟨hlen, fun w hw hwt => ?_⟩
  rw [nonTerminalInDegrees, hget w hw hwt]
  congr 1
  ext u
  simp only [mem_filter, mem_univ, u.isLt, true_and]

/-! ### Helper lemmas for `kahnRelaxNeighbors` and `kahnStep` -/

/-- Unfolding `kahnRelaxNeighbors` on a non-empty neighbour list. -/
private theorem kahnRelaxNeighbors_cons (n : ℕ) (ts : List ℕ) (a : ℕ) (rest inDeg queue : List ℕ) :
    kahnRelaxNeighbors n ts (a :: rest) inDeg queue =
      if a < n ∧ !(ts.contains a) then
        kahnRelaxNeighbors n ts rest (inDeg.set a (inDeg.getD a 0 - 1))
          (if inDeg.getD a 0 == 1 then queue ++ [a] else queue)
      else kahnRelaxNeighbors n ts rest inDeg queue := by
  by_cases ha : a < n ∧ !(ts.contains a) <;>
    simp only [kahnRelaxNeighbors, List.foldl_cons, ha, and_self, ↓reduceIte]

/-- Handles the `added` queue-extension claim in `kahnRelaxNeighbors_spec` when decrementing a
valid non-terminal `a` whose current in-degree is `1`. -/
private theorem kahnRelaxNeighbors_added_eq_one {n a : ℕ} {ts rest inDeg queue added₁ resInDeg
    resQueue : List ℕ} (ha_lt : a < n) (ha_not_ts : a ∉ ts) (hlen : inDeg.length = n)
    (hd1 : inDeg.getD a 0 = 1) (hd_ge : 1 + rest.count a ≤ inDeg.getD a 0)
    (hget_eq : ∀ w < n, w ∉ ts → resInDeg.getD w 0 = inDeg.getD w 0 - (a :: rest).count w)
    (hq_eq : resQueue = (queue ++ [a]) ++ added₁) (hnodup₁ : added₁.Nodup)
    (hadded₁ : ∀ w, w ∈ added₁ ↔ w < n ∧ w ∉ ts ∧
      0 < (inDeg.set a (inDeg.getD a 0 - 1)).getD w 0 ∧ resInDeg.getD w 0 = 0) :
    ∃ added : List ℕ, resQueue = queue ++ added ∧ added.Nodup ∧
      ∀ w, w ∈ added ↔ w < n ∧ w ∉ ts ∧ 0 < inDeg.getD w 0 ∧ resInDeg.getD w 0 = 0 := by
  have ha_zero : (inDeg.set a (inDeg.getD a 0 - 1)).getD a 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (hlen ▸ ha_lt), Option.getD_some,
      hd1, Nat.sub_self]
  have ha_not_in : a ∉ added₁ := fun hmem => by
    have hpos := ((hadded₁ a).mp hmem).right.right.left
    rw [ha_zero] at hpos; exact lt_irrefl 0 hpos
  refine ⟨a :: added₁, hq_eq.trans (by rw [List.append_assoc, List.singleton_append]),
    List.nodup_cons.mpr ⟨ha_not_in, hnodup₁⟩, fun w => ?_⟩
  rw [List.mem_cons, hadded₁ w]
  constructor
  · rintro (rfl | ⟨hw, hwt, hpos₁, hzero⟩)
    · refine ⟨ha_lt, ha_not_ts, by omega, ?_⟩
      rw [hget_eq w ha_lt ha_not_ts, List.count_cons_self]; omega
    · have hwa : w ≠ a := fun heq => by
        subst heq; rw [ha_zero] at hpos₁; exact lt_irrefl 0 hpos₁
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hwa)] at hpos₁
      exact ⟨hw, hwt, hpos₁, hzero⟩
  · rintro ⟨hw, hwt, hpos, hzero⟩
    by_cases hwa : w = a
    · exact Or.inl hwa
    · refine Or.inr ⟨hw, hwt, ?_, hzero⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hwa)]
      exact hpos

/-- Handles the `added` queue-extension claim in `kahnRelaxNeighbors_spec` when decrementing a
valid non-terminal `a` whose current in-degree is not `1` (hence at least `2`). -/
private theorem kahnRelaxNeighbors_added_ne_one {n a : ℕ} {ts inDeg queue added₁ resInDeg
    resQueue : List ℕ} (ha_lt : a < n) (hlen : inDeg.length = n)
    (hd_pos : 0 < inDeg.getD a 0) (hd1 : inDeg.getD a 0 ≠ 1)
    (hq_eq : resQueue = queue ++ added₁) (hnodup₁ : added₁.Nodup)
    (hadded₁ : ∀ w, w ∈ added₁ ↔ w < n ∧ w ∉ ts ∧
      0 < (inDeg.set a (inDeg.getD a 0 - 1)).getD w 0 ∧ resInDeg.getD w 0 = 0) :
    ∃ added : List ℕ, resQueue = queue ++ added ∧ added.Nodup ∧
      ∀ w, w ∈ added ↔ w < n ∧ w ∉ ts ∧ 0 < inDeg.getD w 0 ∧ resInDeg.getD w 0 = 0 := by
  refine ⟨added₁, hq_eq, hnodup₁, fun w => ?_⟩
  rw [hadded₁ w]
  by_cases hwa : w = a
  · subst hwa
    have hpos₁ : 0 < (inDeg.set w (inDeg.getD w 0 - 1)).getD w 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (hlen ▸ ha_lt), Option.getD_some]
      exact Nat.sub_pos_of_lt (by omega)
    simp only [hpos₁, hd_pos]
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hwa)]

/-- Decrementing `inDeg[a]` by `1` preserves `rest.count w ≤ inDeg₁[w]`. -/
private theorem kahnRelaxNeighbors_decr_le {n a : ℕ} {ts rest inDeg : List ℕ}
    (hlen : inDeg.length = n) (hle : ∀ w < n, w ∉ ts → (a :: rest).count w ≤ inDeg.getD w 0)
    (w : ℕ) (hw : w < n) (hwt : w ∉ ts) :
    rest.count w ≤ (inDeg.set a (inDeg.getD a 0 - 1)).getD w 0 := by
  by_cases hwa : w = a
  · subst hwa
    have h := hle w hw hwt; rw [List.count_cons_self] at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (hlen ▸ hw), Option.getD_some]; omega
  · have h := hle w hw hwt; rw [List.count_cons_of_ne (Ne.symm hwa)] at h
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hwa)]; exact h

/-- Combining a decrement at `a` with a tail subtraction yields `inDeg[w] - (a :: rest).count w`. -/
private theorem kahnRelaxNeighbors_decr_sub {n a : ℕ} {ts rest inDeg resInDeg : List ℕ}
    (hlen : inDeg.length = n)
    (hres : ∀ w < n, w ∉ ts →
      resInDeg.getD w 0 = (inDeg.set a (inDeg.getD a 0 - 1)).getD w 0 - rest.count w)
    (w : ℕ) (hw : w < n) (hwt : w ∉ ts) :
    resInDeg.getD w 0 = inDeg.getD w 0 - (a :: rest).count w := by
  rw [hres w hw hwt]
  by_cases hwa : w = a
  · subst hwa
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (hlen ▸ hw), Option.getD_some,
      List.count_cons_self]; omega
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hwa),
      List.count_cons_of_ne (Ne.symm hwa)]

/-- Exact specification of `kahnRelaxNeighbors`: decrements each non-terminal's in-degree by its
multiplicity in `neighbors` and appends precisely those non-terminals whose in-degree drops from
positive to `0` (without duplicates). -/
private theorem kahnRelaxNeighbors_spec (n : ℕ) (ts : List ℕ) (neighbors : List ℕ) :
    ∀ (inDeg queue : List ℕ), inDeg.length = n →
      (∀ w < n, w ∉ ts → neighbors.count w ≤ inDeg.getD w 0) →
      let res := kahnRelaxNeighbors n ts neighbors inDeg queue
      res.1.length = n ∧
        (∀ w < n, w ∉ ts → res.1.getD w 0 = inDeg.getD w 0 - neighbors.count w) ∧
        ∃ added : List ℕ, res.2 = queue ++ added ∧ added.Nodup ∧
          ∀ w, w ∈ added ↔ w < n ∧ w ∉ ts ∧ 0 < inDeg.getD w 0 ∧ res.1.getD w 0 = 0 := by
  induction neighbors with
  | nil =>
    intro inDeg queue hlen _
    refine ⟨hlen, fun w _ _ => by simp only [kahnRelaxNeighbors, List.foldl_nil, List.count_nil,
      Nat.sub_zero], [], by simp only [kahnRelaxNeighbors, List.foldl_nil, List.append_nil],
      List.nodup_nil, fun w => ?_⟩
    simp only [kahnRelaxNeighbors, List.foldl_nil, List.not_mem_nil, false_iff, not_and]
    intro _ _ hpos hzero; omega
  | cons a rest ih =>
    intro inDeg queue hlen hle
    dsimp only; rw [kahnRelaxNeighbors_cons]
    by_cases ha : a < n ∧ !(ts.contains a)
    · simp only [ha, and_self, ↓reduceIte]
      have ha_not_ts : a ∉ ts := (not_contains_iff_not_mem ts a).mp ha.right
      have hd_ge : 1 + rest.count a ≤ inDeg.getD a 0 := by
        have h := hle a ha.left ha_not_ts; rw [List.count_cons_self] at h; omega
      let d := inDeg.getD a 0
      let inDeg₁ := inDeg.set a (d - 1)
      let queue₁ := if d == 1 then queue ++ [a] else queue
      obtain ⟨hres_len, hres_get, added₁, hq_eq, hnodup₁, hadded₁⟩ :=
        ih inDeg₁ queue₁ (by rw [List.length_set, hlen]) (kahnRelaxNeighbors_decr_le hlen hle)
      have hget_eq := kahnRelaxNeighbors_decr_sub hlen hres_get
      refine ⟨hres_len, hget_eq, ?_⟩
      by_cases hd1 : d = 1
      · have hq1 : queue₁ = queue ++ [a] := by simp only [queue₁, hd1, beq_self_eq_true, ↓reduceIte]
        exact kahnRelaxNeighbors_added_eq_one ha.left ha_not_ts hlen hd1 hd_ge hget_eq
          (hq_eq.trans (by rw [hq1])) hnodup₁ hadded₁
      · have hq1 : queue₁ = queue := by simp only [queue₁, beq_iff_eq, hd1, ↓reduceIte]
        exact kahnRelaxNeighbors_added_ne_one ha.left hlen (by omega) hd1
          (hq_eq.trans (by rw [hq1])) hnodup₁ hadded₁
    · simp only [ha, ↓reduceIte]
      have hne_a : ∀ w < n, w ∉ ts → w ≠ a := fun w hw hwt h =>
        ha ⟨h ▸ hw, (not_contains_iff_not_mem ts a).mpr (h ▸ hwt)⟩
      obtain ⟨hres_len, hres_get, added, hq_eq, hnodup, hadded⟩ :=
        ih inDeg queue hlen fun w hw hwt => by
          simpa only [List.count_cons_of_ne (Ne.symm (hne_a w hw hwt))] using hle w hw hwt
      exact ⟨hres_len, fun w hw hwt => by
        rw [hres_get w hw hwt, List.count_cons_of_ne (Ne.symm (hne_a w hw hwt))],
        added, hq_eq, hnodup, hadded⟩

/-- Loop invariant for Kahn's algorithm on the non-terminals of `(adj, ts)`. -/
private structure KahnInv (adj : List (List ℕ)) (ts : List ℕ) (st : KahnState) : Prop where
  /-- `inDeg` has length `n`. -/
  inDeg_length : st.inDeg.length = adj.length
  /-- Every vertex in `queue` is a non-terminal `< n`. -/
  queue_mem : ∀ v ∈ st.queue, v < adj.length ∧ v ∉ ts
  /-- Every vertex in `revOrder` is a non-terminal `< n`. -/
  revOrder_mem : ∀ v ∈ st.revOrder, v < adj.length ∧ v ∉ ts
  /-- `queue` has no duplicates. -/
  queue_nodup : st.queue.Nodup
  /-- `revOrder` has no duplicates. -/
  revOrder_nodup : st.revOrder.Nodup
  /-- `queue` and `revOrder` are disjoint. -/
  disjoint_qr : st.queue.Disjoint st.revOrder
  /-- `inDeg[w]` counts edges into `w` from unemitted non-terminals. -/
  inDeg_eq : ∀ w < adj.length, w ∉ ts →
    st.inDeg.getD w 0 =
      ∑ u ∈ univ.filter (fun u : Fin adj.length => u.val ∉ ts ∧ u.val ∉ st.revOrder),
        (adj.getD u.val []).count w
  /-- A non-terminal has `inDeg[w] = 0` iff it is queued or already emitted. -/
  zero_iff : ∀ w < adj.length, w ∉ ts →
    (st.inDeg.getD w 0 = 0 ↔ w ∈ st.queue ∨ w ∈ st.revOrder)
  /-- No emitted vertex has an outgoing edge to a previously emitted vertex. -/
  pairwise_no_back : st.revOrder.Pairwise (fun u y => y ∉ adj.getD u [])

/-- The initial state `initKahnState adj ts` satisfies `KahnInv`. -/
private theorem kahnInv_init (adj : List (List ℕ)) (ts : List ℕ) :
    KahnInv adj ts (initKahnState adj ts) := by
  obtain ⟨hlen, hget⟩ := nonTerminalInDegrees_spec adj ts
  refine ⟨hlen, ?_, ?_, ?_, List.nodup_nil, ?_, ?_, ?_, List.Pairwise.nil⟩
  · intro v hv
    simp only [initKahnState, List.mem_filter, List.mem_range, Bool.and_eq_true,
      not_contains_iff_not_mem, beq_iff_eq] at hv
    exact ⟨hv.left, hv.right.left⟩
  · intro _ h; exact absurd h (List.not_mem_nil)
  · exact List.nodup_range.filter _
  · intro _ _ h; exact absurd h (List.not_mem_nil)
  · intro w hw hwt
    rw [initKahnState, hget w hw hwt]
    congr 1; ext u
    simp only [mem_filter, mem_univ, List.not_mem_nil, not_false_eq_true, and_true]
  · intro w hw hwt
    simp only [initKahnState, List.mem_filter, List.mem_range, Bool.and_eq_true,
      not_contains_iff_not_mem, beq_iff_eq, List.not_mem_nil, or_false, hw, hwt,
      not_false_eq_true, true_and]

/-- In a DAG, if not all non-terminals have been emitted yet, the Kahn queue is nonempty. -/
private theorem kahn_queue_ne_nil {adj : List (List ℕ)} {ts : List ℕ} {st : KahnState}
    (hacyc : (graphOf adj).IsAcyclic) (hinv : KahnInv adj ts st)
    (hrem : (univ.filter fun u : Fin adj.length => u.val ∉ ts ∧ u.val ∉ st.revOrder).Nonempty) :
    st.queue ≠ [] := by
  intro hq
  let U : Finset (Fin adj.length) :=
    univ.filter fun u : Fin adj.length => u.val ∉ ts ∧ u.val ∉ st.revOrder
  have hsub_acyc : ((graphOf adj).induce (U : Set (Fin adj.length))).IsAcyclic := hacyc.induce _
  have : Nonempty {x : Fin adj.length // x ∈ (U : Set (Fin adj.length))} :=
    let ⟨x, hx⟩ := hrem; ⟨⟨x, hx⟩⟩
  obtain ⟨⟨w, hwU⟩, hwsink⟩ := hsub_acyc.exists_isSource
  have hw_filt := mem_filter.mp hwU
  have hwt : w.val ∉ ts := hw_filt.right.left
  have hw_not_rev : w.val ∉ st.revOrder := hw_filt.right.right
  have hzero : st.inDeg.getD w.val 0 = 0 := by
    rw [hinv.inDeg_eq w.val w.isLt hwt]
    refine sum_eq_zero fun u hu => ?_
    have hnotadj : ¬ (graphOf adj).Adj u w := fun hadj =>
      hwsink ⟨u, hu⟩ (Digraph.induce_adj.mpr hadj)
    exact List.count_eq_zero.mpr hnotadj
  rcases (hinv.zero_iff w.val w.isLt hwt).mp hzero with hmemq | hmemr
  · rw [hq] at hmemq; exact absurd hmemq List.not_mem_nil
  · exact hw_not_rev hmemr

/-- Preserves the `zero_iff` invariant of `KahnInv` across one dequeue/relax step. -/
private theorem kahnInv_step_zero_iff {adj : List (List ℕ)} {ts : List ℕ} {st : KahnState}
    {u : ℕ} {rest added inDeg' : List ℕ} (hinv : KahnInv adj ts st) (hq : st.queue = u :: rest)
    (hget' : ∀ w < adj.length, w ∉ ts →
      inDeg'.getD w 0 = st.inDeg.getD w 0 - (adj.getD u []).count w)
    (hadded : ∀ w, w ∈ added ↔
      w < adj.length ∧ w ∉ ts ∧ 0 < st.inDeg.getD w 0 ∧ inDeg'.getD w 0 = 0)
    (w : ℕ) (hw : w < adj.length) (hwt : w ∉ ts) :
    inDeg'.getD w 0 = 0 ↔ w ∈ rest ++ added ∨ w ∈ u :: st.revOrder := by
  have hu_mem : u ∈ st.queue := hq ▸ List.mem_cons_self
  constructor
  · intro hzero'
    by_cases hzero : st.inDeg.getD w 0 = 0
    · rcases (hinv.zero_iff w hw hwt).mp hzero with hwq | hwr
      · rw [hq, List.mem_cons] at hwq
        rcases hwq with rfl | hwr'
        · exact Or.inr List.mem_cons_self
        · exact Or.inl (List.mem_append_left added hwr')
      · exact Or.inr (List.mem_cons_of_mem u hwr)
    · exact Or.inl (List.mem_append_right rest ((hadded w).mpr ⟨hw, hwt, by omega, hzero'⟩))
  · rintro (hwq | hwr)
    · rcases List.mem_append.mp hwq with hw_rest | hw_add
      · have hzero := (hinv.zero_iff w hw hwt).mpr (Or.inl (hq ▸ List.mem_cons_of_mem u hw_rest))
        rw [hget' w hw hwt, hzero, Nat.zero_sub]
      · exact ((hadded w).mp hw_add).right.right.right
    · rcases List.mem_cons.mp hwr with rfl | hw_old
      · have hzero := (hinv.zero_iff w hw hwt).mpr (Or.inl hu_mem)
        rw [hget' w hw hwt, hzero, Nat.zero_sub]
      · have hzero := (hinv.zero_iff w hw hwt).mpr (Or.inr hw_old)
        rw [hget' w hw hwt, hzero, Nat.zero_sub]

/-- Disjointness of `added` from `rest` and `u :: st.revOrder` in one Kahn step. -/
private theorem kahnInv_step_added_disjoint {adj : List (List ℕ)} {ts : List ℕ} {st : KahnState}
    {u : ℕ} {rest added inDeg' : List ℕ} (hinv : KahnInv adj ts st) (hq : st.queue = u :: rest)
    (hadded : ∀ w, w ∈ added ↔
      w < adj.length ∧ w ∉ ts ∧ 0 < st.inDeg.getD w 0 ∧ inDeg'.getD w 0 = 0) :
    rest.Disjoint added ∧ added.Disjoint (u :: st.revOrder) := by
  have hu_mem : u ∈ st.queue := hq ▸ List.mem_cons_self
  refine ⟨fun x hx_rest hx_add => ?_, fun x hx_add hx_rev => ?_⟩
  · obtain ⟨hx_lt, hx_not_ts, hpos, _⟩ := (hadded x).mp hx_add
    have hzero :=
      (hinv.zero_iff x hx_lt hx_not_ts).mpr (Or.inl (hq ▸ List.mem_cons_of_mem u hx_rest))
    omega
  · obtain ⟨hx_lt, hx_not_ts, hpos, _⟩ := (hadded x).mp hx_add
    have hzero : st.inDeg.getD x 0 = 0 := by
      rcases List.mem_cons.mp hx_rev with rfl | hx_old
      · exact (hinv.zero_iff x hx_lt hx_not_ts).mpr (Or.inl hu_mem)
      · exact (hinv.zero_iff x hx_lt hx_not_ts).mpr (Or.inr hx_old)
    omega

/-- Preserves the `inDeg_eq` invariant of `KahnInv` when emitting `u` into `revOrder`. -/
private theorem kahnInv_step_inDeg_eq {adj : List (List ℕ)} {ts : List ℕ} {st : KahnState}
    {u : ℕ} {inDeg' : List ℕ} (hinv : KahnInv adj ts st) (hu_lt : u < adj.length)
    (hu_not_ts : u ∉ ts) (hu_not_rev : u ∉ st.revOrder)
    (hget' : ∀ w < adj.length, w ∉ ts →
      inDeg'.getD w 0 = st.inDeg.getD w 0 - (adj.getD u []).count w)
    (w : ℕ) (hw : w < adj.length) (hwt : w ∉ ts) :
    inDeg'.getD w 0 =
      ∑ x ∈ univ.filter (fun x : Fin adj.length => x.val ∉ ts ∧ x.val ∉ u :: st.revOrder),
        (adj.getD x.val []).count w := by
  let U := univ.filter fun x : Fin adj.length => x.val ∉ ts ∧ x.val ∉ st.revOrder
  have hu_in_U : (⟨u, hu_lt⟩ : Fin adj.length) ∈ U :=
    mem_filter.mpr ⟨mem_univ _, hu_not_ts, hu_not_rev⟩
  have hU_erase : (univ.filter fun x : Fin adj.length => x.val ∉ ts ∧ x.val ∉ u :: st.revOrder) =
      U.erase ⟨u, hu_lt⟩ := by
    ext x; simp only [U, mem_filter, mem_univ, true_and, mem_erase, List.mem_cons, not_or,
      ne_eq, Fin.ext_iff]; tauto
  rw [hget' w hw hwt, hinv.inDeg_eq w hw hwt]
  have hadd := add_sum_erase U (fun x : Fin adj.length => (adj.getD x.val []).count w) hu_in_U
  rw [← hU_erase] at hadd
  exact Nat.sub_eq_of_eq_add (hadd.symm.trans (Nat.add_comm _ _))

/-- One step of `kahnStep` preserves `KahnInv`. -/
private theorem kahnInv_step {adj : List (List ℕ)} {ts : List ℕ} {st : KahnState}
    (hinv : KahnInv adj ts st) : KahnInv adj ts (kahnStep adj ts st) := by
  cases hq : st.queue with
  | nil => simpa only [kahnStep, hq] using hinv
  | cons u rest =>
    have hu_mem : u ∈ st.queue := hq ▸ List.mem_cons_self
    obtain ⟨hu_lt, hu_not_ts⟩ := hinv.queue_mem u hu_mem
    have hu_not_rev : u ∉ st.revOrder := hinv.disjoint_qr hu_mem
    have hnodup_qr := List.nodup_cons.mp (hq ▸ hinv.queue_nodup)
    have hle : ∀ w < adj.length, w ∉ ts → (adj.getD u []).count w ≤ st.inDeg.getD w 0 :=
      fun w hw hwt => by
        rw [hinv.inDeg_eq w hw hwt]
        exact single_le_sum (f := fun x : Fin adj.length => (adj.getD x.val []).count w)
          (fun _ _ => Nat.zero_le _)
          (mem_filter.mpr ⟨mem_univ (⟨u, hu_lt⟩ : Fin adj.length), hu_not_ts, hu_not_rev⟩)
    obtain ⟨hlen', hget', added, hq_eq, hnodup_add, hadded⟩ :=
      kahnRelaxNeighbors_spec adj.length ts (adj.getD u []) st.inDeg rest hinv.inDeg_length hle
    have hstep : kahnStep adj ts st =
        { queue := rest ++ added
          inDeg := (kahnRelaxNeighbors adj.length ts (adj.getD u []) st.inDeg rest).1
          revOrder := u :: st.revOrder } := by simp only [kahnStep, hq, hq_eq]
    rw [hstep]
    obtain ⟨hrest_disj_add, hadd_disj_rev⟩ := kahnInv_step_added_disjoint hinv hq hadded
    refine ⟨hlen', ?_, ?_, List.nodup_append.mpr
      ⟨hnodup_qr.right, hnodup_add, fun a ha b hb hab => hrest_disj_add ha (hab ▸ hb)⟩,
      List.nodup_cons.mpr ⟨hu_not_rev, hinv.revOrder_nodup⟩, ?_,
      kahnInv_step_inDeg_eq hinv hu_lt hu_not_ts hu_not_rev hget',
      kahnInv_step_zero_iff hinv hq hget' hadded,
      List.pairwise_cons.mpr ⟨?_, hinv.pairwise_no_back⟩⟩
    · intro v hv
      rcases List.mem_append.mp hv with hv_r | hv_a
      · exact hinv.queue_mem v (hq ▸ List.mem_cons_of_mem u hv_r)
      · have h := (hadded v).mp hv_a; exact ⟨h.left, h.right.left⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv_old
      · exact ⟨hu_lt, hu_not_ts⟩
      · exact hinv.revOrder_mem v hv_old
    · intro x hx_q hx_r
      rcases List.mem_append.mp hx_q with hx_rest | hx_add
      · rcases List.mem_cons.mp hx_r with rfl | hx_old
        · exact hnodup_qr.left hx_rest
        · exact hinv.disjoint_qr (hq ▸ List.mem_cons_of_mem u hx_rest) hx_old
      · exact hadd_disj_rev hx_add hx_r
    · intro y hy hadj
      obtain ⟨hy_lt, hy_not_ts⟩ := hinv.revOrder_mem y hy
      have hzero := (hinv.zero_iff y hy_lt hy_not_ts).mpr (Or.inr hy)
      have hpos : 0 < (adj.getD u []).count y := List.count_pos_iff.mpr hadj
      have hle_y := hle y hy_lt hy_not_ts
      omega

/-- The finset of vertices in `st.revOrder` has cardinality `st.revOrder.length`. -/
private theorem card_filter_mem_revOrder {adj : List (List ℕ)} {ts : List ℕ} {st : KahnState}
    (hinv : KahnInv adj ts st) :
    (univ.filter fun u : Fin adj.length => u.val ∈ st.revOrder).card = st.revOrder.length := by
  have hbij : (univ.filter fun u : Fin adj.length => u.val ∈ st.revOrder).card =
      st.revOrder.toFinset.card := by
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx; exact List.mem_toFinset.mpr (mem_filter.mp hx).right
    · intro a _ b _ hab; exact Fin.ext hab
    · intro y hy
      have hylt := (hinv.revOrder_mem y (List.mem_toFinset.mp hy)).left
      exact ⟨⟨y, hylt⟩, mem_filter.mpr ⟨mem_univ _, List.mem_toFinset.mp hy⟩, rfl⟩
  rw [hbij, List.toFinset_card_of_nodup hinv.revOrder_nodup]

/-- When all non-terminals have been emitted into `st.revOrder`, the Kahn queue is empty. -/
private theorem kahn_queue_eq_nil_of_complete {adj : List (List ℕ)} {ts : List ℕ} {st : KahnState}
    (hinv : KahnInv adj ts st)
    (hlen : st.revOrder.length = (univ.filter fun u : Fin adj.length => u.val ∉ ts).card) :
    st.queue = [] := by
  set N := univ.filter fun u : Fin adj.length => u.val ∉ ts
  have hsub : (univ.filter fun u : Fin adj.length => u.val ∈ st.revOrder) ⊆ N := fun u hu =>
    mem_filter.mpr ⟨mem_univ _, (hinv.revOrder_mem u.val (mem_filter.mp hu).right).right⟩
  cases hq : st.queue with
  | nil => rfl
  | cons a rest =>
    exfalso
    have ha_mem := hinv.queue_mem a (hq ▸ List.mem_cons_self)
    have ha_not_rev : a ∉ st.revOrder := hinv.disjoint_qr (hq ▸ List.mem_cons_self)
    have hlt_card :
        (univ.filter fun u : Fin adj.length => u.val ∈ st.revOrder).card < N.card := by
      apply card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hsub, fun heq => ?_⟩
      have haN : (⟨a, ha_mem.left⟩ : Fin adj.length) ∈ N :=
        mem_filter.mpr ⟨mem_univ _, ha_mem.right⟩
      rw [← heq, mem_filter] at haN
      exact ha_not_rev haN.right
    have hcard_rev := card_filter_mem_revOrder hinv
    omega

/-- After `s` iterations of `kahnStep` on a DAG, `KahnInv` holds and `revOrder` has length
`min s |V \ T|`. -/
private theorem kahn_iterate_spec {adj : List (List ℕ)} {ts : List ℕ}
    (hacyc : (graphOf adj).IsAcyclic) (s : ℕ) :
    let st := (kahnStep adj ts)^[s] (initKahnState adj ts)
    KahnInv adj ts st ∧
      st.revOrder.length =
        min s (univ.filter fun u : Fin adj.length => u.val ∉ ts).card := by
  induction s with
  | zero =>
    refine ⟨kahnInv_init adj ts, by simp only [Function.iterate_zero, id_eq, initKahnState,
      List.length_nil, Nat.zero_min]⟩
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hinv, hlen⟩ := ih
    refine ⟨kahnInv_step hinv, ?_⟩
    set N := univ.filter fun u : Fin adj.length => u.val ∉ ts
    set st := (kahnStep adj ts)^[s] (initKahnState adj ts)
    have hcard_rev := card_filter_mem_revOrder hinv
    have hsub : (univ.filter fun u : Fin adj.length => u.val ∈ st.revOrder) ⊆ N := fun u hu =>
      mem_filter.mpr ⟨mem_univ _, (hinv.revOrder_mem u.val (mem_filter.mp hu).right).right⟩
    by_cases hlt : s < N.card
    · have hne_sdiff :
          (N \ univ.filter fun u : Fin adj.length => u.val ∈ st.revOrder).Nonempty := by
        rw [← card_pos, card_sdiff_of_subset hsub, hcard_rev]; omega
      have hrem : (univ.filter fun u : Fin adj.length =>
          u.val ∉ ts ∧ u.val ∉ st.revOrder).Nonempty := by
        obtain ⟨u, hu⟩ := hne_sdiff
        rw [mem_sdiff, mem_filter, mem_filter] at hu
        exact ⟨u, mem_filter.mpr ⟨mem_univ _, hu.left.right, fun h => hu.right ⟨mem_univ _, h⟩⟩⟩
      have hq_ne := kahn_queue_ne_nil hacyc hinv hrem
      cases hq : st.queue with
      | nil => exact absurd hq hq_ne
      | cons a rest => simp only [kahnStep, hq, List.length_cons]; omega
    · have hlen_eq : st.revOrder.length = N.card := by omega
      have hq_empty := kahn_queue_eq_nil_of_complete hinv hlen_eq
      simp only [kahnStep, hq_empty]; omega

/-- The non-terminal prefix computed by Kahn's algorithm on a DAG contains every non-terminal `< n`
exactly once and respects all non-terminal edges. -/
private theorem kahn_revOrder_complete {adj : List (List ℕ)} {ts : List ℕ}
    (hacyc : (graphOf adj).IsAcyclic) :
    let st := (kahnStep adj ts)^[adj.length] (initKahnState adj ts)
    st.revOrder.Nodup ∧
      (∀ v, v ∈ st.revOrder ↔ v < adj.length ∧ v ∉ ts) ∧
      st.revOrder.Pairwise (fun u y => y ∉ adj.getD u []) := by
  obtain ⟨hinv, hlen⟩ := kahn_iterate_spec (ts := ts) hacyc adj.length
  let st := (kahnStep adj ts)^[adj.length] (initKahnState adj ts)
  let N := univ.filter fun u : Fin adj.length => u.val ∉ ts
  have hN_le : N.card ≤ adj.length := by
    calc N.card ≤ (univ : Finset (Fin adj.length)).card := card_le_univ N
      _ = adj.length := by simp only [card_univ, Fintype.card_fin]
  have hlen_eq : st.revOrder.length = N.card := by rw [hlen, Nat.min_eq_right hN_le]
  have hcard_rev : (univ.filter fun u : Fin adj.length => u.val ∈ st.revOrder).card = N.card :=
    (card_filter_mem_revOrder hinv).trans hlen_eq
  have hsub : (univ.filter fun u : Fin adj.length => u.val ∈ st.revOrder) ⊆ N := fun u hu =>
    mem_filter.mpr ⟨mem_univ _, (hinv.revOrder_mem u.val (mem_filter.mp hu).right).right⟩
  have heq : (univ.filter fun u : Fin adj.length => u.val ∈ st.revOrder) = N :=
    eq_of_subset_of_card_le hsub (le_of_eq hcard_rev.symm)
  refine ⟨hinv.revOrder_nodup, fun v => ?_, hinv.pairwise_no_back⟩
  constructor
  · exact hinv.revOrder_mem v
  · rintro ⟨hv_lt, hv_not_ts⟩
    have hvN : (⟨v, hv_lt⟩ : Fin adj.length) ∈ N := mem_filter.mpr ⟨mem_univ _, hv_not_ts⟩
    rw [← heq, mem_filter] at hvN
    exact hvN.right

/-! ### Public specifications of `canonicalTopoOrder` and `nonTerminalInNeighbors` -/

/-- `canonicalTopoOrder adj ts` is duplicate-free and contains every vertex `< adj.length`
when `ts` is a duplicate-free list of vertices and `graphOf adj` is acyclic. -/
theorem canonicalTopoOrder_nodup_and_mem {adj : List (List ℕ)} {ts : List ℕ}
    (hnodup : ts.Nodup) (hts : ∀ t ∈ ts, t < adj.length)
    (hacyc : (graphOf adj).IsAcyclic) :
    (canonicalTopoOrder adj ts).Nodup ∧
      ∀ v, v ∈ canonicalTopoOrder adj ts ↔ v < adj.length := by
  obtain ⟨hrev_nodup, hrev_mem, _⟩ := kahn_revOrder_complete (ts := ts) hacyc
  have hdisj : ((kahnStep adj ts)^[adj.length] (initKahnState adj ts)).revOrder.reverse.Disjoint
      ts := by
    intro v hv1 hv2
    rw [List.mem_reverse] at hv1
    exact ((hrev_mem v).mp hv1).right hv2
  refine ⟨List.nodup_append.mpr ⟨List.nodup_reverse.mpr hrev_nodup, hnodup,
    fun a ha b hb hab => hdisj ha (hab ▸ hb)⟩, fun v => ?_⟩
  simp only [canonicalTopoOrder, List.mem_append, List.mem_reverse, hrev_mem]
  constructor
  · rintro (⟨hlt, _⟩ | hts_mem)
    · exact hlt
    · exact hts v hts_mem
  · intro hlt
    by_cases hvt : v ∈ ts
    · exact Or.inr hvt
    · exact Or.inl ⟨hlt, hvt⟩

/-- `canonicalTopoOrder adj ts` induces a `LinearOrder` on `Fin adj.length` via `idxOf`. -/
@[instance_reducible, expose] def canonicalLinearOrder {adj : List (List ℕ)} {ts : List ℕ}
    (hnodup : ts.Nodup) (hts : ∀ t ∈ ts, t < adj.length)
    (hacyc : (graphOf adj).IsAcyclic) : LinearOrder (Fin adj.length) :=
  LinearOrder.lift' (fun v : Fin adj.length => (canonicalTopoOrder adj ts).idxOf v.val)
    (fun a b hab => by
      have ha : a.val ∈ canonicalTopoOrder adj ts :=
        (canonicalTopoOrder_nodup_and_mem hnodup hts hacyc).right a.val |>.mpr a.isLt
      exact Fin.ext ((List.idxOf_inj ha).mp hab))

/-- The strict order of `canonicalLinearOrder` compares indices in `canonicalTopoOrder`. -/
theorem canonicalLinearOrder_lt_iff {adj : List (List ℕ)} {ts : List ℕ}
    (hnodup : ts.Nodup) (hts : ∀ t ∈ ts, t < adj.length)
    (hacyc : (graphOf adj).IsAcyclic) (a b : Fin adj.length) :
    @LT.lt (Fin adj.length) (canonicalLinearOrder hnodup hts hacyc).toLT a b ↔
      (canonicalTopoOrder adj ts).idxOf a.val < (canonicalTopoOrder adj ts).idxOf b.val :=
  Iff.rfl

/-- The non-strict order of `canonicalLinearOrder` compares indices in `canonicalTopoOrder`. -/
theorem canonicalLinearOrder_le_iff {adj : List (List ℕ)} {ts : List ℕ}
    (hnodup : ts.Nodup) (hts : ∀ t ∈ ts, t < adj.length)
    (hacyc : (graphOf adj).IsAcyclic) (a b : Fin adj.length) :
    @LE.le (Fin adj.length) (canonicalLinearOrder hnodup hts hacyc).toLE a b ↔
      (canonicalTopoOrder adj ts).idxOf a.val ≤ (canonicalTopoOrder adj ts).idxOf b.val :=
  Iff.rfl

/-- Every edge of `removeTerminalOutEdges (graphOf adj) T` goes forward in
`canonicalTopoOrder adj ts`. -/
private theorem canonicalTopoOrder_edge_lt {adj : List (List ℕ)} {ts : List ℕ}
    (hacyc : (graphOf adj).IsAcyclic) {v u : Fin adj.length}
    (hv_not_ts : v.val ∉ ts) (hvu : (graphOf adj).Adj v u) :
    (canonicalTopoOrder adj ts).idxOf v.val < (canonicalTopoOrder adj ts).idxOf u.val := by
  obtain ⟨_, hrev_mem, hpair⟩ := kahn_revOrder_complete (ts := ts) hacyc
  let pref := ((kahnStep adj ts)^[adj.length] (initKahnState adj ts)).revOrder.reverse
  have hpref_mem : ∀ w, w ∈ pref ↔ w < adj.length ∧ w ∉ ts := fun w => by
    simpa only [pref, List.mem_reverse] using hrev_mem w
  have hpref_pair : pref.Pairwise (fun y w => y ∉ adj.getD w []) := by
    simpa only [pref, List.pairwise_reverse] using hpair
  have hv_pref : v.val ∈ pref := (hpref_mem v.val).mpr ⟨v.isLt, hv_not_ts⟩
  change (pref ++ ts).idxOf v.val < (pref ++ ts).idxOf u.val -- unfold `canonicalTopoOrder`
  rw [List.idxOf_append_of_mem hv_pref]
  by_cases hu_ts : u.val ∈ ts
  · rw [List.idxOf_append_of_notMem (fun h => ((hpref_mem u.val).mp h).right hu_ts)]
    have hlt : pref.idxOf v.val < pref.length := List.idxOf_lt_length_of_mem hv_pref
    omega
  · have hu_pref : u.val ∈ pref := (hpref_mem u.val).mpr ⟨u.isLt, hu_ts⟩
    rw [List.idxOf_append_of_mem hu_pref]
    by_contra hnotlt
    rcases eq_or_lt_of_le (Nat.le_of_not_lt hnotlt) with heq | hlt
    · have huv : u.val = v.val := (List.idxOf_inj hu_pref).mp heq
      exact hacyc v (Relation.TransGen.single (by simpa only [graphOf, ← huv] using hvu))
    · have hi_u : pref.idxOf u.val < pref.length := List.idxOf_lt_length_of_mem hu_pref
      have hi_v : pref.idxOf v.val < pref.length := List.idxOf_lt_length_of_mem hv_pref
      have hrel := List.pairwise_iff_getElem.mp hpref_pair _ _ hi_u hi_v hlt
      rw [List.getElem_idxOf hi_u, List.getElem_idxOf hi_v] at hrel
      exact hrel hvu

/-- The linear order induced by `canonicalTopoOrder adj ts` is a canonical topological order
(Definition 6.2) of `removeTerminalOutEdges (graphOf adj) (terminalSetOf adj.length ts)`. -/
theorem canonicalTopoOrder_isCanonical {adj : List (List ℕ)} {ts : List ℕ}
    (hnodup : ts.Nodup) (hts : ∀ t ∈ ts, t < adj.length)
    (hacyc : (graphOf adj).IsAcyclic) :
    let T := terminalSetOf adj.length ts
    let tsFin : List (Fin adj.length) := ts.pmap (fun t ht => ⟨t, ht⟩) hts
    IsCanonicalTopoOrder (removeTerminalOutEdges (graphOf adj) T) T tsFin
      (canonicalLinearOrder hnodup hts hacyc) := by
  intro T tsFin
  obtain ⟨_, hrev_mem, _⟩ := kahn_revOrder_complete (ts := ts) hacyc
  let pref := ((kahnStep adj ts)^[adj.length] (initKahnState adj ts)).revOrder.reverse
  have hpref_mem : ∀ v, v ∈ pref ↔ v < adj.length ∧ v ∉ ts := fun v => by
    simpa only [pref, List.mem_reverse] using hrev_mem v
  have hord_eq : canonicalTopoOrder adj ts = pref ++ ts := rfl
  have hidx_ts : ∀ t ∈ ts, (pref ++ ts).idxOf t = pref.length + ts.idxOf t := fun t ht =>
    List.idxOf_append_of_notMem (fun h => ((hpref_mem t).mp h).right ht)
  refine ⟨?_, ?_, ?_⟩
  · intro v u ⟨hvT, hvu⟩
    rw [canonicalLinearOrder_lt_iff]
    have hv_not_ts : v.val ∉ ts := by
      simpa only [T, terminalSetOf, mem_filter, mem_univ, true_and] using hvT
    exact canonicalTopoOrder_edge_lt hacyc hv_not_ts hvu
  · intro v t hvT htT
    rw [canonicalLinearOrder_lt_iff, hord_eq]
    have hv_not_ts : v.val ∉ ts := by
      simpa only [T, terminalSetOf, mem_filter, mem_univ, true_and] using hvT
    have ht_ts : t.val ∈ ts := by
      simpa only [T, terminalSetOf, mem_filter, mem_univ, true_and] using htT
    have hv_pref : v.val ∈ pref := (hpref_mem v.val).mpr ⟨v.isLt, hv_not_ts⟩
    rw [List.idxOf_append_of_mem hv_pref, hidx_ts t.val ht_ts]
    have hlt : pref.idxOf v.val < pref.length := List.idxOf_lt_length_of_mem hv_pref
    omega
  · intro i j hi hj hij
    rw [canonicalLinearOrder_lt_iff, hord_eq]
    have hi' : i < ts.length := by simpa only [tsFin, List.length_pmap] using hi
    have hj' : j < ts.length := by simpa only [tsFin, List.length_pmap] using hj
    have hvi : (tsFin[i]).val = ts[i] := by simp only [tsFin, List.getElem_pmap]
    have hvj : (tsFin[j]).val = ts[j] := by simp only [tsFin, List.getElem_pmap]
    rw [hvi, hvj, hidx_ts ts[i] (List.getElem_mem hi'), hidx_ts ts[j] (List.getElem_mem hj'),
      hnodup.idxOf_getElem i hi', hnodup.idxOf_getElem j hj']
    omega

/-! ### Specification of `nonTerminalInNeighbors` -/

/-- Inner `foldl` invariant for `nonTerminalInNeighbors`. -/
private theorem inNeighbors_inner_foldl (n u : ℕ) (l : List ℕ) :
    ∀ acc : List (List ℕ), acc.length = n →
      let res := l.foldl (fun acc' v =>
        if v < n then acc'.set v (u :: acc'.getD v []) else acc') acc
      res.length = n ∧
        ∀ v < n, ∀ x, x ∈ res.getD v [] ↔ x ∈ acc.getD v [] ∨ (x = u ∧ v ∈ l) := by
  induction l with
  | nil =>
    intro acc hlen
    refine ⟨hlen, fun v _ x => ?_⟩
    simp only [List.foldl_nil, List.not_mem_nil, and_false, or_false]
  | cons a rest ih =>
    intro acc hlen
    dsimp only [List.foldl_cons]
    by_cases ha : a < n
    · simp only [ha, ↓reduceIte]
      have hlen' : (acc.set a (u :: acc.getD a [])).length = n := by rw [List.length_set, hlen]
      obtain ⟨hres_len, hres_mem⟩ := ih (acc.set a (u :: acc.getD a [])) hlen'
      refine ⟨hres_len, fun v hv x => ?_⟩
      rw [hres_mem v hv x]
      by_cases hva : v = a
      · subst hva
        simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self (hlen ▸ hv),
          Option.getD_some, List.mem_cons, true_or, and_true]
        tauto
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hva),
          List.mem_cons, hva, false_or]
    · simp only [ha, ↓reduceIte]
      obtain ⟨hres_len, hres_mem⟩ := ih acc hlen
      refine ⟨hres_len, fun v hv x => ?_⟩
      rw [hres_mem v hv x]
      have hva : v ≠ a := fun h => ha (h ▸ hv)
      simp only [List.mem_cons, hva, false_or]

/-- Prefix invariant for `nonTerminalInNeighbors` over `List.range k`. -/
private theorem inNeighbors_outer_foldl (adj : List (List ℕ)) (ts : List ℕ) :
    ∀ k ≤ adj.length,
      let res := (List.range k).foldl (fun acc u =>
        if ts.contains u then acc
        else (adj.getD u []).foldl (fun acc' v =>
          if v < adj.length then acc'.set v (u :: acc'.getD v []) else acc') acc)
        (List.replicate adj.length [])
      res.length = adj.length ∧
        ∀ v < adj.length, ∀ x, x ∈ res.getD v [] ↔ x < k ∧ x ∉ ts ∧ v ∈ adj.getD x [] := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨List.length_replicate, fun v hv x => ?_⟩
    simp only [List.range_zero, List.foldl_nil, List.getD_eq_getElem?_getD,
      List.getElem?_replicate, hv, ↓reduceIte, Option.getD_some, List.not_mem_nil,
      Nat.not_lt_zero, false_and]
  | succ k ih =>
    intro hk
    obtain ⟨hlen, hmem⟩ := ih (Nat.le_of_succ_le hk)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hkt : ts.contains k
    · simp only [hkt, ↓reduceIte]
      refine ⟨hlen, fun v hv x => ?_⟩
      rw [hmem v hv x]
      constructor
      · intro ⟨h1, h2, h3⟩; exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩
      · intro ⟨h1, h2, h3⟩
        refine ⟨lt_of_le_of_ne (Nat.le_of_lt_succ h1) ?_, h2, h3⟩
        intro heq; exact h2 (heq ▸ List.contains_iff_mem.mp hkt)
    · simp only [hkt, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hlen', hmem'⟩ := inNeighbors_inner_foldl adj.length k (adj.getD k []) _ hlen
      refine ⟨hlen', fun v hv x => ?_⟩
      rw [hmem' v hv x, hmem v hv x]
      have hk_not_ts : k ∉ ts := fun hmem => hkt (List.contains_iff_mem.mpr hmem)
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨hxk, h3⟩)
        · exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩
        · exact ⟨hxk ▸ Nat.lt_succ_self k, hxk ▸ hk_not_ts, hxk ▸ h3⟩
      · rintro ⟨h1, h2, h3⟩
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ h1) with rfl | hlt
        · exact Or.inr ⟨rfl, h3⟩
        · exact Or.inl ⟨hlt, h2, h3⟩

/-- Specification of `nonTerminalInNeighbors`: it has length `adj.length`, and for every
`v < adj.length`, `u ∈ (nonTerminalInNeighbors adj ts).getD v []` if and only if `u < adj.length`,
`u ∉ ts`, and `v ∈ adj.getD u []`. -/
theorem nonTerminalInNeighbors_spec (adj : List (List ℕ)) (ts : List ℕ) :
    (nonTerminalInNeighbors adj ts).length = adj.length ∧
      ∀ v < adj.length, ∀ u,
        u ∈ (nonTerminalInNeighbors adj ts).getD v [] ↔
          u < adj.length ∧ u ∉ ts ∧ v ∈ adj.getD u [] :=
  inNeighbors_outer_foldl adj ts adj.length le_rfl

end Papers.arxiv_2608_30945

end
