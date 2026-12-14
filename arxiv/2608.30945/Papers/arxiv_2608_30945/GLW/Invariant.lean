/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Algorithm.GLWeightedPartition
public import Papers.arxiv_2608_30945.Bridge.LiveGraph
public import Papers.arxiv_2608_30945.Bridge.Output
public import Papers.arxiv_2608_30945.Statement.Main
import Mathlib.Data.List.Nodup
import Papers.arxiv_2608_30945.Bridge.Iso
import Papers.arxiv_2608_30945.Bridge.Normalize

/-!
# Run invariant of `GLWeightedPartition`

Defines the state invariant `GLWInv` maintained across iterations of `Algorithm.GLWState.step`
during the run of `GLWeightedPartition` (Algorithm 4), the step measure `glwMeasure`, and the
partial non-terminal weight `assignedWeight`.

This file proves:
* `GLWInv.initial`: `Algorithm.initialWState I` satisfies `GLWInv I` for any valid weighted
  instance `I` satisfying the Flow-Essential Split-Assignment Condition.
* `GLWInv.toIsWeightedPartition`: when `S.alive = []`, `S.part` describes a valid weighted
  partition (`IsWeightedPartition`).
* Shared helper lemmas for edge-count bounds (`numEdges_*`), path extension (`GLWInv.prependPath`),
  and partial weight updates (`assignedWeight_*`).
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

section BasicHelpers

/-- Total weight of dead non-terminals already assigned to terminal `t` in state `S`. -/
@[expose] def glwAssignedWeight (I : WeightedInstance) (S : Algorithm.GLWState) (t : ℕ) : ℕ :=
  (((List.range I.n).filter fun v =>
      v ∉ S.alive ∧ v ∉ I.terminals ∧ S.part.getD v 0 = t).map
    fun v => I.weights.getD v 0).sum

/-- The termination measure `|V(G)| + |E(G)|` of a `GLWState` (proof of Theorem 4). -/
@[expose] def glwMeasure (S : Algorithm.GLWState) : ℕ :=
  S.alive.length + Algorithm.numEdges S.adj

/-- Pointwise congruence for `IsSplitAssignmentWitness` on capacities and weights. -/
theorem isSplitAssignmentWitness_congr {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {T : Finset V} {c c' w w' : V → ℕ} {α : V → V → ℕ}
    (hc : ∀ t ∈ T, c t = c' t) (hw : ∀ v, v ∉ T → w v = w' v)
    (h : IsSplitAssignmentWitness G T c w α) :
    IsSplitAssignmentWitness G T c' w' α where
  isSplitAssignment v hv := by
    rw [← hw v hv]
    exact h.isSplitAssignment v hv
  isEssential := h.isEssential
  sum_le t ht := by
    rw [← hc t ht]
    exact h.sum_le t ht

/-- Pointwise congruence for `SatisfiesSplitAssignmentCondition` on capacities and weights. -/
theorem satisfiesSplitAssignmentCondition_congr {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {T : Finset V} {c c' w w' : V → ℕ}
    (hc : ∀ t ∈ T, c t = c' t) (hw : ∀ v, v ∉ T → w v = w' v)
    (h : SatisfiesSplitAssignmentCondition G T c w) :
    SatisfiesSplitAssignmentCondition G T c' w' :=
  let ⟨α, hα⟩ := h
  ⟨α, isSplitAssignmentWitness_congr hc hw hα⟩

/-- `foldr max 0` is an upper bound for every element of a list of natural numbers. -/
private lemma le_foldr_max : ∀ (l : List ℕ) {a : ℕ}, a ∈ l → a ≤ l.foldr max 0
  | [], _, h => absurd h List.not_mem_nil
  | x :: xs, a, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | hxs
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_foldr_max xs hxs) (Nat.le_max_right _ _)

/-- Every non-terminal's weight is at most `listMaxWeight`. -/
theorem weight_le_listMaxWeight (I : WeightedInstance) {v : ℕ} (hv : v < I.n)
    (hvT : v ∉ I.terminals) :
    I.weights.getD v 0 ≤ listMaxWeight I.n I.terminals I.weights := by
  apply le_foldr_max
  refine List.mem_map.mpr ⟨v, ?_, rfl⟩
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hv, decide_eq_true hvT⟩

/-- If `listMaxWeight = 0` under `HasPositiveWeights I`, then every vertex `< I.n` is a
terminal. -/
theorem mem_terminals_of_listMaxWeight_eq_zero {I : WeightedInstance}
    (hpos : HasPositiveWeights I) (hzero : listMaxWeight I.n I.terminals I.weights = 0)
    {v : ℕ} (hv : v < I.n) : v ∈ I.terminals := by
  by_contra hvT
  have hle := weight_le_listMaxWeight I hv hvT
  have hgt : 0 < I.weights.getD v 0 := by
    have hnot : (⟨v, hv⟩ : Fin I.n) ∉ I.terminalSet := by
      rw [WeightedInstance.terminalSet, mem_terminalSetOf]
      exact hvT
    exact hpos ⟨v, hv⟩ hnot
  omega

/-- Congruence for `glwAssignedWeight` when dead non-terminals assigned to `t` agree. -/
theorem glwAssignedWeight_congr {I : WeightedInstance} {S S' : Algorithm.GLWState} {t : ℕ}
    (h : ∀ v < I.n, v ∉ I.terminals →
      ((v ∉ S'.alive ∧ S'.part.getD v 0 = t) ↔ (v ∉ S.alive ∧ S.part.getD v 0 = t))) :
    glwAssignedWeight I S' t = glwAssignedWeight I S t := by
  unfold glwAssignedWeight
  congr 2
  refine List.filter_congr fun v hv => ?_
  have hvlt : v < I.n := List.mem_range.mp hv
  by_cases hvT : v ∈ I.terminals
  · simp only [hvT, not_true_eq_false, false_and, and_false, decide_false]
  · simp only [hvT, not_false_eq_true, true_and, decide_eq_decide]
    exact h v hvlt hvT

/-- Helper: adding one extra element to a filtered list sum on a `Nodup` list. -/
private lemma sum_map_filter_add_one {l : List ℕ} (hnd : l.Nodup) {p : ℕ} (hp : p ∈ l)
    (P Q : ℕ → Bool) (f : ℕ → ℕ)
    (hP : P p = false) (hQ : Q p = true)
    (heq : ∀ x ∈ l, x ≠ p → Q x = P x) :
    ((l.filter Q).map f).sum = ((l.filter P).map f).sum + f p := by
  induction l with
  | nil => exact absurd hp List.not_mem_nil
  | cons a xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha_not, hxs_nd⟩
    rcases List.mem_cons.mp hp with rfl | hp_xs
    · have htail : xs.filter Q = xs.filter P := List.filter_congr fun x hx =>
        heq x (List.mem_cons_of_mem p hx) (fun h => ha_not (h ▸ hx))
      simp only [List.filter_cons, hP, hQ, Bool.false_eq_true, ↓reduceIte, htail,
        List.map_cons, List.sum_cons]
      omega
    · have hap : a ≠ p := fun h => ha_not (h ▸ hp_xs)
      have ha_eq : Q a = P a := heq a List.mem_cons_self hap
      have hrec := ih hxs_nd hp_xs (fun x hx hne => heq x (List.mem_cons_of_mem a hx) hne)
      simp only [List.filter_cons, ha_eq]
      cases P a
      · simpa only [Bool.false_eq_true, ↓reduceIte] using hrec
      · simp only [↓reduceIte, List.map_cons, List.sum_cons, hrec]
        omega

/-- Moving a single non-terminal `p` from alive to dead and assigning it to `t` increases
`glwAssignedWeight I · t` by `I.weights.getD p 0`. -/
theorem glwAssignedWeight_add_one {I : WeightedInstance} {S S' : Algorithm.GLWState} {p t : ℕ}
    (hp_lt : p < I.n) (hp_notT : p ∉ I.terminals) (hp_alive : p ∈ S.alive)
    (hp_dead : p ∉ S'.alive) (hp_part : S'.part.getD p 0 = t)
    (hother : ∀ v < I.n, v ∉ I.terminals → v ≠ p →
      ((v ∉ S'.alive ∧ S'.part.getD v 0 = t) ↔ (v ∉ S.alive ∧ S.part.getD v 0 = t))) :
    glwAssignedWeight I S' t = glwAssignedWeight I S t + I.weights.getD p 0 := by
  unfold glwAssignedWeight
  refine sum_map_filter_add_one List.nodup_range (List.mem_range.mpr hp_lt) _ _ _ ?_ ?_ ?_
  · simp only [hp_alive, not_true_eq_false, false_and, decide_false]
  · simp only [hp_dead, hp_notT, hp_part, not_false_eq_true, and_self, decide_true]
  · intro x hx hne
    have hxlt : x < I.n := List.mem_range.mp hx
    by_cases hxT : x ∈ I.terminals
    · simp only [hxT, not_true_eq_false, false_and, and_false, decide_false]
    · simp only [hxT, not_false_eq_true, true_and, decide_eq_decide]
      exact hother x hxlt hxT hne

/-- When `S.alive = []`, `glwAssignedWeight` coincides with `listPartWeight`. -/
theorem glwAssignedWeight_eq_listPartWeight {I : WeightedInstance} {S : Algorithm.GLWState}
    (hempty : S.alive = []) (t : ℕ) :
    glwAssignedWeight I S t = listPartWeight I.n I.terminals I.weights S.part t := by
  unfold glwAssignedWeight listPartWeight
  congr 2
  refine List.filter_congr fun v _ => ?_
  simp only [hempty, List.not_mem_nil, not_false_eq_true, true_and, and_comm]

/-- When all vertices are alive (`S.alive = List.range I.n`), `glwAssignedWeight` is zero. -/
theorem glwAssignedWeight_eq_zero_of_range {I : WeightedInstance} {S : Algorithm.GLWState}
    (hrange : S.alive = List.range I.n) (t : ℕ) :
    glwAssignedWeight I S t = 0 := by
  unfold glwAssignedWeight
  have hnil : ((List.range I.n).filter fun v =>
      v ∉ S.alive ∧ v ∉ I.terminals ∧ S.part.getD v 0 = t) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    rw [hrange]
    simp only [hv, not_true_eq_false, false_and, decide_false, Bool.false_eq_true,
      not_false_eq_true]
  rw [hnil, List.map_nil, List.sum_nil]

end BasicHelpers

section NumEdges

/-- Helper: mapping a list of lists with non-increasing row lengths does not increase `numEdges`. -/
private lemma sum_map_length_le_of_forall₂ {xs ys : List (List ℕ)}
    (h : List.Forall₂ (fun a b => a.length ≤ b.length) xs ys) :
    Algorithm.numEdges xs ≤ Algorithm.numEdges ys := by
  induction h with
  | nil => exact Nat.le_refl 0
  | cons hab _ ih =>
    simp only [Algorithm.numEdges, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- Deleting a set of vertices does not increase `numEdges`. -/
theorem numEdges_deleteVertices_le (adj : List (List ℕ)) (xs : List ℕ) :
    Algorithm.numEdges (Algorithm.deleteVertices adj xs) ≤ Algorithm.numEdges adj := by
  unfold Algorithm.deleteVertices
  refine sum_map_length_le_of_forall₂ ?_
  refine List.forall₂_iff_get.mpr ⟨List.length_mapIdx, fun i hi _ => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_mapIdx]
  split_ifs
  · exact Nat.zero_le _
  · exact List.length_filter_le _ _

end NumEdges

section Invariant

/-- The invariant maintained by every state `S` reached during `GLWeightedPartition` on a valid
weighted instance `I`. -/
structure GLWInv (I : WeightedInstance) (S : Algorithm.GLWState) : Prop where
  /-- The adjacency list keeps length `I.n`. -/
  adj_len : S.adj.length = I.n
  /-- The weight list is unchanged from `I`. -/
  weights_eq : S.weights = I.weights
  /-- The partition list keeps length `I.n`. -/
  part_len : S.part.length = I.n
  /-- The list of live vertices has no duplicates. -/
  alive_nodup : S.alive.Nodup
  /-- Every live vertex is `< I.n`. -/
  alive_lt : ∀ v ∈ S.alive, v < I.n
  /-- The list of live terminals has no duplicates. -/
  terminals_nodup : S.terminals.Nodup
  /-- Every live terminal is alive. -/
  terminals_sub_alive : ∀ t ∈ S.terminals, t ∈ S.alive
  /-- Among live vertices, being a live terminal coincides with being an original terminal. -/
  terminals_iff_orig : ∀ v ∈ S.alive, v ∈ S.terminals ↔ v ∈ I.terminals
  /-- There is one residual capacity per live terminal. -/
  capacities_len : S.capacities.length = S.terminals.length
  /-- Dead vertices have empty rows and never appear in any row. -/
  isLiveAdj : IsLiveAdj S.adj S.alive
  /-- The current graph is normalized with respect to `S.terminals`. -/
  isNormalized : IsNormalized S.adj S.terminals
  /-- The live subgraph satisfies the Flow-Essential Split-Assignment Condition. -/
  split_cond : SatisfiesSplitAssignmentCondition (liveGraph S.adj S.alive)
    (liveTerminalSet S.adj S.alive S.terminals)
    (fun v => capacityOf S.terminals S.capacities v.1)
    (fun v => S.weights.getD v.1 0)
  /-- Every edge `(u, v)` of the current graph lifts to an original edge of `I.adj`: directly if
  `v` is a non-terminal, or to `v` or a dead vertex already assigned to `v` if `v` is a
  terminal. -/
  edge_lift : ∀ u v, u < I.n → v < I.n → v ∈ S.adj.getD u [] →
    (v ∉ S.terminals → v ∈ I.adj.getD u []) ∧
    (v ∈ S.terminals → ∃ w < I.n, w ∈ I.adj.getD u [] ∧
      (w = v ∨ (w ∉ S.alive ∧ S.part.getD w 0 = v)))
  /-- Every dead vertex has been assigned to an original terminal. -/
  part_mem_orig : ∀ u < I.n, u ∉ S.alive → S.part.getD u 0 ∈ I.terminals
  /-- Every dead original terminal is assigned to itself. -/
  part_dead_term_self : ∀ t ∈ I.terminals, t ∉ S.alive → S.part.getD t 0 = t
  /-- Every dead vertex `u` has a simple directed path in `I.adj` to its assigned terminal `t`,
  using only `t` and dead vertices assigned to `t`. -/
  part_connected : ∀ u < I.n, u ∉ S.alive →
    let t := S.part.getD u 0
    ∃ p : List ℕ, p.Nodup ∧ p.head? = some u ∧ p.getLast? = some t ∧
      p.IsChain (fun a b => b ∈ I.adj.getD a []) ∧
      ∀ x ∈ p, x < I.n ∧ (x = t ∨ (x ∉ S.alive ∧ S.part.getD x 0 = t))
  /-- For every live terminal `t`, the already-assigned non-terminal weight plus the residual
  capacity equals the original capacity of `t`. -/
  live_weight_eq : ∀ t ∈ S.terminals,
    glwAssignedWeight I S t + S.capacities.getD (S.terminals.idxOf t) 0 =
      I.capacities.getD (I.terminals.idxOf t) 0
  /-- For every removed original terminal `t`, its assigned non-terminal weight satisfies the
  weighted bound `c_t + w_max - 1`. -/
  dead_weight_le : ∀ t ∈ I.terminals, t ∉ S.terminals →
    glwAssignedWeight I S t ≤
      I.capacities.getD (I.terminals.idxOf t) 0 + listMaxWeight I.n I.terminals I.weights - 1

/-- Every live terminal is an original terminal. -/
theorem GLWInv.terminals_sub_orig {I : WeightedInstance} {S : Algorithm.GLWState}
    (h : GLWInv I S) {t : ℕ} (ht : t ∈ S.terminals) : t ∈ I.terminals :=
  (h.terminals_iff_orig t (h.terminals_sub_alive t ht)).mp ht

/-- Every live terminal is `< S.adj.length`. -/
theorem GLWInv.terminals_lt {I : WeightedInstance} {S : Algorithm.GLWState}
    (h : GLWInv I S) {t : ℕ} (ht : t ∈ S.terminals) : t < S.adj.length :=
  h.adj_len.symm ▸ h.alive_lt t (h.terminals_sub_alive t ht)

/-- Prepending a live non-terminal `p` along a current arc `(p, t)` to `t ∈ S.terminals` builds a
simple path in `I.adj` from `p` to `t` valid in any successor state `S'` where `p` becomes dead
with `part'[p] = t` and previously dead vertices keep their assignments. -/
theorem GLWInv.prependPath {I : WeightedInstance} {S S' : Algorithm.GLWState}
    (h : GLWInv I S) {p t : ℕ} (hp_alive : p ∈ S.alive) (hp_notT : p ∉ S.terminals)
    (ht_mem : t ∈ S.terminals) (hadj : t ∈ S.adj.getD p [])
    (halive_sub : ∀ x ∈ S'.alive, x ∈ S.alive)
    (hp_dead' : p ∉ S'.alive) (hp_part' : S'.part.getD p 0 = t)
    (hpart_dead : ∀ x < I.n, x ∉ S.alive → S'.part.getD x 0 = S.part.getD x 0) :
    ∃ q : List ℕ, q.Nodup ∧ q.head? = some p ∧ q.getLast? = some t ∧
      q.IsChain (fun a b => b ∈ I.adj.getD a []) ∧
      ∀ x ∈ q, x < I.n ∧ (x = t ∨ (x ∉ S'.alive ∧ S'.part.getD x 0 = t)) := by
  have hp_lt : p < I.n := h.alive_lt p hp_alive
  have ht_lt : t < I.n := h.alive_lt t (h.terminals_sub_alive t ht_mem)
  have hpt_ne : p ≠ t := fun heq => hp_notT (heq ▸ ht_mem)
  obtain ⟨w, hw_lt, hw_adj, hw_case⟩ := (h.edge_lift p t hp_lt ht_lt hadj).2 ht_mem
  rcases hw_case with rfl | ⟨hw_dead, hw_part⟩
  · refine ⟨[p, w], ?_, rfl, rfl, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      exact hpt_ne
    · exact List.isChain_cons_cons.mpr ⟨hw_adj, List.isChain_singleton _⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨hp_lt, Or.inr ⟨hp_dead', hp_part'⟩⟩
      · rw [List.mem_singleton.mp hx']
        exact ⟨ht_lt, Or.inl rfl⟩
  · obtain ⟨r, hr_nd, hr_head, hr_last, hr_chain, hr_mem⟩ := h.part_connected w hw_lt hw_dead
    rw [hw_part] at hr_last hr_mem
    have hp_not_r : p ∉ r := by
      intro hpr
      rcases (hr_mem p hpr).2 with rfl | ⟨hp_dead, _⟩
      · exact hpt_ne rfl
      · exact hp_dead hp_alive
    have hr_ne : r ≠ [] := by
      intro hnil
      simp only [hnil, List.head?_nil, reduceCtorEq] at hr_head
    refine ⟨p :: r, List.nodup_cons.mpr ⟨hp_not_r, hr_nd⟩, rfl, ?_, ?_, ?_⟩
    · rw [List.getLast?_cons_of_ne_nil hr_ne]
      exact hr_last
    · cases r with
      | nil => exact absurd rfl hr_ne
      | cons a rest =>
        simp only [List.head?_cons, Option.some.injEq] at hr_head
        subst hr_head
        exact List.isChain_cons_cons.mpr ⟨hw_adj, hr_chain⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact ⟨hp_lt, Or.inr ⟨hp_dead', hp_part'⟩⟩
      · obtain ⟨hx_lt, hx_case⟩ := hr_mem x hxr
        refine ⟨hx_lt, ?_⟩
        rcases hx_case with rfl | ⟨hx_dead, hx_part⟩
        · exact Or.inl rfl
        · refine Or.inr ⟨fun hx' => hx_dead (halive_sub x hx'), ?_⟩
          rw [hpart_dead x hx_lt hx_dead, hx_part]

/-- Helper: transporting `SatisfiesSplitAssignmentCondition` to `initialWState I`. -/
private lemma initial_splitCond {I : WeightedInstance}
    (hsplit : SatisfiesSplitAssignmentCondition I.graph I.terminalSet I.capacity I.weight) :
    let S := Algorithm.initialWState I
    SatisfiesSplitAssignmentCondition (liveGraph S.adj S.alive)
      (liveTerminalSet S.adj S.alive S.terminals)
      (fun v => capacityOf S.terminals S.capacities v.1)
      (fun v => S.weights.getD v.1 0) := by
  obtain ⟨α, hα⟩ := hsplit
  have hnorm : IsSplitAssignmentWitness (graphOf (Algorithm.normalize I.adj I.terminals))
      (terminalSetOf (Algorithm.normalize I.adj I.terminals).length I.terminals)
      (fun v => I.capacity (v.cast (normalize_length I.adj I.terminals)))
      (fun v => I.weight (v.cast (normalize_length I.adj I.terminals)))
      (fun u v => α (u.cast (normalize_length I.adj I.terminals))
        (v.cast (normalize_length I.adj I.terminals))) :=
    (isSplitAssignmentWitness_graphOf_normalize_iff I.adj I.terminals I.capacity I.weight α).mpr hα
  have hnorm_sat : SatisfiesSplitAssignmentCondition
      (graphOf (Algorithm.normalize I.adj I.terminals))
      (terminalSetOf (Algorithm.normalize I.adj I.terminals).length I.terminals)
      (fun v => capacityOf I.terminals I.capacities v)
      (fun v => I.weights.getD v 0) :=
    ⟨_, isSplitAssignmentWitness_congr (fun _ _ => rfl) (fun _ _ => rfl) hnorm⟩
  let e := liveGraphRangeIso (Algorithm.normalize I.adj I.terminals)
  have hTmap : (liveTerminalSet (Algorithm.normalize I.adj I.terminals)
      (List.range (Algorithm.normalize I.adj I.terminals).length) I.terminals).map
      e.toEquiv.toEmbedding =
      terminalSetOf (Algorithm.normalize I.adj I.terminals).length I.terminals := by
    ext v
    simp only [Finset.mem_map, liveTerminalSet, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_terminalSetOf, e, liveGraphRangeIso, Equiv.coe_fn_mk, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨x, hx, hxv⟩ => hxv ▸ hx, fun hv => ⟨⟨v, List.mem_range.mpr v.2⟩, hv, rfl⟩⟩
  have hlive : ∀ m, (Algorithm.normalize I.adj I.terminals).length = m →
      SatisfiesSplitAssignmentCondition
        (liveGraph (Algorithm.normalize I.adj I.terminals) (List.range m))
        (liveTerminalSet (Algorithm.normalize I.adj I.terminals) (List.range m) I.terminals)
        (fun v => capacityOf I.terminals I.capacities v.1)
        (fun v => I.weights.getD v.1 0) := by
    rintro m rfl
    refine (satisfiesSplitAssignmentCondition_map_iff e _ _ _).mp ?_
    rw [hTmap]
    exact satisfiesSplitAssignmentCondition_congr (fun _ _ => rfl) (fun _ _ => rfl) hnorm_sat
  exact hlive I.n (normalize_length I.adj I.terminals)

/-- The initial state `Algorithm.initialWState I` satisfies `GLWInv I`. -/
theorem GLWInv.initial {I : WeightedInstance} (hval : I.IsValid)
    (hsplit : SatisfiesSplitAssignmentCondition I.graph I.terminalSet I.capacity I.weight) :
    GLWInv I (Algorithm.initialWState I) where
  adj_len := normalize_length I.adj I.terminals
  weights_eq := rfl
  part_len := List.length_replicate
  alive_nodup := List.nodup_range
  alive_lt v hv := List.mem_range.mp hv
  terminals_nodup := hval.data.terminals_nodup
  terminals_sub_alive t ht := List.mem_range.mpr (hval.data.terminals_lt t ht)
  terminals_iff_orig _ _ := Iff.rfl
  capacities_len := hval.data.capacities_length
  isLiveAdj := by
    dsimp only [Algorithm.initialWState]
    exact isLiveAdj_normalize_range I.adj I.terminals
  isNormalized := isNormalized_normalize I.adj I.terminals
  split_cond := initial_splitCond hsplit
  edge_lift u v hu _ huv := by
    dsimp only [Algorithm.initialWState] at huv
    rw [normalize_getD I.adj I.terminals hu] at huv
    split_ifs at huv with huT
    · exact absurd huv List.not_mem_nil
    · have hv_mem : v ∈ I.adj.getD u [] :=
        (List.mem_filter.mp ((List.mem_eraseDups).mp huv)).1
      exact ⟨fun _ => hv_mem, fun _ => ⟨v, hval.data.adj_lt _
        (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
          exact List.getElem_mem hu) v hv_mem, hv_mem, Or.inl rfl⟩⟩
  part_mem_orig u hu hnot := absurd (List.mem_range.mpr hu) hnot
  part_dead_term_self t ht hnot :=
    absurd (List.mem_range.mpr (hval.data.terminals_lt t ht)) hnot
  part_connected u hu hnot := absurd (List.mem_range.mpr hu) hnot
  live_weight_eq t _ := by
    rw [glwAssignedWeight_eq_zero_of_range rfl t, Nat.zero_add]
    rfl
  dead_weight_le t ht hnot := absurd ht hnot

/-- When `S.alive = []`, `GLWInv I S` yields `describesPartition` and `IsWeightedPartition` for
`partitionOf I.n S.part`. -/
theorem GLWInv.toIsWeightedPartition {I : WeightedInstance} {S : Algorithm.GLWState}
    (hval : I.IsValid) (h : GLWInv I S) (hempty : S.alive = []) :
    describesPartition S.part (partitionOf I.n S.part) ∧
      IsWeightedPartition I (partitionOf I.n S.part) := by
  have hmem_ts : ∀ a ∈ S.part, a ∈ I.terminals := by
    intro a ha
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem ha
    have hult : u < I.n := h.part_len ▸ hu
    have hget : S.part[u] = S.part.getD u 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
    rw [hget]
    exact h.part_mem_orig u hult (by rw [hempty]; exact List.not_mem_nil)
  have hlt : ∀ a ∈ S.part, a < I.n := fun a ha => hval.data.terminals_lt a (hmem_ts a ha)
  have hlist_conn : IsListConnectedPartition I.adj I.terminals S.part := by
    refine ⟨h.part_len, hmem_ts, ?_, ?_⟩
    · intro t ht
      exact h.part_dead_term_self t ht (by rw [hempty]; exact List.not_mem_nil)
    · intro t ht u hu hut
      obtain ⟨p, hnd, hhead, hlast, hchain, hpmem⟩ :=
        h.part_connected u hu (by rw [hempty]; exact List.not_mem_nil)
      rw [hut] at hlast hpmem
      refine ⟨p, hnd, hhead, hlast, hchain, fun x hx => ?_⟩
      obtain ⟨hxlt, hxcase⟩ := hpmem x hx
      refine ⟨hxlt, ?_⟩
      rcases hxcase with rfl | ⟨_, hxpart⟩
      · exact h.part_dead_term_self x ht (by rw [hempty]; exact List.not_mem_nil)
      · exact hxpart
  have hconn : IsConnectedPartition I.graph I.terminalSet (partitionOf I.n S.part) :=
    isConnectedPartition_partitionOf hval.data.terminals_lt hlist_conn
  have hwt : ∀ t ∈ I.terminals,
      listPartWeight I.n I.terminals I.weights S.part t ≤
        I.capacities.getD (I.terminals.idxOf t) 0 +
          listMaxWeight I.n I.terminals I.weights - 1 := by
    intro t ht
    rw [← glwAssignedWeight_eq_listPartWeight hempty t]
    have ht_not : t ∉ S.terminals := fun hm => by
      have hma := h.terminals_sub_alive t hm
      rw [hempty] at hma
      exact List.not_mem_nil hma
    exact h.dead_weight_le t ht ht_not
  exact ⟨describesPartition_partitionOf h.part_len hlt,
    hconn, weighted_bound_partitionOf I h.part_len hlt hwt⟩

end Invariant

end Papers.arxiv_2608_30945

end
