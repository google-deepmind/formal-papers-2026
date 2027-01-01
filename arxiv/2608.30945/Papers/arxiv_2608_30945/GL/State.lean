/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Algorithm.GLPartition
public import Papers.arxiv_2608_30945.Bridge.LiveGraph
public import Papers.arxiv_2608_30945.Bridge.Output
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin

/-!
# State invariant and helpers for `GLPartition`

Defines the live-graph interpretation of `Algorithm.GLState` (capacities `liveCap`, assignments
`liveAssignOf` / `liveAssign`, and partial partitions `livePart`), the loop invariant `GLStateInv`
maintained across calls to `GLState.step`, and edge-count (`Algorithm.numEdges`) bounds under
vertex deletion, contraction, and arc deletion.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

section LiveMaps

/-- The vertex type of the live subgraph of a `GLState`. -/
abbrev LiveVert (S : Algorithm.GLState) : Type :=
  {v : Fin S.adj.length // (v : ℕ) ∈ S.alive}

/-- The capacity function on the live vertices of `S`. -/
@[expose] def liveCap (S : Algorithm.GLState) (v : LiveVert S) : ℕ :=
  capacityOf S.terminals S.capacities v.1

/-- An assignment list `σ` read as a map on the live vertices of `S`, defaulting to `v` if the
stored entry is not a live vertex. -/
@[expose] def liveAssignOf (S : Algorithm.GLState) (σ : List ℕ) (v : LiveVert S) : LiveVert S :=
  if h : σ.getD v.1 0 < S.adj.length ∧ σ.getD v.1 0 ∈ S.alive then
    ⟨⟨σ.getD v.1 0, h.left⟩, h.right⟩
  else v

/-- The current assignment of `S` read on its live vertices. -/
@[expose] def liveAssign (S : Algorithm.GLState) : LiveVert S → LiveVert S :=
  liveAssignOf S S.assignment

/-- A partition list `part` read on the live vertices of `S`, defaulting to `v` if the stored entry
is not a live vertex. -/
@[expose] def livePart (S : Algorithm.GLState) (part : List ℕ) (v : LiveVert S) : LiveVert S :=
  if h : part.getD v.1 0 < S.adj.length ∧ part.getD v.1 0 ∈ S.alive then
    ⟨⟨part.getD v.1 0, h.left⟩, h.right⟩
  else v

/-- Value of `liveAssignOf S σ v` when `σ.getD v.1 0` is a valid live vertex. -/
theorem liveAssignOf_val {S : Algorithm.GLState} {σ : List ℕ} {v : LiveVert S}
    (hlt : σ.getD v.1 0 < S.adj.length) (hlive : σ.getD v.1 0 ∈ S.alive) :
    ((liveAssignOf S σ v).1 : ℕ) = σ.getD v.1 0 := by
  simp only [liveAssignOf, hlt, hlive, and_self, ↓reduceDIte]

/-- Value of `livePart S part v` when `part.getD v.1 0` is a valid live vertex. -/
theorem livePart_val {S : Algorithm.GLState} {part : List ℕ} {v : LiveVert S}
    (hlt : part.getD v.1 0 < S.adj.length) (hlive : part.getD v.1 0 ∈ S.alive) :
    ((livePart S part v).1 : ℕ) = part.getD v.1 0 := by
  simp only [livePart, hlt, hlive, and_self, ↓reduceDIte]

/-- If `liveAssignOf S σ` is a flow-essential assignment on `S`, then for every live non-terminal
`v`, `σ.getD v.1 0` is a live terminal and equals `(liveAssignOf S σ v).1`. -/
theorem liveAssignOf_mem_terminals {S : Algorithm.GLState} {σ : List ℕ}
    (hσ : IsFlowEssentialAssignment (liveGraph S.adj S.alive)
      (liveTerminalSet S.adj S.alive S.terminals) (liveCap S) (liveAssignOf S σ))
    {v : LiveVert S} (hv : (v.1 : ℕ) ∉ S.terminals) :
    σ.getD v.1 0 < S.adj.length ∧ σ.getD v.1 0 ∈ S.alive ∧ σ.getD v.1 0 ∈ S.terminals ∧
      ((liveAssignOf S σ v).1 : ℕ) = σ.getD v.1 0 := by
  have hvT : v ∉ liveTerminalSet S.adj S.alive S.terminals := by
    simpa only [liveTerminalSet, mem_filter, mem_univ, true_and] using hv
  have hess := hσ.left v hvT
  have hmemT : (liveAssignOf S σ v) ∈ liveTerminalSet S.adj S.alive S.terminals := hess.mem
  by_cases hgood : σ.getD v.1 0 < S.adj.length ∧ σ.getD v.1 0 ∈ S.alive
  · have hval : ((liveAssignOf S σ v).1 : ℕ) = σ.getD v.1 0 :=
      liveAssignOf_val hgood.left hgood.right
    have hts : σ.getD v.1 0 ∈ S.terminals := by
      have hm := (mem_filter.mp hmemT).right
      rwa [hval] at hm
    exact ⟨hgood.left, hgood.right, hts, hval⟩
  · have hEq : liveAssignOf S σ v = v := by
      simp only [liveAssignOf, hgood, ↓reduceDIte]
    exact absurd (hEq ▸ hmemT) hvT

end LiveMaps

section StateInvariant

/-- The loop invariant maintained by `GLPartition` (`Algorithm.GLState.step`) on every reachable
state `S`. -/
structure GLStateInv (S : Algorithm.GLState) : Prop where
  /-- The adjacency list is normalized with respect to the current terminals. -/
  isNormalized : IsNormalized S.adj S.terminals
  /-- Dead vertices have empty rows and all listed out-neighbours are live. -/
  isLiveAdj : IsLiveAdj S.adj S.alive
  /-- The live vertex list has no duplicates. -/
  alive_nodup : S.alive.Nodup
  /-- Every live vertex is `< S.adj.length`. -/
  alive_lt : ∀ v ∈ S.alive, v < S.adj.length
  /-- The current terminals are pairwise distinct. -/
  terminals_nodup : S.terminals.Nodup
  /-- Every current terminal is live. -/
  terminals_sub_alive : ∀ t ∈ S.terminals, t ∈ S.alive
  /-- There is one capacity per current terminal. -/
  capacities_length : S.capacities.length = S.terminals.length
  /-- The assignment list has length `n = S.adj.length`. -/
  assignment_length : S.assignment.length = S.adj.length
  /-- The partial partition list has length `n = S.adj.length`. -/
  part_length : S.part.length = S.adj.length
  /-- The current assignment witnesses the Flow-Essential Assignment Condition on the live
  graph. -/
  isFlowEssential :
    IsFlowEssentialAssignment (liveGraph S.adj S.alive)
      (liveTerminalSet S.adj S.alive S.terminals) (liveCap S) (liveAssign S)

namespace GLStateInv

variable {S : Algorithm.GLState}

/-- Every terminal of a valid state is `< S.adj.length`. -/
theorem terminals_lt (h : GLStateInv S) {t : ℕ} (ht : t ∈ S.terminals) : t < S.adj.length :=
  h.alive_lt t (h.terminals_sub_alive t ht)

/-- `S.nonterminals` is duplicate-free. -/
theorem nonterminals_nodup (h : GLStateInv S) : S.nonterminals.Nodup :=
  h.alive_nodup.filter _

/-- Membership characterization for `S.nonterminals`. -/
theorem mem_nonterminals_iff {v : ℕ} :
    v ∈ S.nonterminals ↔ v ∈ S.alive ∧ v ∉ S.terminals := by
  simp only [Algorithm.GLState.nonterminals, List.mem_filter, decide_eq_true_eq]

/-- `S.nonterminals` and `S.terminals` are disjoint. -/
theorem disjoint_nonterminals_terminals : List.Disjoint S.nonterminals S.terminals := by
  intro v hv ht
  exact (mem_nonterminals_iff.mp hv).right ht

/-- Every vertex in `S.nonterminals` is `< S.adj.length`. -/
theorem nonterminals_lt (h : GLStateInv S) {v : ℕ} (hv : v ∈ S.nonterminals) : v < S.adj.length :=
  h.alive_lt v (mem_nonterminals_iff.mp hv).left

/-- The number of live non-terminals in the live graph equals `S.nonterminals.length`. -/
theorem card_nonterminals (h : GLStateInv S) :
    (Finset.univ.filter fun v : LiveVert S =>
        v ∉ liveTerminalSet S.adj S.alive S.terminals).card = S.nonterminals.length := by
  have hbij : (Finset.univ.filter fun v : LiveVert S =>
      v ∉ liveTerminalSet S.adj S.alive S.terminals).card = S.nonterminals.toFinset.card := by
    refine Finset.card_bij (fun v _ => (v.1 : ℕ)) ?_ ?_ ?_
    · intro v hv
      simp only [mem_filter, mem_univ, true_and, liveTerminalSet] at hv
      exact List.mem_toFinset.mpr (mem_nonterminals_iff.mpr ⟨v.2, hv⟩)
    · intro a _ b _ hab
      exact Subtype.ext (Fin.ext hab)
    · intro u hu
      have ⟨hul, hut⟩ := mem_nonterminals_iff.mp (List.mem_toFinset.mp hu)
      refine ⟨⟨⟨u, h.alive_lt u hul⟩, hul⟩, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and, liveTerminalSet, hut, not_false_eq_true]
  rw [hbij, List.toFinset_card_of_nodup h.nonterminals_nodup]

/-- A nonempty live state with a flow-essential assignment must have at least one terminal. -/
theorem terminals_ne_nil (h : GLStateInv S) (halive : S.alive ≠ []) : S.terminals ≠ [] := by
  intro hnil
  obtain ⟨v, rest, heq⟩ := List.exists_cons_of_ne_nil halive
  have hvl : v ∈ S.alive := heq ▸ List.mem_cons_self
  have hvnot : v ∉ S.terminals := by rw [hnil]; exact List.not_mem_nil
  have ⟨_, _, hts, _⟩ :=
    liveAssignOf_mem_terminals h.isFlowEssential (v := ⟨⟨v, h.alive_lt v hvl⟩, hvl⟩) hvnot
  rw [hnil] at hts
  exact List.not_mem_nil hts

/-- When `S.capacities.findIdx? (· = 0) = none`, every live terminal has positive capacity. -/
theorem pos_liveCap_of_findIdx?_none (h : GLStateInv S)
    (hnone : S.capacities.findIdx? (· = 0) = none) :
    ∀ t ∈ liveTerminalSet S.adj S.alive S.terminals, 0 < liveCap S t := by
  intro t ht
  have ht_mem : (t.1 : ℕ) ∈ S.terminals := (mem_filter.mp ht).right
  have hidx_lt : S.terminals.idxOf (t.1 : ℕ) < S.capacities.length :=
    h.capacities_length.symm ▸ List.idxOf_lt_length_iff.mpr ht_mem
  have hcap_eq : liveCap S t = S.capacities[S.terminals.idxOf (t.1 : ℕ)]'hidx_lt := by
    simp only [liveCap, capacityOf, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hidx_lt, Option.getD_some]
  rw [hcap_eq]
  have hne : S.capacities[S.terminals.idxOf (t.1 : ℕ)]'hidx_lt ≠ 0 := by
    have hall := List.findIdx?_eq_none_iff.mp hnone
    have hfalse := hall _ (List.getElem_mem hidx_lt)
    exact decide_eq_false_iff_not.mp hfalse
  omega

end GLStateInv

/-- Transfers the flow-essential assignment of a valid `AssignedInstance` to the live graph of
`Algorithm.initialState x`. -/
private theorem initialState_isFlowEssential (x : AssignedInstance) (hvalid : x.IsValid)
    (hσ : IsFlowEssentialAssignment x.graph x.terminalSet x.capacity x.assignmentMap) :
    let S₀ := Algorithm.initialState x
    IsFlowEssentialAssignment (liveGraph S₀.adj S₀.alive)
      (liveTerminalSet S₀.adj S₀.alive S₀.terminals) (liveCap S₀) (liveAssign S₀) := by
  intro S₀
  have hlen : (Algorithm.normalize x.adj x.terminals).length = x.adj.length :=
    normalize_length x.adj x.terminals
  have hnorm_fe :=
    (isFlowEssentialAssignment_graphOf_normalize_iff x.adj x.terminals
      x.capacity x.assignmentMap).mpr hσ
  let e : (liveGraph S₀.adj S₀.alive).Iso (graphOf (Algorithm.normalize x.adj x.terminals)) :=
    { toEquiv := ⟨Subtype.val, fun v => ⟨v, List.mem_range.mpr (hlen ▸ v.2)⟩,
        fun _ => rfl, fun _ => rfl⟩
      map_rel_iff' := by intro _ _; rfl }
  have hTmap : (liveTerminalSet S₀.adj S₀.alive S₀.terminals).map e.toEquiv.toEmbedding =
      terminalSetOf (Algorithm.normalize x.adj x.terminals).length x.terminals := by
    ext v
    simp only [mem_map_equiv, liveTerminalSet, terminalSetOf, mem_filter, mem_univ, true_and]
    rfl
  rw [← isFlowEssentialAssignment_map_iff e, hTmap]
  have hcap_eq : liveCap S₀ ∘ e.symm = fun v => x.capacity (v.cast hlen) := rfl
  have hassign_eq : (fun v => e (liveAssign S₀ (e.symm v))) =
      fun v => (x.assignmentMap (v.cast hlen)).cast hlen.symm := by
    funext v
    have hv_lt : (v : ℕ) < x.assignment.length := by
      rw [hvalid.assignment_length, AssignedInstance.n, ← hlen]; exact v.2
    have hmem_a : x.assignment.getD v 0 ∈ x.assignment := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv_lt, Option.getD_some]
      exact List.getElem_mem hv_lt
    have ha_lt : x.assignment.getD v 0 < x.n := hvalid.assignment_lt _ hmem_a
    have hval := liveAssignOf_val (S := S₀) (σ := S₀.assignment) (v := e.symm v)
      (Nat.lt_of_lt_of_eq ha_lt hlen.symm) (List.mem_range.mpr ha_lt)
    apply Fin.ext
    have h2 : (((x.assignmentMap (v.cast hlen)).cast hlen.symm : Fin _) : ℕ) =
        x.assignment.getD v 0 := by
      simp only [Fin.val_cast, AssignedInstance.assignmentMap, ha_lt, ↓reduceDIte]
    exact hval.trans h2.symm
  rw [hcap_eq, hassign_eq]
  exact hnorm_fe

/-- The initial state `Algorithm.initialState x` satisfies `GLStateInv` for every valid
`AssignedInstance` with a flow-essential assignment. -/
theorem glStateInv_initialState (x : AssignedInstance) (hvalid : x.IsValid)
    (hσ : IsFlowEssentialAssignment x.graph x.terminalSet x.capacity x.assignmentMap) :
    GLStateInv (Algorithm.initialState x) := by
  have hlen : (Algorithm.normalize x.adj x.terminals).length = x.adj.length :=
    normalize_length x.adj x.terminals
  exact ⟨isNormalized_normalize x.adj x.terminals,
    isLiveAdj_normalize_range x.adj x.terminals,
    List.nodup_range,
    fun v hv => by simp only [Algorithm.initialState, hlen]; exact List.mem_range.mp hv,
    hvalid.data.terminals_nodup,
    fun t ht => List.mem_range.mpr (hvalid.data.terminals_lt t ht),
    hvalid.data.capacities_length,
    by rw [Algorithm.initialState, hlen]; exact hvalid.assignment_length,
    by simp only [Algorithm.initialState, List.length_replicate, hlen],
    initialState_isFlowEssential x hvalid hσ⟩

end StateInvariant

section NumEdges

/-- `List.eraseDups` does not increase list length. -/
private theorem length_eraseDups_le {α : Type*} [BEq α] :
    ∀ l : List α, l.eraseDups.length ≤ l.length
  | [] => Nat.le_refl 0
  | a :: as => by
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    have h1 := length_eraseDups_le (as.filter fun b => !b == a)
    have h2 := List.length_filter_le (fun b => !b == a) as
    omega
termination_by l => l.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ as)

/-- Pointwise bound on list sums. -/
private theorem sum_map_le_sum_map {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a List.mem_cons_self
    have hr := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    omega

/-- Setting an entry of a list of lists to `[]` does not increase `numEdges`. -/
private theorem numEdges_set_nil_le :
    ∀ (adj : List (List ℕ)) (i : ℕ),
      Algorithm.numEdges (adj.set i []) ≤ Algorithm.numEdges adj
  | [], _ => Nat.le_refl 0
  | row :: rest, 0 => by
    simp only [List.set_cons_zero, Algorithm.numEdges, List.map_cons, List.sum_cons,
      List.length_nil]
    omega
  | row :: rest, i + 1 => by
    simp only [List.set_cons_succ, Algorithm.numEdges, List.map_cons, List.sum_cons]
    exact Nat.add_le_add_left (numEdges_set_nil_le rest i) row.length

/-- Deleting a vertex does not increase `Algorithm.numEdges`. -/
theorem numEdges_deleteVertex_le (adj : List (List ℕ)) (t : ℕ) :
    Algorithm.numEdges (Algorithm.deleteVertex adj t) ≤ Algorithm.numEdges adj := by
  unfold Algorithm.deleteVertex
  refine (numEdges_set_nil_le _ t).trans ?_
  unfold Algorithm.numEdges
  rw [List.map_map]
  exact sum_map_le_sum_map adj _ _ fun row _ => List.length_filter_le _ row

/-- Contracting a vertex does not increase `Algorithm.numEdges`. -/
theorem numEdges_contractInto_le (adj : List (List ℕ)) (v t : ℕ) :
    Algorithm.numEdges (Algorithm.contractInto adj v t) ≤ Algorithm.numEdges adj := by
  unfold Algorithm.contractInto
  refine (numEdges_set_nil_le _ v).trans ?_
  unfold Algorithm.numEdges
  rw [List.map_map]
  refine sum_map_le_sum_map adj _ _ fun row _ => ?_
  exact (length_eraseDups_le _).trans (by rw [List.length_map])

/-- Filtering out an element that belongs to a list strictly decreases its length. -/
private theorem length_filter_ne_lt_of_mem {α : Type*} [DecidableEq α] {l : List α} {b : α}
    (hb : b ∈ l) : (l.filter (· ≠ b)).length < l.length := by
  induction l with
  | nil => simp only [List.not_mem_nil] at hb
  | cons a rest ih =>
    rw [List.filter_cons, List.length_cons]
    by_cases hab : a = b
    · subst hab
      have hfalse : decide (a ≠ a) = false := decide_eq_false (not_not.mpr rfl)
      rw [hfalse]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hle := List.length_filter_le (fun x => decide (x ≠ a)) rest
      omega
    · have htrue : decide (a ≠ b) = true := decide_eq_true hab
      rw [htrue]
      simp only [↓reduceIte, List.length_cons]
      rcases List.mem_cons.mp hb with rfl | hrest
      · exact absurd rfl hab
      · have hlt := ih hrest
        omega

/-- `Algorithm.numEdges adj` equals the sum of row lengths over `Fin adj.length`. -/
private theorem numEdges_eq_sum (adj : List (List ℕ)) :
    Algorithm.numEdges adj = ∑ i : Fin adj.length, adj[i.1].length := by
  unfold Algorithm.numEdges
  have hofFn : adj.map List.length = List.ofFn fun i : Fin adj.length => adj[i.1].length := by
    refine List.ext_getElem (by simp only [List.length_map, List.length_ofFn]) fun i hi _ => ?_
    rw [List.getElem_map, List.getElem_ofFn]
  rw [hofFn, List.sum_ofFn]

/-- Deleting an existing arc `(a, b)` strictly decreases `Algorithm.numEdges`. -/
theorem numEdges_deleteArc_lt {adj : List (List ℕ)} {a b : ℕ}
    (ha : a < adj.length) (hb : b ∈ adj.getD a []) :
    Algorithm.numEdges (Algorithm.deleteArc adj a b) < Algorithm.numEdges adj := by
  have hlen : (Algorithm.deleteArc adj a b).length = adj.length := deleteArc_length adj a b
  rw [numEdges_eq_sum, numEdges_eq_sum]
  have hsum : ∑ i : Fin (Algorithm.deleteArc adj a b).length,
      (Algorithm.deleteArc adj a b)[i.1].length =
      ∑ i : Fin adj.length, ((Algorithm.deleteArc adj a b)[i.1]'(hlen.symm ▸ i.2)).length := by
    refine Finset.sum_bij (fun i _ => i.cast hlen) (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => Fin.cast_injective hlen h)
      (fun i _ => ⟨i.cast hlen.symm, mem_univ _, by ext; rfl⟩) (fun _ _ => rfl)
  rw [hsum]
  refine Finset.sum_lt_sum ?_ ?_
  · intro i _
    simp only [Algorithm.deleteArc, List.getElem_modify]
    split_ifs
    · exact List.length_filter_le _ _
    · exact Nat.le_refl _
  · refine ⟨⟨a, ha⟩, mem_univ _, ?_⟩
    simp only [Algorithm.deleteArc, List.getElem_modify, ↓reduceIte]
    have hb' : b ∈ adj[a] := by
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some] at hb
    exact length_filter_ne_lt_of_mem hb'

end NumEdges

end Papers.arxiv_2608_30945

end
