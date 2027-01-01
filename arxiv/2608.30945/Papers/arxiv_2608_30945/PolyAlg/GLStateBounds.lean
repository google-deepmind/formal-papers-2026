/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Papers.arxiv_2608_30945.Algorithm.GLPartition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Papers.arxiv_2608_30945.PolyAlg.ListCombinators
import Papers.arxiv_2608_30945.PolyTime.Combinators

/-!
# Encoding and state-size bounds for `GLPartition`

This file defines the binary encoding `encGLState` for `Algorithm.GLState` and proves polynomial
bounds on the encoded size of every state reached by both the inner `shiftRound` loop of
`GLState.shiftAssignment` and the outer loop of `Algorithm.glPartition`.

The bounds hold on arbitrary inputs (without `AssignedInstance.IsValid`), because
`ComputableInPolyTime` requires polynomial time on all encoded inputs.
-/

public section

namespace Papers.arxiv_2608_30945.PolyTime

open Turing.MultiTapeTM

/-- The binary encoding of `Algorithm.GLState` as the tuple of its six lists. -/
enc_structure encGLState : Algorithm.GLState where
  adj : (encList (encList encNat)),
  alive : (encList encNat),
  terminals : (encList encNat),
  capacities : (encList encNat),
  assignment : (encList encNat),
  part : (encList encNat)

/-! ### Bounds on adjacency lists across graph operations -/

/-- An adjacency list has `n` rows, each of length at most `maxRow`, with entries at most `n`. -/
structure AdjBounded (n maxRow : ℕ) (adj : List (List ℕ)) : Prop where
  /-- The number of rows is `n`. -/
  length_eq : adj.length = n
  /-- Every row has length at most `maxRow`. -/
  row_length_le : ∀ row ∈ adj, row.length ≤ maxRow
  /-- Every entry is at most `n`. -/
  entry_le : ∀ row ∈ adj, ∀ w ∈ row, w ≤ n

/-- `Algorithm.normalize` produces a bounded adjacency list on any input. -/
theorem adjBounded_normalize (adj : List (List ℕ)) (ts : List ℕ) :
    AdjBounded adj.length (encList (encList encNat) adj).length (Algorithm.normalize adj ts) where
  length_eq := by simp only [Algorithm.normalize, List.length_mapIdx]
  row_length_le := by
    intro row hrow
    rcases List.mem_iff_getElem.mp hrow with ⟨u, hu, rfl⟩
    have hu' : u < adj.length := by
      simpa only [Algorithm.normalize, List.length_mapIdx] using hu
    simp only [Algorithm.normalize, List.getElem_mapIdx]
    split
    · exact Nat.zero_le _
    · have h1 := length_eraseDups_le (adj[u].filter fun w => decide (w < adj.length ∧ w ≠ u))
      have h2 := List.length_filter_le (fun w => decide (w < adj.length ∧ w ≠ u)) adj[u]
      have h3 : adj[u].length ≤ (encList encNat adj[u]).length :=
        SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) adj[u]
      have h4 : (encList encNat adj[u]).length ≤ (encList (encList encNat) adj).length :=
        SizedListEncoding.length_elem_le (encA := encList encNat)
          (encL := encList (encList encNat)) adj adj[u] (List.getElem_mem hu')
      omega
  entry_le := by
    intro row hrow w hw
    rcases List.mem_iff_getElem.mp hrow with ⟨u, hu, rfl⟩
    simp only [Algorithm.normalize, List.getElem_mapIdx] at hw
    split at hw
    · cases hw
    · rw [List.mem_eraseDups, List.mem_filter] at hw
      have hlt : w < adj.length ∧ w ≠ u := of_decide_eq_true hw.right
      exact Nat.le_of_lt hlt.left

/-- `Algorithm.deleteVertex` preserves `AdjBounded`. -/
theorem adjBounded_deleteVertex {n maxRow : ℕ} {adj : List (List ℕ)}
    (h : AdjBounded n maxRow adj) (t : ℕ) :
    AdjBounded n maxRow (Algorithm.deleteVertex adj t) where
  length_eq := by simp only [Algorithm.deleteVertex, List.length_set, List.length_map, h.length_eq]
  row_length_le := by
    intro row hrow
    rcases mem_set_or hrow with rfl | hmap
    · exact Nat.zero_le _
    · rcases List.mem_map.mp hmap with ⟨r, hr, rfl⟩
      exact (List.length_filter_le _ r).trans (h.row_length_le r hr)
  entry_le := by
    intro row hrow w hw
    rcases mem_set_or hrow with rfl | hmap
    · cases hw
    · rcases List.mem_map.mp hmap with ⟨r, hr, rfl⟩
      exact h.entry_le r hr w (List.mem_filter.mp hw).left

/-- `Algorithm.contractInto` preserves `AdjBounded` when the target vertex is at most `n`. -/
theorem adjBounded_contractInto {n maxRow : ℕ} {adj : List (List ℕ)}
    (h : AdjBounded n maxRow adj) (v : ℕ) {t : ℕ} (ht : t ≤ n) :
    AdjBounded n maxRow (Algorithm.contractInto adj v t) where
  length_eq := by simp only [Algorithm.contractInto, List.length_set, List.length_map, h.length_eq]
  row_length_le := by
    intro row hrow
    rcases mem_set_or hrow with rfl | hmap
    · exact Nat.zero_le _
    · rcases List.mem_map.mp hmap with ⟨r, hr, rfl⟩
      have h1 := length_eraseDups_le (r.map fun u => if u = v then t else u)
      rw [List.length_map] at h1
      exact h1.trans (h.row_length_le r hr)
  entry_le := by
    intro row hrow w hw
    rcases mem_set_or hrow with rfl | hmap
    · cases hw
    · rcases List.mem_map.mp hmap with ⟨r, hr, rfl⟩
      rw [List.mem_eraseDups, List.mem_map] at hw
      rcases hw with ⟨u, hu, rfl⟩
      split
      · exact ht
      · exact h.entry_le r hr u hu

/-- `Algorithm.deleteArc` preserves `AdjBounded`. -/
theorem adjBounded_deleteArc {n maxRow : ℕ} {adj : List (List ℕ)}
    (h : AdjBounded n maxRow adj) (a b : ℕ) :
    AdjBounded n maxRow (Algorithm.deleteArc adj a b) where
  length_eq := by simp only [Algorithm.deleteArc, List.length_modify, h.length_eq]
  row_length_le := by
    intro row hrow
    rcases mem_modify_or hrow with hr | ⟨r, hr, rfl⟩
    · exact h.row_length_le row hr
    · exact (List.length_filter_le _ r).trans (h.row_length_le r hr)
  entry_le := by
    intro row hrow w hw
    rcases mem_modify_or hrow with hr | ⟨r, hr, rfl⟩
    · exact h.entry_le row hr w hw
    · exact h.entry_le r hr w (List.mem_filter.mp hw).left

/-- `Algorithm.deleteVertices` preserves `AdjBounded`. -/
theorem adjBounded_deleteVertices {n maxRow : ℕ} {adj : List (List ℕ)}
    (h : AdjBounded n maxRow adj) (xs : List ℕ) :
    AdjBounded n maxRow (Algorithm.deleteVertices adj xs) where
  length_eq := by simp only [Algorithm.deleteVertices, List.length_mapIdx, h.length_eq]
  row_length_le := by
    intro row hrow
    rcases List.mem_iff_getElem.mp hrow with ⟨u, hu, rfl⟩
    have hu' : u < adj.length := by
      simpa only [Algorithm.deleteVertices, List.length_mapIdx] using hu
    simp only [Algorithm.deleteVertices, List.getElem_mapIdx]
    split
    · exact Nat.zero_le _
    · exact (List.length_filter_le _ adj[u]).trans (h.row_length_le adj[u] (List.getElem_mem hu'))
  entry_le := by
    intro row hrow w hw
    rcases List.mem_iff_getElem.mp hrow with ⟨u, hu, rfl⟩
    have hu' : u < adj.length := by
      simpa only [Algorithm.deleteVertices, List.length_mapIdx] using hu
    simp only [Algorithm.deleteVertices, List.getElem_mapIdx] at hw
    split at hw
    · cases hw
    · exact h.entry_le adj[u] (List.getElem_mem hu') w (List.mem_filter.mp hw).left

/-- Encoding-length bound for a bounded adjacency list. -/
theorem length_encList_adj_le {n maxRow : ℕ} {adj : List (List ℕ)}
    (h : AdjBounded n maxRow adj) :
    (encList (encList encNat) adj).length ≤ n * (2 * (maxRow * (2 * (n + 1) + 1)) + 1) := by
  have houter := length_encList_le (encList encNat) adj (b := maxRow * (2 * (n + 1) + 1))
    fun row hrow => by
      have hinner := length_encList_le encNat row (b := n + 1) fun w hw =>
        (length_encNat_mono (h.entry_le row hrow w hw)).trans (length_encNat_le_add_one n)
      exact hinner.trans (Nat.mul_le_mul_right _ (h.row_length_le row hrow))
  rw [h.length_eq] at houter
  exact houter

/-! ### Inner loop invariant for `GLState.shiftRound` -/

/-- Reachability invariant for the `shiftRound` loop inside `GLState.shiftAssignment`. -/
structure ShiftRoundInv (S : Algorithm.GLState) (E : List (ℕ × ℕ))
    (st : List ℕ × Option (ℕ × ℕ)) : Prop where
  /-- The assignment length never changes. -/
  length_eq : st.1.length = S.assignment.length
  /-- Every assignment entry is `0`, a terminal of `S`, or an initial assignment entry. -/
  mem_assignment : ∀ a ∈ st.1, a = 0 ∨ a ∈ S.terminals ∨ a ∈ S.assignment
  /-- If an edge was found, it belongs to `E`. -/
  mem_edge : ∀ e, st.2 = some e → e ∈ E

/-- The initial state `(S.assignment, none)` satisfies `ShiftRoundInv`. -/
theorem shiftRoundInv_init (S : Algorithm.GLState) (E : List (ℕ × ℕ)) :
    ShiftRoundInv S E (S.assignment, none) where
  length_eq := rfl
  mem_assignment _ ha := Or.inr (Or.inr ha)
  mem_edge _ he := by cases he

/-- Iterating `pred t = σ.getD (label t) 0` from `x` only produces `x`, `0`, or elements of `σ`. -/
theorem iterate_pred_mem (σ : List ℕ) (label : ℕ → ℕ) (x : ℕ) :
    ∀ j : ℕ, ((fun t => σ.getD (label t) 0)^[j] x) = x ∨
      ((fun t => σ.getD (label t) 0)^[j] x) = 0 ∨
      ((fun t => σ.getD (label t) 0)^[j] x) ∈ σ
  | 0 => Or.inl rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    rcases getD_eq_or_mem σ (label ((fun t => σ.getD (label t) 0)^[j] x)) 0 with h0 | hm
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr hm)

/-- Folding `σ.set (label t) t` over `cycle` preserves length and keeps entries in `σ ∪ cycle`. -/
theorem foldl_set_mem (label : ℕ → ℕ) :
    ∀ (cycle σ : List ℕ),
      (cycle.foldl (fun acc t => acc.set (label t) t) σ).length = σ.length ∧
      ∀ a ∈ cycle.foldl (fun acc t => acc.set (label t) t) σ, a ∈ cycle ∨ a ∈ σ
  | [], σ => ⟨rfl, fun _ ha => Or.inr ha⟩
  | t :: ts, σ => by
    simp only [List.foldl_cons]
    obtain ⟨hlen, hmem⟩ := foldl_set_mem label ts (σ.set (label t) t)
    refine ⟨by rw [hlen, List.length_set], fun a ha => ?_⟩
    rcases hmem a ha with hts | hset
    · exact Or.inl (List.mem_cons_of_mem t hts)
    · rcases mem_set_or hset with rfl | hσ
      · exact Or.inl List.mem_cons_self
      · exact Or.inr hσ

/-- One round of `GLState.shiftRound` preserves `ShiftRoundInv`. -/
theorem shiftRoundInv_step {S : Algorithm.GLState} {E : List (ℕ × ℕ)}
    {st : List ℕ × Option (ℕ × ℕ)} (h : ShiftRoundInv S E st) :
    ShiftRoundInv S E (S.shiftRound E st) := by
  rcases st with ⟨σ, opt⟩
  cases opt with
  | some e => exact h
  | none =>
    unfold Algorithm.GLState.shiftRound
    dsimp only
    cases hfind : E.find? (fun e => S.nonterminals.all fun v => !S.criticalFor σ e v) with
    | some e =>
      dsimp only
      exact ⟨h.length_eq, h.mem_assignment, fun e' he' => by
        rw [← Option.some.inj he']; exact List.mem_of_find?_eq_some hfind⟩
    | none =>
      dsimp only
      let labels := E.map fun e => (S.nonterminals.find? fun v => S.criticalFor σ e v).getD 0
      let label (t : ℕ) : ℕ := labels.getD (S.terminals.idxOf t) 0
      let pred (t : ℕ) : ℕ := σ.getD (label t) 0
      let x₀ := S.terminals.headD 0
      let x := pred^[S.terminals.length] x₀
      let cycle := Algorithm.GLState.cycleFrom pred x S.terminals.length
      have hx₀ : x₀ = 0 ∨ x₀ ∈ S.terminals := headD_eq_or_mem S.terminals 0
      have hpred_mem : ∀ y, (y = 0 ∨ y ∈ S.terminals ∨ y ∈ S.assignment) →
          ∀ j, pred^[j] y = 0 ∨ pred^[j] y ∈ S.terminals ∨ pred^[j] y ∈ S.assignment := by
        intro y hy j
        rcases iterate_pred_mem σ label y j with hy' | h0 | hσ
        · dsimp only [pred]
          rw [hy']
          exact hy
        · exact Or.inl h0
        · exact h.mem_assignment _ hσ
      have hx : x = 0 ∨ x ∈ S.terminals ∨ x ∈ S.assignment :=
        hpred_mem x₀ (hx₀.imp id Or.inl) S.terminals.length
      obtain ⟨hlen, hfold⟩ := foldl_set_mem label cycle σ
      refine ⟨hlen.trans h.length_eq, fun a ha => ?_, fun _ he => by cases he⟩
      rcases hfold a ha with hc | hσ
      · dsimp only [cycle, Algorithm.GLState.cycleFrom] at hc
        rcases List.mem_map.mp hc with ⟨j, _, rfl⟩
        exact hpred_mem x hx j
      · exact h.mem_assignment a hσ

/-- Every iterate of `GLState.shiftRound` from `(S.assignment, none)` satisfies `ShiftRoundInv`. -/
theorem shiftRoundInv_iterate (S : Algorithm.GLState) (E : List (ℕ × ℕ)) (i : ℕ) :
    ShiftRoundInv S E ((S.shiftRound E)^[i] (S.assignment, none)) := by
  induction i with
  | zero => exact shiftRoundInv_init S E
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact shiftRoundInv_step ih

/-- Polynomial size bound for any state satisfying `ShiftRoundInv`. -/
theorem length_encShiftState_le_of_inv {S : Algorithm.GLState} {E : List (ℕ × ℕ)}
    {st : List ℕ × Option (ℕ × ℕ)} (h : ShiftRoundInv S E st) :
    (encPair (encList encNat) (encOption (encPair encNat encNat)) st).length ≤
      2 * ((encPair encGLState (encList (encPair encNat encNat)) (S, E)).length *
        (2 * (encPair encGLState (encList (encPair encNat encNat)) (S, E)).length + 1)) +
      (encPair encGLState (encList (encPair encNat encNat)) (S, E)).length + 2 := by
  set L := (encPair encGLState (encList (encPair encNat encNat)) (S, E)).length
  have hSL : (encGLState S).length ≤ L := by simp only [L, length_encPair]; omega
  have hEL : (encList (encPair encNat encNat) E).length ≤ L := by
    simp only [L, length_encPair]; omega
  have htL : (encList encNat S.terminals).length ≤ L :=
    (encGLState_terminals_length_le S).trans hSL
  have haL : (encList encNat S.assignment).length ≤ L :=
    (encGLState_assignment_length_le S).trans hSL
  have hσ_len : st.1.length ≤ L := by
    rw [h.length_eq]
    exact (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat)
      S.assignment).trans haL
  have hσ : (encList encNat st.1).length ≤ L * (2 * L + 1) := by
    have h1 := length_encList_le encNat st.1 (b := L) fun a ha => by
      rcases h.mem_assignment a ha with rfl | ht | hσ₀
      · simp only [encNat_apply, Nat.zero_bits, List.length_nil, Nat.zero_le]
      · exact (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
          S.terminals a ht).trans htL
      · exact (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
          S.assignment a hσ₀).trans haL
    exact h1.trans (Nat.mul_le_mul_right _ hσ_len)
  have hopt : (encOption (encPair encNat encNat) st.2).length ≤ L + 1 := by
    cases h2 : st.2 with
    | none => simp only [encOption_none, List.length_nil, Nat.zero_le]
    | some e =>
      simp only [encOption_some, List.length_cons]
      have he : e ∈ E := h.mem_edge e h2
      have hle := SizedListEncoding.length_elem_le (encA := encPair encNat encNat)
        (encL := encList (encPair encNat encNat)) E e he
      omega
  rw [length_encPair]
  omega

/-- If `S.shiftAssignment` returns `some r`, its assignment has the same length as `S.assignment`
and entries in `{0} ∪ S.terminals ∪ S.assignment`. -/
theorem shiftAssignment_spec_mem {S : Algorithm.GLState} {r : List ℕ × (ℕ × ℕ)}
    (hr : S.shiftAssignment = some r) :
    r.1.length = S.assignment.length ∧
      ∀ a ∈ r.1, a = 0 ∨ a ∈ S.terminals ∨ a ∈ S.assignment := by
  unfold Algorithm.GLState.shiftAssignment at hr
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
  rcases hr with ⟨M, _, E, _, hr⟩
  have hinv := shiftRoundInv_iterate S E (S.terminals.length * S.nonterminals.length + 1)
  cases hst : (S.shiftRound E)^[S.terminals.length * S.nonterminals.length + 1]
      (S.assignment, none) with
  | mk σ opt =>
    rw [hst] at hr hinv
    cases opt with
    | none => simp only [reduceCtorEq] at hr
    | some e =>
      simp only [Option.some.injEq] at hr
      rw [← hr]
      exact ⟨hinv.length_eq, hinv.mem_assignment⟩

/-! ### Outer loop invariant for `Algorithm.glPartition` -/

/-- Reachability invariant for `Algorithm.GLState` across iterations of `Algorithm.glPartition`. -/
structure GLStateInv (x : AssignedInstance) (S : Algorithm.GLState) : Prop where
  /-- The adjacency list stays bounded by the original instance. -/
  adj_bounded : AdjBounded x.adj.length (encList (encList encNat) x.adj).length S.adj
  /-- At most `n` vertices remain alive. -/
  alive_length : S.alive.length ≤ x.adj.length
  /-- Every alive vertex is at most `n`. -/
  alive_le : ∀ v ∈ S.alive, v ≤ x.adj.length
  /-- The remaining terminals form a sublist of `x.terminals`. -/
  terminals_sublist : S.terminals.Sublist x.terminals
  /-- The capacity list does not grow. -/
  capacities_length : S.capacities.length ≤ x.capacities.length
  /-- Every remaining capacity is bounded by some original capacity. -/
  capacities_le : ∀ c ∈ S.capacities, ∃ c₀ ∈ x.capacities, c ≤ c₀
  /-- The assignment length never changes. -/
  assignment_length : S.assignment.length = x.assignment.length
  /-- Every assignment entry is `0`, an original terminal, or an original assignment entry. -/
  assignment_mem : ∀ a ∈ S.assignment, a = 0 ∨ a ∈ x.terminals ∨ a ∈ x.assignment
  /-- The part list keeps length `n`. -/
  part_length : S.part.length = x.adj.length
  /-- Every part entry is at most `n` or an original terminal. -/
  part_mem : ∀ p ∈ S.part, p ≤ x.adj.length ∨ p ∈ x.terminals

/-- `Algorithm.initialState x` satisfies `GLStateInv x`. -/
theorem glStateInv_initialState (x : AssignedInstance) :
    GLStateInv x (Algorithm.initialState x) where
  adj_bounded := adjBounded_normalize x.adj x.terminals
  alive_length := by simp only [Algorithm.initialState, List.length_range, le_refl]
  alive_le v hv := by
    simp only [Algorithm.initialState, List.mem_range] at hv
    exact Nat.le_of_lt hv
  terminals_sublist := List.Sublist.refl _
  capacities_length := le_refl _
  capacities_le c hc := ⟨c, hc, le_refl c⟩
  assignment_length := rfl
  assignment_mem _ ha := Or.inr (Or.inr ha)
  part_length := by simp only [Algorithm.initialState, List.length_replicate]
  part_mem p hp := by
    simp only [Algorithm.initialState, List.mem_replicate] at hp
    exact Or.inl (by omega)

/-- `GLState.removeTerminal` preserves `GLStateInv`. -/
private theorem glStateInv_removeTerminal {x : AssignedInstance} {S : Algorithm.GLState}
    (h : GLStateInv x S) (i : ℕ) : GLStateInv x (S.removeTerminal i) where
  adj_bounded := adjBounded_deleteVertex h.adj_bounded _
  alive_length := (List.erase_sublist.length_le).trans h.alive_length
  alive_le v hv := h.alive_le v (List.erase_sublist.subset hv)
  terminals_sublist := (List.eraseIdx_sublist _ _).trans h.terminals_sublist
  capacities_length := (List.eraseIdx_sublist _ _).length_le.trans h.capacities_length
  capacities_le c hc := h.capacities_le c ((List.eraseIdx_sublist _ _).subset hc)
  assignment_length := h.assignment_length
  assignment_mem := h.assignment_mem
  part_length := by simp only [Algorithm.GLState.removeTerminal, List.length_set, h.part_length]
  part_mem p hp := by
    rcases mem_set_or hp with rfl | hp'
    · rcases getD_eq_or_mem S.terminals i 0 with h0 | ht
      · exact Or.inl (by omega)
      · exact Or.inr (h.terminals_sublist.subset ht)
    · exact h.part_mem p hp'

/-- `GLState.contract` preserves `GLStateInv` when the target terminal is at most `n`. -/
private theorem glStateInv_contract {x : AssignedInstance} {S : Algorithm.GLState}
    (h : GLStateInv x S) (v : ℕ) {t : ℕ} (ht : t ≤ x.adj.length) :
    GLStateInv x (S.contract v t) where
  adj_bounded := adjBounded_contractInto h.adj_bounded v ht
  alive_length := (List.erase_sublist.length_le).trans h.alive_length
  alive_le u hu := h.alive_le u (List.erase_sublist.subset hu)
  terminals_sublist := h.terminals_sublist
  capacities_length := by
    simp only [Algorithm.GLState.contract, List.length_modify]
    exact h.capacities_length
  capacities_le c hc := by
    rcases mem_modify_or hc with hc' | ⟨c', hc', rfl⟩
    · exact h.capacities_le c hc'
    · rcases h.capacities_le c' hc' with ⟨c₀, hc₀, hle⟩
      exact ⟨c₀, hc₀, (Nat.sub_le c' 1).trans hle⟩
  assignment_length := h.assignment_length
  assignment_mem := h.assignment_mem
  part_length := by simp only [Algorithm.GLState.contract, List.length_set, h.part_length]
  part_mem p hp := by
    rcases mem_set_or hp with rfl | hp'
    · exact Or.inl ht
    · exact h.part_mem p hp'

/-- `GLState.step` preserves `GLStateInv`. -/
theorem glStateInv_step {x : AssignedInstance} {S S' : Algorithm.GLState}
    (h : GLStateInv x S) (hstep : S.step = some S') : GLStateInv x S' := by
  unfold Algorithm.GLState.step at hstep
  split at hstep
  · cases hstep; exact h
  · cases hidx : S.capacities.findIdx? (fun x => decide (x = 0)) with
    | some i =>
      rw [hidx] at hstep
      cases hstep
      exact glStateInv_removeTerminal h i
    | none =>
      rw [hidx] at hstep
      cases hleaf : Algorithm.findLeaf S.adj S.terminals S.nonterminals with
      | some v =>
        rw [hleaf] at hstep
        cases hstep
        have ht : ((S.adj.getD v []).headD 0) ≤ x.adj.length := by
          rcases headD_eq_or_mem (S.adj.getD v []) 0 with h0 | hmem
          · omega
          · rcases getD_eq_or_mem S.adj v [] with hnil | hrow
            · rw [hnil] at hmem; cases hmem
            · exact h.adj_bounded.entry_le _ hrow _ hmem
        exact glStateInv_contract h v ht
      | none =>
        rw [hleaf] at hstep
        rcases Option.map_eq_some_iff.mp hstep with ⟨r, hr, rfl⟩
        obtain ⟨hlen, hmem⟩ := shiftAssignment_spec_mem hr
        exact {
          adj_bounded := adjBounded_deleteArc h.adj_bounded r.2.1 r.2.2
          alive_length := h.alive_length
          alive_le := h.alive_le
          terminals_sublist := h.terminals_sublist
          capacities_length := h.capacities_length
          capacities_le := h.capacities_le
          assignment_length := hlen.trans h.assignment_length
          assignment_mem := fun a ha => by
            rcases hmem a ha with rfl | ht | ha'
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (h.terminals_sublist.subset ht))
            · exact h.assignment_mem a ha'
          part_length := h.part_length
          part_mem := h.part_mem }

/-- Every state reached by iterating `Option.bind GLState.step` from `some (initialState x)`
satisfies `GLStateInv x`. -/
theorem glStateInv_iterate (x : AssignedInstance) (i : ℕ) :
    ∀ S, (fun s : Option Algorithm.GLState => s.bind Algorithm.GLState.step)^[i]
      (some (Algorithm.initialState x)) = some S → GLStateInv x S := by
  induction i with
  | zero =>
    intro S hS
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hS
    rw [← hS]
    exact glStateInv_initialState x
  | succ i ih =>
    intro S hS
    rw [Function.iterate_succ_apply'] at hS
    rcases Option.bind_eq_some_iff.mp hS with ⟨S₀, hS₀, hstep⟩
    exact glStateInv_step (ih S₀ hS₀) hstep

/-- Explicit polynomial upper bound on `(encOption encGLState s).length` in terms of the encoded
instance length `L`. -/
@[expose] def glStateSizeBound (L : ℕ) : ℕ :=
  2 * (L * (2 * (L * (2 * (L + 1) + 1)) + 1)) +
    6 * (L * (2 * (L + 1) + 1)) + 4 * (L * (2 * L + 1)) + 2 * L + 10

/-- Encoding-length bounds for `S.assignment` and `S.part` under `GLStateInv x S`. -/
private theorem length_encGLState_assignment_part_le {x : AssignedInstance}
    {S : Algorithm.GLState} (h : GLStateInv x S) :
    let L := (encAssignedInstance x).length
    (encList encNat S.assignment).length ≤ L * (2 * L + 1) ∧
      (encList encNat S.part).length ≤ L * (2 * (L + 1) + 1) := by
  set L := (encAssignedInstance x).length
  have hnL : x.adj.length ≤ L :=
    (SizedListEncoding.length_le (encA := encList encNat)
      (encL := encList (encList encNat)) x.adj).trans (encAssignedInstance_adj_length_le x)
  have htL : (encList encNat x.terminals).length ≤ L := encAssignedInstance_terminals_length_le x
  have haL : (encList encNat x.assignment).length ≤ L := encAssignedInstance_assignment_length_le x
  refine ⟨?_, ?_⟩
  · refine (length_encList_le encNat S.assignment (b := L) fun a ha => by
      rcases h.assignment_mem a ha with rfl | ht | ha₀
      · simp only [encNat_apply, Nat.zero_bits, List.length_nil, Nat.zero_le]
      · exact (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
          x.terminals a ht).trans htL
      · exact (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
          x.assignment a ha₀).trans haL).trans ?_
    rw [h.assignment_length]
    exact Nat.mul_le_mul_right _
      ((SizedListEncoding.length_le (encA := encNat) (encL := encList encNat)
        x.assignment).trans haL)
  · refine (length_encList_le encNat S.part (b := L + 1) fun p hp => by
      rcases h.part_mem p hp with hle | ht
      · exact (length_encNat_mono (hle.trans hnL)).trans (length_encNat_le_add_one L)
      · exact ((SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
          x.terminals p ht).trans htL).trans (Nat.le_succ L)).trans ?_
    rw [h.part_length]
    exact Nat.mul_le_mul_right _ hnL

/-- Any state satisfying `GLStateInv x S` has encoded length bounded by `glStateSizeBound L`. -/
theorem length_encGLState_le_of_inv {x : AssignedInstance} {S : Algorithm.GLState}
    (h : GLStateInv x S) :
    (encGLState S).length ≤ glStateSizeBound (encAssignedInstance x).length := by
  set L := (encAssignedInstance x).length
  have hadjL : (encList (encList encNat) x.adj).length ≤ L := encAssignedInstance_adj_length_le x
  have hnL : x.adj.length ≤ L :=
    (SizedListEncoding.length_le (encA := encList encNat)
      (encL := encList (encList encNat)) x.adj).trans hadjL
  have htL : (encList encNat x.terminals).length ≤ L := encAssignedInstance_terminals_length_le x
  have hcL : (encList encNat x.capacities).length ≤ L := encAssignedInstance_capacities_length_le x
  have h1 : (encList (encList encNat) S.adj).length ≤ L * (2 * (L * (2 * (L + 1) + 1)) + 1) := by
    refine (length_encList_adj_le h.adj_bounded).trans ?_
    exact Nat.mul_le_mul hnL (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hadjL
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hnL 1)) 1))) 1)
  have h2 : (encList encNat S.alive).length ≤ L * (2 * (L + 1) + 1) := by
    refine (length_encList_le encNat S.alive (b := L + 1) fun v hv =>
      (length_encNat_mono ((h.alive_le v hv).trans hnL)).trans
        (length_encNat_le_add_one L)).trans ?_
    exact Nat.mul_le_mul_right _ (h.alive_length.trans hnL)
  have h3 : (encList encNat S.terminals).length ≤ L :=
    (length_encList_sublist encNat h.terminals_sublist).trans htL
  have h4 : (encList encNat S.capacities).length ≤ L * (2 * L + 1) := by
    refine (length_encList_le encNat S.capacities (b := L) fun c hc => by
      rcases h.capacities_le c hc with ⟨c₀, hc₀, hle⟩
      exact (length_encNat_mono hle).trans ((SizedListEncoding.length_elem_le (encA := encNat)
        (encL := encList encNat) x.capacities c₀ hc₀).trans hcL)).trans ?_
    exact Nat.mul_le_mul_right _ (h.capacities_length.trans
      ((SizedListEncoding.length_le (encA := encNat) (encL := encList encNat)
        x.capacities).trans hcL))
  obtain ⟨h5, h6⟩ :
      (encList encNat S.assignment).length ≤ L * (2 * L + 1) ∧
      (encList encNat S.part).length ≤ L * (2 * (L + 1) + 1) :=
    length_encGLState_assignment_part_le h
  simp only [encGLState_apply, encGLStateFields, length_encPair, glStateSizeBound]
  omega

/-- Every optional state reached during `Algorithm.glPartition x` has encoded length bounded by
`glStateSizeBound (encAssignedInstance x).length + 1`. -/
theorem length_encOption_encGLState_iterate_le (x : AssignedInstance) (i : ℕ) :
    (encOption encGLState
      ((fun s : Option Algorithm.GLState => s.bind Algorithm.GLState.step)^[i]
        (some (Algorithm.initialState x)))).length ≤
      glStateSizeBound (encAssignedInstance x).length + 1 := by
  cases h : (fun s : Option Algorithm.GLState => s.bind Algorithm.GLState.step)^[i]
      (some (Algorithm.initialState x)) with
  | none => simp only [encOption_none, List.length_nil, Nat.zero_le]
  | some S =>
    simp only [encOption_some, List.length_cons]
    exact Nat.add_le_add_right (length_encGLState_le_of_inv (glStateInv_iterate x i S h)) 1

end Papers.arxiv_2608_30945.PolyTime

end
