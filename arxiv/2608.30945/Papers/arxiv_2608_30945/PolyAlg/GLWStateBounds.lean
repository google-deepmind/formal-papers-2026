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
public import Papers.arxiv_2608_30945.Algorithm.GLWeightedPartition
public import Papers.arxiv_2608_30945.PolyAlg.GLStateBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Papers.arxiv_2608_30945.PolyAlg.ListCombinators
import Papers.arxiv_2608_30945.PolyTime.Combinators

/-!
# Encoding and state-size bounds for `GLWeightedPartition`

This file defines the binary encoding `encGLWState` for `Algorithm.GLWState` and proves
polynomial bounds on the encoded size of every state reached by `GLWState.hallDeficientSet`,
`GLWState.roundAndRemove`, and the outer loop of `Algorithm.glWeightedPartition`.

The bounds hold on arbitrary inputs (without `WeightedInstance.IsValid`), because
`ComputableInPolyTime` requires polynomial time on all encoded inputs.
-/

public section

namespace Papers.arxiv_2608_30945.PolyTime

open Turing.MultiTapeTM

/-- The binary encoding of `Algorithm.GLWState` as the tuple of its six lists. -/
enc_structure encGLWState : Algorithm.GLWState where
  adj : (encList (encList encNat)),
  alive : (encList encNat),
  terminals : (encList encNat),
  capacities : (encList encNat),
  weights : (encList encNat),
  part : (encList encNat)

/-! ### Inner loop invariants for `hallDeficientSet` and `roundAndRemove` -/

/-- One shrink step of `hallDeficientSet` always returns a sublist of its input. -/
theorem hallShrink_sublist (p : List ℕ → ℕ → Bool) (D : List ℕ) :
    (match D.find? (p D) with | some t => D.erase t | none => D).Sublist D := by
  cases D.find? (p D) with
  | none => exact List.Sublist.refl D
  | some t => exact List.erase_sublist

/-- Every iterate of the shrink step in `hallDeficientSet` is a sublist of the starting list. -/
theorem hallShrink_iterate_sublist (p : List ℕ → ℕ → Bool) (ts : List ℕ) (i : ℕ) :
    ((fun D : List ℕ => match D.find? (p D) with | some t => D.erase t | none => D)^[i] ts).Sublist
      ts := by
  induction i with
  | zero => exact List.Sublist.refl ts
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (hallShrink_sublist p _).trans ih

/-- Every element of `S.hallDeficientSet` belongs to `S.terminals`. -/
theorem hallDeficientSet_subset (S : Algorithm.GLWState) :
    ∀ d ∈ S.hallDeficientSet, d ∈ S.terminals := by
  unfold Algorithm.GLWState.hallDeficientSet Algorithm.GLWState.hallDeficientSetWith
  dsimp only
  cases hfind : S.terminals.find?
      (fun t => S.nonterminals.all fun p => decide (t ∉ S.adj.getD p [])) with
  | some t =>
    intro d hd
    simp only [List.mem_singleton] at hd
    rw [hd]
    exact List.mem_of_find?_eq_some hfind
  | none =>
    intro d hd
    have hsub := hallShrink_iterate_sublist
      (fun D t => (Algorithm.terminalMatching S.adj S.nonterminals (D.erase t)).isNone)
      S.terminals S.terminals.length
    exact hsub.subset hd

/-- The part-update fold of `GLWState.roundAndRemove` preserves length and only writes second
components of pairs in `M`. -/
theorem foldl_roundPart_mem :
    ∀ (M : List (ℕ × ℕ)) (part : List ℕ),
      (M.foldl (fun acc pt => (acc.set pt.2 pt.2).set pt.1 pt.2) part).length = part.length ∧
      ∀ x ∈ M.foldl (fun acc pt => (acc.set pt.2 pt.2).set pt.1 pt.2) part,
        (∃ pt ∈ M, x = pt.2) ∨ x ∈ part
  | [], part => ⟨rfl, fun _ hx => Or.inr hx⟩
  | pt :: rest, part => by
    simp only [List.foldl_cons]
    obtain ⟨hlen, hmem⟩ := foldl_roundPart_mem rest ((part.set pt.2 pt.2).set pt.1 pt.2)
    refine ⟨by rw [hlen, List.length_set, List.length_set], fun x hx => ?_⟩
    rcases hmem x hx with ⟨q, hq, rfl⟩ | hset
    · exact Or.inl ⟨q, List.mem_cons_of_mem pt hq, rfl⟩
    · rcases mem_set_or hset with rfl | hset2
      · exact Or.inl ⟨pt, List.mem_cons_self, rfl⟩
      · rcases mem_set_or hset2 with rfl | hpart
        · exact Or.inl ⟨pt, List.mem_cons_self, rfl⟩
        · exact Or.inr hpart

/-! ### Outer loop invariant for `Algorithm.glWeightedPartition` -/

/-- Reachability invariant for `Algorithm.GLWState` across iterations of
`Algorithm.glWeightedPartition`. -/
structure GLWStateInv (I : WeightedInstance) (S : Algorithm.GLWState) : Prop where
  /-- The adjacency list stays bounded by the original instance. -/
  adj_bounded : AdjBounded I.adj.length (encList (encList encNat) I.adj).length S.adj
  /-- At most `n` vertices remain alive. -/
  alive_length : S.alive.length ≤ I.adj.length
  /-- Every alive vertex is at most `n`. -/
  alive_le : ∀ v ∈ S.alive, v ≤ I.adj.length
  /-- The remaining terminals form a sublist of `I.terminals`. -/
  terminals_sublist : S.terminals.Sublist I.terminals
  /-- The capacity list does not grow. -/
  capacities_length : S.capacities.length ≤ I.capacities.length
  /-- Every remaining capacity is bounded by some original capacity. -/
  capacities_le : ∀ c ∈ S.capacities, ∃ c₀ ∈ I.capacities, c ≤ c₀
  /-- The weights list never changes. -/
  weights_eq : S.weights = I.weights
  /-- The part list keeps length `n`. -/
  part_length : S.part.length = I.adj.length
  /-- Every part entry is at most `n` or an original terminal. -/
  part_mem : ∀ p ∈ S.part, p ≤ I.adj.length ∨ p ∈ I.terminals

/-- `Algorithm.initialWState I` satisfies `GLWStateInv I`. -/
theorem glWStateInv_initialWState (I : WeightedInstance) :
    GLWStateInv I (Algorithm.initialWState I) where
  adj_bounded := adjBounded_normalize I.adj I.terminals
  alive_length := by simp only [Algorithm.initialWState, List.length_range, le_refl]
  alive_le v hv := by
    simp only [Algorithm.initialWState, List.mem_range] at hv
    exact Nat.le_of_lt hv
  terminals_sublist := List.Sublist.refl _
  capacities_length := le_refl _
  capacities_le c hc := ⟨c, hc, le_refl c⟩
  weights_eq := rfl
  part_length := by simp only [Algorithm.initialWState, List.length_replicate]
  part_mem p hp := by
    simp only [Algorithm.initialWState, List.mem_replicate] at hp
    exact Or.inl (by omega)

/-- `GLWState.removeTerminal` preserves `GLWStateInv`. -/
private theorem glWStateInv_removeTerminal {I : WeightedInstance} {S : Algorithm.GLWState}
    (h : GLWStateInv I S) (i : ℕ) : GLWStateInv I (S.removeTerminal i) where
  adj_bounded := adjBounded_deleteVertex h.adj_bounded _
  alive_length := (List.erase_sublist.length_le).trans h.alive_length
  alive_le v hv := h.alive_le v (List.erase_sublist.subset hv)
  terminals_sublist := (List.eraseIdx_sublist _ _).trans h.terminals_sublist
  capacities_length := (List.eraseIdx_sublist _ _).length_le.trans h.capacities_length
  capacities_le c hc := h.capacities_le c ((List.eraseIdx_sublist _ _).subset hc)
  weights_eq := h.weights_eq
  part_length := by simp only [Algorithm.GLWState.removeTerminal, List.length_set, h.part_length]
  part_mem p hp := by
    rcases mem_set_or hp with rfl | hp'
    · rcases getD_eq_or_mem S.terminals i 0 with h0 | ht
      · exact Or.inl (by omega)
      · exact Or.inr (h.terminals_sublist.subset ht)
    · exact h.part_mem p hp'

/-- `GLWState.contract` preserves `GLWStateInv` when the target terminal is at most `n`. -/
private theorem glWStateInv_contract {I : WeightedInstance} {S : Algorithm.GLWState}
    (h : GLWStateInv I S) (p : ℕ) {t : ℕ} (ht : t ≤ I.adj.length) :
    GLWStateInv I (S.contract p t) where
  adj_bounded := adjBounded_contractInto h.adj_bounded p ht
  alive_length := (List.erase_sublist.length_le).trans h.alive_length
  alive_le u hu := h.alive_le u (List.erase_sublist.subset hu)
  terminals_sublist := h.terminals_sublist
  capacities_length := by
    simp only [Algorithm.GLWState.contract, List.length_modify]
    exact h.capacities_length
  capacities_le c hc := by
    rcases mem_modify_or hc with hc' | ⟨c', hc', rfl⟩
    · exact h.capacities_le c hc'
    · rcases h.capacities_le c' hc' with ⟨c₀, hc₀, hle⟩
      exact ⟨c₀, hc₀, (Nat.sub_le c' _).trans hle⟩
  weights_eq := h.weights_eq
  part_length := by simp only [Algorithm.GLWState.contract, List.length_set, h.part_length]
  part_mem u hu := by
    rcases mem_set_or hu with rfl | hu'
    · exact Or.inl ht
    · exact h.part_mem u hu'

/-- `GLWState.removeSafeEdge` preserves `GLWStateInv`. -/
private theorem glWStateInv_removeSafeEdge {I : WeightedInstance} {S S' : Algorithm.GLWState}
    {M : List (ℕ × ℕ)} (h : GLWStateInv I S) (hr : S.removeSafeEdge M = some S') :
    GLWStateInv I S' := by
  unfold Algorithm.GLWState.removeSafeEdge Algorithm.GLWState.removeSafeEdgeWith at hr
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hr
  rcases hr with ⟨E, _, α, _, e, _, rfl⟩
  exact {
    adj_bounded := adjBounded_deleteArc h.adj_bounded e.1 e.2
    alive_length := h.alive_length
    alive_le := h.alive_le
    terminals_sublist := h.terminals_sublist
    capacities_length := h.capacities_length
    capacities_le := h.capacities_le
    weights_eq := h.weights_eq
    part_length := h.part_length
    part_mem := h.part_mem }

/-- `GLWState.roundAndRemove` preserves `GLWStateInv`. -/
private theorem glWStateInv_roundAndRemove {I : WeightedInstance} {S S' : Algorithm.GLWState}
    (h : GLWStateInv I S) (hr : S.roundAndRemove = some S') : GLWStateInv I S' := by
  unfold Algorithm.GLWState.roundAndRemove Algorithm.GLWState.roundAndRemoveWith at hr
  have hD_eq : S.hallDeficientSetWith Algorithm.terminalMatching = S.hallDeficientSet := rfl
  simp only [hD_eq, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hr
  rcases hr with ⟨M, hM, rfl⟩
  have hDsub := hallDeficientSet_subset S
  have hMsnd := snd_mem_of_terminalMatching_eq_some hM
  obtain ⟨hlen, hfold⟩ := foldl_roundPart_mem M (S.part.set (S.hallDeficientSet.headD 0)
    (S.hallDeficientSet.headD 0))
  exact {
    adj_bounded := adjBounded_deleteVertices h.adj_bounded _
    alive_length := (List.length_filter_le _ S.alive).trans h.alive_length
    alive_le := fun v hv => h.alive_le v (List.mem_filter.mp hv).left
    terminals_sublist :=
      (map_fst_filter_zip_sublist S.terminals S.capacities _).trans h.terminals_sublist
    capacities_length :=
      (map_snd_filter_zip_sublist S.terminals S.capacities _).length_le.trans h.capacities_length
    capacities_le := fun c hc =>
      h.capacities_le c ((map_snd_filter_zip_sublist S.terminals S.capacities _).subset hc)
    weights_eq := h.weights_eq
    part_length := by rw [hlen, List.length_set, h.part_length]
    part_mem := fun u hu => by
      rcases hfold u hu with ⟨pt, hpt, rfl⟩ | hset
      · have hmemD : pt.2 ∈ S.hallDeficientSet :=
          List.erase_sublist.subset (hMsnd pt hpt)
        exact Or.inr (h.terminals_sublist.subset (hDsub pt.2 hmemD))
      · rcases mem_set_or hset with rfl | hpart
        · rcases headD_eq_or_mem S.hallDeficientSet 0 with h0 | hd
          · exact Or.inl (by omega)
          · exact Or.inr (h.terminals_sublist.subset (hDsub _ hd))
        · exact h.part_mem u hpart }

/-- `GLWState.step` preserves `GLWStateInv`. -/
theorem glWStateInv_step {I : WeightedInstance} {S S' : Algorithm.GLWState}
    (h : GLWStateInv I S) (hstep : S.step = some S') : GLWStateInv I S' := by
  unfold Algorithm.GLWState.step Algorithm.GLWState.stepWith at hstep
  split at hstep
  · cases hstep; exact h
  · cases hidx : S.capacities.findIdx? (fun c => decide (c = 0)) with
    | some i =>
      rw [hidx] at hstep; cases hstep
      exact glWStateInv_removeTerminal h i
    | none =>
      rw [hidx] at hstep
      cases hleaf : Algorithm.findLeaf S.adj S.terminals S.nonterminals with
      | some p =>
        rw [hleaf] at hstep; cases hstep
        have ht : ((S.adj.getD p []).headD 0) ≤ I.adj.length := by
          rcases headD_eq_or_mem (S.adj.getD p []) 0 with h0 | hmem
          · omega
          · rcases getD_eq_or_mem S.adj p [] with hnil | hrow
            · rw [hnil] at hmem; cases hmem
            · exact h.adj_bounded.entry_le _ hrow _ hmem
        exact glWStateInv_contract h p ht
      | none =>
        rw [hleaf] at hstep
        cases hm : Algorithm.terminalMatching S.adj S.nonterminals S.terminals with
        | some M =>
          rw [hm] at hstep
          exact glWStateInv_removeSafeEdge h hstep
        | none =>
          rw [hm] at hstep
          exact glWStateInv_roundAndRemove h hstep

/-- Every state reached by iterating `Option.bind GLWState.step` from `some (initialWState I)`
satisfies `GLWStateInv I`. -/
theorem glWStateInv_iterate (I : WeightedInstance) (i : ℕ) :
    ∀ S, (fun s : Option Algorithm.GLWState => s.bind Algorithm.GLWState.step)^[i]
      (some (Algorithm.initialWState I)) = some S → GLWStateInv I S := by
  induction i with
  | zero =>
    intro S hS
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hS
    rw [← hS]
    exact glWStateInv_initialWState I
  | succ i ih =>
    intro S hS
    rw [Function.iterate_succ_apply'] at hS
    rcases Option.bind_eq_some_iff.mp hS with ⟨S₀, hS₀, hstep⟩
    exact glWStateInv_step (ih S₀ hS₀) hstep

/-- Explicit polynomial upper bound on `(encGLWState S).length` in terms of the encoded weighted
instance length `L`. -/
@[expose] def glWStateSizeBound (L : ℕ) : ℕ :=
  2 * (L * (2 * (L * (2 * (L + 1) + 1)) + 1)) +
    6 * (L * (2 * (L + 1) + 1)) + 2 * (L * (2 * L + 1)) + 4 * L + 10

/-- Any state satisfying `GLWStateInv I S` has encoded length bounded by `glWStateSizeBound L`. -/
theorem length_encGLWState_le_of_inv {I : WeightedInstance} {S : Algorithm.GLWState}
    (h : GLWStateInv I S) :
    (encGLWState S).length ≤ glWStateSizeBound (encWeightedInstance I).length := by
  set L := (encWeightedInstance I).length
  have hadjL : (encList (encList encNat) I.adj).length ≤ L := encWeightedInstance_adj_length_le I
  have hnL : I.adj.length ≤ L :=
    (SizedListEncoding.length_le (encA := encList encNat)
      (encL := encList (encList encNat)) I.adj).trans hadjL
  have htL : (encList encNat I.terminals).length ≤ L := encWeightedInstance_terminals_length_le I
  have hcL : (encList encNat I.capacities).length ≤ L := encWeightedInstance_capacities_length_le I
  have hwL : (encList encNat I.weights).length ≤ L := encWeightedInstance_weights_length_le I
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
        (encL := encList encNat) I.capacities c₀ hc₀).trans hcL)).trans ?_
    exact Nat.mul_le_mul_right _ (h.capacities_length.trans
      ((SizedListEncoding.length_le (encA := encNat) (encL := encList encNat)
        I.capacities).trans hcL))
  have h5 : (encList encNat S.weights).length ≤ L := by rw [h.weights_eq]; exact hwL
  have h6 : (encList encNat S.part).length ≤ L * (2 * (L + 1) + 1) := by
    refine (length_encList_le encNat S.part (b := L + 1) fun p hp => by
      rcases h.part_mem p hp with hle | ht
      · exact (length_encNat_mono (hle.trans hnL)).trans (length_encNat_le_add_one L)
      · exact ((SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
          I.terminals p ht).trans htL).trans (Nat.le_succ L)).trans ?_
    rw [h.part_length]
    exact Nat.mul_le_mul_right _ hnL
  simp only [encGLWState_apply, encGLWStateFields, length_encPair, glWStateSizeBound]
  omega

/-- Every optional state reached during `Algorithm.glWeightedPartition I` has encoded length
bounded by `glWStateSizeBound (encWeightedInstance I).length + 1`. -/
theorem length_encOption_encGLWState_iterate_le (I : WeightedInstance) (i : ℕ) :
    (encOption encGLWState
      ((fun s : Option Algorithm.GLWState => s.bind Algorithm.GLWState.step)^[i]
        (some (Algorithm.initialWState I)))).length ≤
      glWStateSizeBound (encWeightedInstance I).length + 1 := by
  cases h : (fun s : Option Algorithm.GLWState => s.bind Algorithm.GLWState.step)^[i]
      (some (Algorithm.initialWState I)) with
  | none => simp only [encOption_none, List.length_nil, Nat.zero_le]
  | some S =>
    simp only [encOption_some, List.length_cons]
    exact Nat.add_le_add_right (length_encGLWState_le_of_inv (glWStateInv_iterate I i S h)) 1

end Papers.arxiv_2608_30945.PolyTime

end
