/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Statement.Main
import Mathlib.Data.Fintype.Fin
import Papers.arxiv_2608_30945.Assign.FindAssignment
import Papers.arxiv_2608_30945.Cuts.Basic
import Papers.arxiv_2608_30945.GL.GLPartition

/-!
# Correctness of Theorems 1 and 2 (`Algorithm.glSolve`)

Proves the correctness conjuncts of Theorems 1 and 2 of Section 4 for `Algorithm.glSolve`:

* `isEssential_of_isKTConnected`: in a `k`-`T`-connected graph, every terminal is essential for
  every non-terminal.
* `satisfiesFlowEssentialAssignmentCondition_of_isKTConnected`: a `k`-`T`-connected graph with
  capacities summing to `|V \ T|` satisfies the Flow-Essential Assignment Condition (proof of
  Theorem 1 in Section 4).
* `theorem_2_correct`: the second conjunct of `Theorem2Statement`, combining `FindAssignmentCorrect`
  with `theorem_6_correct`.
* `theorem_1_correct`: the second conjunct of `Theorem1Statement`, deduced from `theorem_2_correct`
  and `satisfiesFlowEssentialAssignmentCondition_of_isKTConnected`.
* Non-vacuity witnesses on a 4-vertex complete bipartite instance (`adj = [[2, 3], [2, 3], [], []]`,
  `terminals = [2, 3]`, `capacities = [1, 1]`).
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

section KTConnected

/-- In a `k`-`T`-connected graph, every terminal `t ∈ T` is essential for every non-terminal
`v ∉ T` (proof of Theorem 1 in Section 4). -/
theorem isEssential_of_isKTConnected {V : Type*} [DecidableEq V] {G : Digraph V} {T : Finset V}
    {k : ℕ} (hkt : IsKTConnected G T k) {t v : V} (ht : t ∈ T) (hv : v ∉ T) :
    IsEssential G T t v := by
  have hcard : T.card = k := hkt.left
  have hκ : terminalConnectivity G T v = k := hkt.right v hv
  have hle : terminalConnectivity (removeVertex G t) (T.erase t) v ≤ (T.erase t).card :=
    terminalConnectivity_le_card_terminals (removeVertex G t) (T.erase t) v
  have her : (T.erase t).card = T.card - 1 := Finset.card_erase_of_mem ht
  have hpos : 0 < T.card := Finset.card_pos.mpr ⟨t, ht⟩
  have hge : terminalConnectivity G T v ≤
      terminalConnectivity (removeVertex G t) (T.erase t) v + 1 :=
    terminalConnectivity_le_removeVertex_add_one G T hv ht
  exact ⟨hv, ht, by omega⟩

/-- Helper for `exists_assignment_on_finset`: fiber cardinalities when assigning `A ⊆ S` to `a`
and `S \ A` via `σ₀` into `s` (with `a ∉ s`). -/
private theorem card_filter_ite_assignment {V : Type*} [DecidableEq V]
    {S A s : Finset V} {a : V} {σ₀ : V → V} {c : V → ℕ}
    (ha : a ∉ s) (hAS : A ⊆ S) (hAcard : A.card = c a)
    (hσ₀_mem : ∀ v ∈ S \ A, σ₀ v ∈ s)
    (hσ₀_card : ∀ t ∈ s, ((S \ A).filter fun v => σ₀ v = t).card = c t) :
    ∀ t ∈ insert a s, (S.filter fun v => (if v ∈ A then a else σ₀ v) = t).card = c t := by
  intro t ht
  rcases Finset.mem_insert.mp ht with rfl | hts
  · have hfilt : S.filter (fun v => (if v ∈ A then t else σ₀ v) = t) = A := by
      ext v
      simp only [Finset.mem_filter]
      by_cases hvA : v ∈ A
      · simp only [hvA, ↓reduceIte, hAS hvA, and_self]
      · simp only [hvA, ↓reduceIte, iff_false, not_and]
        intro hvS hEq
        exact ha (hEq ▸ hσ₀_mem v (Finset.mem_sdiff.mpr ⟨hvS, hvA⟩))
    rw [hfilt, hAcard]
  · have hta : a ≠ t := fun h => ha (h ▸ hts)
    have hfilt : S.filter (fun v => (if v ∈ A then a else σ₀ v) = t) =
        (S \ A).filter (fun v => σ₀ v = t) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      by_cases hvA : v ∈ A
      · simp only [hvA, ↓reduceIte, hta, not_true_eq_false, and_false, false_and]
      · simp only [hvA, ↓reduceIte, not_false_eq_true, and_true]
    rw [hfilt]
    exact hσ₀_card t hts

/-- Partitioning a finite set `S` disjoint from `T'` into parts of prescribed sizes `c t`
summing to `|S|`. -/
private theorem exists_assignment_on_finset {V : Type*} [DecidableEq V] :
    ∀ (T' S : Finset V) (c : V → ℕ),
      Disjoint S T' → ∑ t ∈ T', c t = S.card →
      ∃ σ : V → V, (∀ v ∈ S, σ v ∈ T') ∧ ∀ t ∈ T', (S.filter fun v => σ v = t).card = c t := by
  intro T'
  induction T' using Finset.induction_on with
  | empty =>
    intro S c _ hsum
    have hS : S = ∅ := Finset.card_eq_zero.mp (by simpa only [Finset.sum_empty] using hsum.symm)
    exact ⟨id, fun v hv => absurd (hS ▸ hv) (Finset.notMem_empty v),
      fun t ht => absurd ht (Finset.notMem_empty t)⟩
  | @insert a s ha ih =>
    intro S c hdisj hsum
    rw [Finset.sum_insert ha] at hsum
    obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq (s := S) (n := c a) (by omega)
    have hS'_card : ∑ t ∈ s, c t = (S \ A).card := by
      have h1 : (S \ A).card = S.card - A.card := Finset.card_sdiff_of_subset hAS
      omega
    have hdisj' : Disjoint (S \ A) s :=
      Disjoint.mono Finset.sdiff_subset (Finset.subset_insert a s) hdisj
    obtain ⟨σ₀, hσ₀_mem, hσ₀_card⟩ := ih (S \ A) c hdisj' hS'_card
    refine ⟨fun v => if v ∈ A then a else σ₀ v, fun v hv => ?_,
      card_filter_ite_assignment ha hAS hAcard hσ₀_mem hσ₀_card⟩
    by_cases hvA : v ∈ A
    · simp only [hvA, ↓reduceIte, Finset.mem_insert, true_or]
    · simp only [hvA, ↓reduceIte, Finset.mem_insert]
      exact Or.inr (hσ₀_mem v (Finset.mem_sdiff.mpr ⟨hv, hvA⟩))

/-- **Proof of Theorem 1 (reduction to Theorem 2)**: if `G` is `k`-`T`-connected and
`∑_{t ∈ T} c_t = |V \ T|`, then `G` satisfies the Flow-Essential Assignment Condition. -/
theorem satisfiesFlowEssentialAssignmentCondition_of_isKTConnected
    {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V} {T : Finset V} {c : V → ℕ} {k : ℕ}
    (hkt : IsKTConnected G T k) (hsum : ∑ t ∈ T, c t = (univ \ T).card) :
    SatisfiesFlowEssentialAssignmentCondition G T c := by
  obtain ⟨σ, hσ_mem, hσ_card⟩ :=
    exists_assignment_on_finset T (univ \ T) c Finset.sdiff_disjoint hsum
  refine ⟨σ, fun v hv => ?_, fun t ht => ?_⟩
  · have hv' : v ∈ univ \ T := Finset.mem_sdiff.mpr ⟨mem_univ v, hv⟩
    exact isEssential_of_isKTConnected hkt (hσ_mem v hv') hv
  · have hEq : assignedTo T σ t = (univ \ T).filter (fun v => σ v = t) := by
      ext v
      simp only [assignedTo, mem_filter, mem_univ, true_and, mem_sdiff]
    rw [hEq]
    exact hσ_card t ht

end KTConnected

section Theorems12

/-- **Theorem 2** (Section 4, correctness part — second conjunct of `Theorem2Statement`):
if `G` satisfies the Flow-Essential Assignment Condition with `∑_i c_i = |V \ T|`, then
`Algorithm.glSolve I` describes a valid Győri–Lovász partition of `(G, T, c)`. -/
theorem theorem_2_correct :
    ∀ I : Instance, I.IsValid →
      SatisfiesFlowEssentialAssignmentCondition I.graph I.terminalSet I.capacity →
      I.capacities.sum = (univ \ I.terminalSet).card →
      ∃ part : Fin I.n → Fin I.n, describesPartition (Algorithm.glSolve I) part ∧
        IsGLPartition I.graph I.terminalSet I.capacity part := by
  intro I hvalid hcond _
  obtain ⟨hx_valid, hx_fe⟩ := findAssignment_spec hvalid hcond
  let x : AssignedInstance := ⟨I.adj, I.terminals, I.capacities, Algorithm.findAssignment I⟩
  obtain ⟨out, hout, part, hdesc, hgl⟩ := theorem_6_correct x hx_valid hx_fe
  refine ⟨part, ?_, hgl⟩
  unfold Algorithm.glSolve
  rw [hout, Option.getD_some]
  exact hdesc

/-- **Theorem 1** (Section 4, correctness part — second conjunct of `Theorem1Statement`):
if `G` is `k`-`T`-connected with `∑_i c_i = |V \ T|`, then `Algorithm.glSolve I` describes a
valid Győri–Lovász partition of `(G, T, c)`. -/
theorem theorem_1_correct :
    ∀ I : Instance, I.IsValid →
      IsKTConnected I.graph I.terminalSet I.terminals.length →
      I.capacities.sum = (univ \ I.terminalSet).card →
      ∃ part : Fin I.n → Fin I.n, describesPartition (Algorithm.glSolve I) part ∧
        IsGLPartition I.graph I.terminalSet I.capacity part := by
  intro I hvalid hkt hsum
  have hcap_sum : ∑ t ∈ I.terminalSet, I.capacity t = (univ \ I.terminalSet).card := by
    rw [Instance.terminalSet, Instance.capacity,
      sum_capacityOf hvalid.terminals_nodup hvalid.terminals_lt hvalid.capacities_length]
    exact hsum
  have hcond := satisfiesFlowEssentialAssignmentCondition_of_isKTConnected hkt hcap_sum
  exact theorem_2_correct I hvalid hcond hsum

end Theorems12

section NonVacuity

/-- Non-degenerate 4-vertex complete bipartite instance witnessing Theorems 1 and 2. -/
private def witnessInstance : Instance where
  adj := [[2, 3], [2, 3], [], []]
  terminals := [2, 3]
  capacities := [1, 1]

/-- Assigned version of `witnessInstance` witnessing Theorem 6. -/
private def witnessAssigned : AssignedInstance where
  adj := [[2, 3], [2, 3], [], []]
  terminals := [2, 3]
  capacities := [1, 1]
  assignment := [2, 3, 0, 0]

/-- Terminals of `witnessInstance` are vertices `2` and `3`. -/
private theorem witness_mem_T (v : Fin witnessInstance.n) :
    v ∈ witnessInstance.terminalSet ↔ (v : ℕ) = 2 ∨ (v : ℕ) = 3 := by
  rw [Instance.terminalSet, mem_terminalSetOf]
  simp only [witnessInstance, List.mem_cons, List.not_mem_nil, or_false]

/-- `witnessInstance` has 2 terminals. -/
private theorem witness_card_T : witnessInstance.terminalSet.card = 2 := by
  have hvalid : witnessInstance.IsValid := ⟨by decide, by decide, by decide, by decide⟩
  exact card_terminalSetOf hvalid.terminals_nodup hvalid.terminals_lt

/-- Every non-terminal `{0, 1}` of `witnessInstance` has an edge to every terminal `{2, 3}`. -/
private theorem witness_adj_23 {v t : Fin witnessInstance.n} (hv : (v : ℕ) = 0 ∨ (v : ℕ) = 1)
    (ht : (t : ℕ) = 2 ∨ (t : ℕ) = 3) : witnessInstance.graph.Adj v t := by
  simp only [Instance.graph, graphOf]
  rcases hv with hv | hv <;> rcases ht with ht | ht <;> rw [hv, ht] <;> decide

/-- A single edge `[v, t]` from a non-terminal to a terminal in `witnessInstance` is a terminal
path. -/
private theorem witness_terminalPath {v t : Fin witnessInstance.n}
    (hv : v ∉ witnessInstance.terminalSet) (hv01 : (v : ℕ) = 0 ∨ (v : ℕ) = 1)
    (ht : (t : ℕ) = 2 ∨ (t : ℕ) = 3) :
    IsTerminalPath witnessInstance.graph witnessInstance.terminalSet v t [v, t] := by
  have hvt : v ≠ t := fun h => by have hval := congrArg Fin.val h; omega
  refine ⟨(witness_mem_T t).mpr ht,
    ⟨List.nodup_cons.mpr ⟨by simpa only [List.mem_singleton] using hvt, List.nodup_singleton t⟩,
      rfl, rfl, List.isChain_pair.mpr (witness_adj_23 hv01 ht)⟩, ?_⟩
  intro x hx
  simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil t []), List.dropLast_singleton,
    List.mem_singleton] at hx
  exact hx ▸ hv

/-- Every non-terminal of `witnessInstance` has two vertex-disjoint paths to terminals `2` and
`3`, so its terminal connectivity is at least `2`. -/
private theorem witness_two_le_connectivity {v : Fin witnessInstance.n}
    (hv : v ∉ witnessInstance.terminalSet) (hv01 : (v : ℕ) = 0 ∨ (v : ℕ) = 1) :
    2 ≤ terminalConnectivity witnessInstance.graph witnessInstance.terminalSet v := by
  let t2 : Fin witnessInstance.n := ⟨2, by decide⟩
  let t3 : Fin witnessInstance.n := ⟨3, by decide⟩
  let P : Fin 2 → List (Fin witnessInstance.n) := fun i => if i = 0 then [v, t2] else [v, t3]
  have hdisj : ∀ x, x ∈ [v, t2] → x ∈ [v, t3] → x = v := by
    intro x h1 h2
    rw [List.mem_cons, List.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl
    · rfl
    · rcases h2 with h | h
      · exact h
      · exact absurd (congrArg Fin.val h) (by decide)
  refine IsDisjointTerminalPaths.le_terminalConnectivity (P := P) ⟨fun i => ?_, ?_, ?_⟩
  · fin_cases i
    · exact ⟨t2, by
        simp only [P, Fin.zero_eta, ↓reduceIte]
        exact witness_terminalPath hv hv01 (Or.inl rfl)⟩
    · exact ⟨t3, by simp only [P, Fin.mk_one, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
        ↓reduceIte]; exact witness_terminalPath hv hv01 (Or.inr rfl)⟩
  · intro i j hij hEq
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp only [P, Fin.zero_eta, Fin.mk_one, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
        ↓reduceIte, List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hEq
      exact absurd (congrArg Fin.val hEq) (by decide)
    · simp only [P, Fin.zero_eta, Fin.mk_one, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
        ↓reduceIte, List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hEq
      exact absurd (congrArg Fin.val hEq) (by decide)
    · exact absurd rfl hij
  · intro i j hij x hxi hxj
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hdisj x hxi hxj
    · exact hdisj x hxj hxi
    · exact absurd rfl hij

/-- `witnessInstance` is `2`-`T`-connected. -/
private theorem witness_isKTConnected :
    IsKTConnected witnessInstance.graph witnessInstance.terminalSet
      witnessInstance.terminals.length := by
  refine ⟨witness_card_T, fun v hv => ?_⟩
  have hle : terminalConnectivity witnessInstance.graph witnessInstance.terminalSet v ≤ 2 := by
    have h1 := terminalConnectivity_le_card_terminals witnessInstance.graph
      witnessInstance.terminalSet v
    rw [witness_card_T] at h1
    exact h1
  have hv01 : (v : ℕ) = 0 ∨ (v : ℕ) = 1 := by
    have hnot := (witness_mem_T v).not.mp hv
    have hvlt : (v : ℕ) < 4 := v.2
    omega
  have hge := witness_two_le_connectivity hv hv01
  have hlen : witnessInstance.terminals.length = 2 := rfl
  omega

/-- Non-vacuity witness showing that all hypotheses of Theorems 1 and 2 hold simultaneously on a
non-degenerate 4-vertex instance. -/
theorem theorems_1_2_nonvacuous :
    ∃ I : Instance, I.IsValid ∧
      IsKTConnected I.graph I.terminalSet I.terminals.length ∧
      I.capacities.sum = (univ \ I.terminalSet).card ∧
      SatisfiesFlowEssentialAssignmentCondition I.graph I.terminalSet I.capacity := by
  have hvalid : witnessInstance.IsValid := ⟨by decide, by decide, by decide, by decide⟩
  have hkt := witness_isKTConnected
  have hsum : witnessInstance.capacities.sum = (univ \ witnessInstance.terminalSet).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      witness_card_T]
    rfl
  have hcap_sum : ∑ t ∈ witnessInstance.terminalSet, witnessInstance.capacity t =
      (univ \ witnessInstance.terminalSet).card := by
    rw [Instance.terminalSet, Instance.capacity,
      sum_capacityOf hvalid.terminals_nodup hvalid.terminals_lt hvalid.capacities_length]
    exact hsum
  exact ⟨witnessInstance, hvalid, hkt, hsum,
    satisfiesFlowEssentialAssignmentCondition_of_isKTConnected hkt hcap_sum⟩

/-- Non-vacuity witness showing that all hypotheses of Theorem 6 hold simultaneously on a
non-degenerate 4-vertex assigned instance. -/
theorem theorem_6_nonvacuous :
    ∃ x : AssignedInstance, x.IsValid ∧
      IsFlowEssentialAssignment x.graph x.terminalSet x.capacity x.assignmentMap := by
  have hvalid : witnessAssigned.IsValid :=
    ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide⟩
  have hkt := witness_isKTConnected
  have hmem_T : ∀ v : Fin witnessAssigned.n,
      v ∈ witnessAssigned.terminalSet ↔ (v : ℕ) = 2 ∨ (v : ℕ) = 3 :=
    witness_mem_T
  have hassign_val : ∀ v : Fin witnessAssigned.n, (witnessAssigned.assignmentMap v : ℕ) =
      ([2, 3, 0, 0] : List ℕ).getD v 0 := fun v => by
    have hv : ([2, 3, 0, 0] : List ℕ).getD v 0 < 4 := by fin_cases v <;> decide
    simp only [AssignedInstance.assignmentMap, witnessAssigned, AssignedInstance.n,
      List.length_cons, List.length_nil, hv, ↓reduceDIte]
  refine ⟨witnessAssigned, hvalid, fun v hv => ?_, fun t ht => ?_⟩
  · have hv01 : (v : ℕ) = 0 ∨ (v : ℕ) = 1 := by
      have hnot := (hmem_T v).not.mp hv
      have hvlt : (v : ℕ) < 4 := v.2
      omega
    have hmem : witnessAssigned.assignmentMap v ∈ witnessAssigned.terminalSet := by
      rw [hmem_T, hassign_val]
      rcases hv01 with hv0 | hv1
      · rw [hv0]; exact Or.inl rfl
      · rw [hv1]; exact Or.inr rfl
    exact isEssential_of_isKTConnected hkt hmem hv
  · rcases (hmem_T t).mp ht with ht2 | ht3
    · have hset : assignedTo witnessAssigned.terminalSet witnessAssigned.assignmentMap t =
          {⟨0, by decide⟩} := by
        ext v
        simp only [assignedTo, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, ht2]
        rw [hmem_T v, hassign_val v]
        fin_cases v <;> decide
      rw [hset, Finset.card_singleton]
      simp only [AssignedInstance.capacity, capacityOf, witnessAssigned, ht2]
      rfl
    · have hset : assignedTo witnessAssigned.terminalSet witnessAssigned.assignmentMap t =
          {⟨1, by decide⟩} := by
        ext v
        simp only [assignedTo, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, ht3]
        rw [hmem_T v, hassign_val v]
        fin_cases v <;> decide
      rw [hset, Finset.card_singleton]
      simp only [AssignedInstance.capacity, capacityOf, witnessAssigned, ht3]
      rfl

end NonVacuity

end Papers.arxiv_2608_30945

end
