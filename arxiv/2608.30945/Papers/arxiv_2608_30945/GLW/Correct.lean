/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Assign.MinCostSplit
public import Papers.arxiv_2608_30945.GLW.Invariant
public import Papers.arxiv_2608_30945.GLW.Oracles
public import Papers.arxiv_2608_30945.Statement.Main
import Papers.arxiv_2608_30945.Cuts.Basic
import Papers.arxiv_2608_30945.GL.Theorems
import Papers.arxiv_2608_30945.GLW.BasicSteps
import Papers.arxiv_2608_30945.GLW.RoundAndRemove
import Papers.arxiv_2608_30945.GLW.SafeEdge

/-!
# Correctness of `GLWeightedPartition` and Theorems 4 and 3

Follows the run of `Algorithm.glWeightedPartitionWith` (Algorithm 4 with arbitrary matching and
minimum-cost split-assignment oracles) as in the proof of Theorem 4:

* `stepWith_spec`: for any pair of oracles meeting `IsMatchingOracle` and
  `IsSplitAssignmentOracle`, every call to `Algorithm.GLWState.stepWith` succeeds, preserves
  `GLWInv`, fixes empty states, and strictly decreases `glwMeasure` on nonempty states (combining
  `removeTerminal_step`, `contract_step`, `lemma_5_5_with`, and `roundAndRemoveWith_step`).
* `glWeightedSolveWith_correct`: for every pair of oracles meeting the specs and every instance
  meeting Theorem 4's hypotheses, `Algorithm.glWeightedPartitionWith` terminates within
  `Algorithm.glWeightedBudget I` steps and `Algorithm.glWeightedSolveWith` describes a valid
  weighted partition (`IsWeightedPartition`).
* `theorem_4_correct`: the correctness part (second conjunct) of `Theorem4Statement`, specialized
  from `glWeightedSolveWith_correct` to `Algorithm.terminalMatching` and
  `Algorithm.GLWState.minCostSplitAssignment`.
* `theorem_3_correct`: the correctness part (second conjunct) of `Theorem3Statement`, deriving the
  Flow-Essential Split-Assignment Condition from `k`-`T`-connectivity and applying
  `theorem_4_correct`.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

section MainRun

/-- Under `HasPositiveWeights I` and `GLWInv I S`, a nonempty live set implies a nonempty live
terminal set. -/
private lemma terminals_ne_nil_of_alive_ne_nil {I : WeightedInstance} {S : Algorithm.GLWState}
    (hpos : HasPositiveWeights I) (h : GLWInv I S) (halive : S.alive ≠ []) :
    S.terminals ≠ [] := by
  intro hnil
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil S.alive halive
  have hv_lt : v < I.n := h.alive_lt v hv
  have hv_notT : v ∉ S.terminals := by rw [hnil]; exact List.not_mem_nil
  have hv_notOrig : v ∉ I.terminals := fun hm => hv_notT ((h.terminals_iff_orig v hv).mpr hm)
  have hw_pos : 0 < I.weights.getD v 0 := by
    have hnot : (⟨v, hv_lt⟩ : Fin I.n) ∉ I.terminalSet := by
      rw [WeightedInstance.terminalSet, mem_terminalSetOf]; exact hv_notOrig
    exact hpos ⟨v, hv_lt⟩ hnot
  obtain ⟨α, hα⟩ := h.split_cond
  have hT_empty : liveTerminalSet S.adj S.alive S.terminals = ∅ := by
    ext x
    simp only [liveTerminalSet, Finset.mem_filter, Finset.mem_univ, true_and, hnil,
      List.not_mem_nil, Finset.notMem_empty]
  have hsum := hα.isSplitAssignment ⟨⟨v, h.adj_len.symm ▸ hv_lt⟩, hv⟩ (by
    rw [hT_empty]; exact Finset.notMem_empty _)
  dsimp only at hsum
  rw [hT_empty, Finset.sum_empty, h.weights_eq] at hsum
  omega

/-- Postcondition of one step of `GLWeightedPartition` (`Algorithm.GLWState.stepWith`): the step
succeeds with successor `S'`, preserves `GLWInv I`, fixes empty states, and strictly decreases
`glwMeasure` on nonempty states. -/
structure GLWStepSpec (I : WeightedInstance) (S S' : Algorithm.GLWState)
    (res : Option Algorithm.GLWState) : Prop where
  /-- The step returns `some S'`. -/
  eq_some : res = some S'
  /-- The successor state satisfies the run invariant. -/
  inv : GLWInv I S'
  /-- Empty states are fixed. -/
  fix_empty : S.alive = [] → S' = S
  /-- Nonempty states strictly decrease `glwMeasure`. -/
  measure_lt : S.alive ≠ [] → glwMeasure S' < glwMeasure S

/-- Postcondition of `k` iterations of `Algorithm.GLWState.stepWith`: the iteration succeeds at a
state `S'` satisfying `GLWInv I`, with either `S'.alive = []` or
`glwMeasure S' + k ≤ glwMeasure S`. -/
structure GLWIterateSpec (I : WeightedInstance) (k : ℕ) (S S' : Algorithm.GLWState)
    (res : Option Algorithm.GLWState) : Prop where
  /-- `k` steps return `some S'`. -/
  eq_some : res = some S'
  /-- The reached state satisfies the run invariant. -/
  inv : GLWInv I S'
  /-- Either all vertices are removed or `glwMeasure` dropped by at least `k`. -/
  progress : S'.alive = [] ∨ glwMeasure S' + k ≤ glwMeasure S

/-- One iteration of `Algorithm.GLWState.stepWith` preserves `GLWInv I`, fixes empty states, and
strictly decreases `glwMeasure` on nonempty states for any oracles meeting the specs. -/
theorem stepWith_spec {I : WeightedInstance} {S : Algorithm.GLWState}
    {matchOracle : Algorithm.MatchingOracle} {assignOracle : Algorithm.SplitAssignmentOracle}
    (hMatch : IsMatchingOracle matchOracle) (hAssign : IsSplitAssignmentOracle assignOracle)
    (hpos : HasPositiveWeights I) (h : GLWInv I S) :
    ∃ S', GLWStepSpec I S S' (S.stepWith matchOracle assignOracle) := by
  by_cases hempty : S.alive = []
  · refine ⟨S, ⟨?_, h, fun _ => rfl, fun hne => absurd hempty hne⟩⟩
    simp only [Algorithm.GLWState.stepWith, hempty, ↓reduceIte]
  · unfold Algorithm.GLWState.stepWith
    simp only [hempty, ↓reduceIte]
    cases hcap : S.capacities.findIdx? (· = 0) with
    | some i =>
      obtain ⟨hinv', hlt⟩ := removeTerminal_step hpos h hcap
      exact ⟨S.removeTerminal i, ⟨rfl, hinv', fun he => absurd he hempty, fun _ => hlt⟩⟩
    | none =>
      cases hleaf : Algorithm.findLeaf S.adj S.terminals S.nonterminals with
      | some p =>
        obtain ⟨hinv', hlt⟩ := contract_step h hleaf
        exact ⟨S.contract p ((S.adj.getD p []).headD 0),
          ⟨rfl, hinv', fun he => absurd he hempty, fun _ => hlt⟩⟩
      | none =>
        cases hmatch : matchOracle S.adj S.nonterminals S.terminals with
        | some M =>
          have hneT := terminals_ne_nil_of_alive_ne_nil hpos h hempty
          obtain ⟨S', hstep, hinv', hlt⟩ := lemma_5_5_with hMatch hAssign h hneT hleaf hmatch
          exact ⟨S', ⟨hstep, hinv', fun he => absurd he hempty, fun _ => hlt⟩⟩
        | none =>
          obtain ⟨S', hstep, hinv', hlt⟩ := roundAndRemoveWith_step hMatch h hcap hmatch
          exact ⟨S', ⟨hstep, hinv', fun he => absurd he hempty, fun _ => hlt⟩⟩

/-- `k` iterations of `GLWState.stepWith` from a state satisfying `GLWInv I` succeed, preserve
`GLWInv I`, and either empty `alive` or decrease `glwMeasure` by at least `k`. -/
theorem iterate_stepWith_spec {I : WeightedInstance}
    {matchOracle : Algorithm.MatchingOracle} {assignOracle : Algorithm.SplitAssignmentOracle}
    (hMatch : IsMatchingOracle matchOracle) (hAssign : IsSplitAssignmentOracle assignOracle)
    (hpos : HasPositiveWeights I) :
    ∀ (k : ℕ) (S : Algorithm.GLWState), GLWInv I S →
      ∃ S', GLWIterateSpec I k S S'
        ((fun s : Option Algorithm.GLWState =>
          s.bind fun S => S.stepWith matchOracle assignOracle)^[k] (some S))
  | 0, S, h => ⟨S, ⟨rfl, h, Or.inr (Nat.le_refl _)⟩⟩
  | k + 1, S, h => by
    obtain ⟨S₁, hiter⟩ := iterate_stepWith_spec hMatch hAssign hpos k S h
    rw [Function.iterate_succ_apply', hiter.eq_some, Option.bind_some]
    obtain ⟨S₂, hstep⟩ := stepWith_spec hMatch hAssign hpos hiter.inv
    refine ⟨S₂, ⟨hstep.eq_some, hstep.inv, ?_⟩⟩
    by_cases hempty : S₁.alive = []
    · left
      rw [hstep.fix_empty hempty]
      exact hempty
    · rcases hiter.progress with h0 | hle
      · exact absurd h0 hempty
      · right
        have hlt := hstep.measure_lt hempty
        omega

/-- **Algorithm 4 correctness for arbitrary oracles**: for every matching oracle satisfying
`IsMatchingOracle`, every split-assignment oracle satisfying `IsSplitAssignmentOracle`, and every
valid weighted instance `I` with positive non-terminal weights satisfying the Flow-Essential
Split-Assignment Condition, `Algorithm.glWeightedPartitionWith matchOracle assignOracle I` ends
within `Algorithm.glWeightedBudget I` steps and `Algorithm.glWeightedSolveWith matchOracle
assignOracle I` describes a valid weighted partition (`IsWeightedPartition`). -/
theorem glWeightedSolveWith_correct
    {matchOracle : Algorithm.MatchingOracle} {assignOracle : Algorithm.SplitAssignmentOracle}
    (hMatch : IsMatchingOracle matchOracle) (hAssign : IsSplitAssignmentOracle assignOracle)
    (I : WeightedInstance) (hval : I.IsValid) (hpos : HasPositiveWeights I)
    (hsplit : SatisfiesSplitAssignmentCondition I.graph I.terminalSet I.capacity I.weight) :
    Algorithm.glWeightedPartitionWith matchOracle assignOracle I =
        some (Algorithm.glWeightedSolveWith matchOracle assignOracle I) ∧
      ∃ part : Fin I.n → Fin I.n,
        describesPartition (Algorithm.glWeightedSolveWith matchOracle assignOracle I) part ∧
        IsWeightedPartition I part := by
  have hinit : GLWInv I (Algorithm.initialWState I) := GLWInv.initial hval hsplit
  have hbudget : glwMeasure (Algorithm.initialWState I) = Algorithm.glWeightedBudget I := by
    unfold glwMeasure Algorithm.initialWState Algorithm.glWeightedBudget
    rw [List.length_range]
  obtain ⟨S', hiter⟩ := iterate_stepWith_spec hMatch hAssign hpos
    (Algorithm.glWeightedBudget I) (Algorithm.initialWState I) hinit
  have hempty : S'.alive = [] := by
    rcases hiter.progress with h0 | hle
    · exact h0
    · rw [hbudget] at hle
      have hzero : S'.alive.length = 0 := by unfold glwMeasure at hle; omega
      exact List.eq_nil_of_length_eq_zero hzero
  have hpart : Algorithm.glWeightedPartitionWith matchOracle assignOracle I = some S'.part := by
    unfold Algorithm.glWeightedPartitionWith
    rw [hiter.eq_some]
    simp only [hempty, ↓reduceIte]
  have hsolve : Algorithm.glWeightedSolveWith matchOracle assignOracle I = S'.part := by
    unfold Algorithm.glWeightedSolveWith
    rw [hpart]
    rfl
  rw [hsolve]
  exact ⟨hpart, partitionOf I.n S'.part, hiter.inv.toIsWeightedPartition hval hempty⟩

/-- **Theorem 4 (correctness part)**: for every valid weighted instance `I` with positive
non-terminal weights satisfying the Flow-Essential Split-Assignment Condition,
`Algorithm.glWeightedSolve I` describes a valid weighted partition (`IsWeightedPartition`). -/
theorem theorem_4_correct :
    ∀ I : WeightedInstance, I.IsValid → HasPositiveWeights I →
      SatisfiesSplitAssignmentCondition I.graph I.terminalSet I.capacity I.weight →
      ∃ part : Fin I.n → Fin I.n, describesPartition (Algorithm.glWeightedSolve I) part ∧
        IsWeightedPartition I part := fun I hval hpos hsplit =>
  (glWeightedSolveWith_correct terminalMatching_isMatchingOracle
    minCostSplitAssignment_isSplitAssignmentOracle I hval hpos hsplit).right

end MainRun

section Theorem3

/-- Greedily distributing an integer amount `m ≤ ∑_{t ∈ T} c_t` among terminals `T` without
exceeding capacities `c`. -/
private lemma exists_distribute_single {V : Type*} :
    ∀ (T : Finset V) (c : V → ℕ) (m : ℕ), m ≤ ∑ t ∈ T, c t →
      ∃ β : V → ℕ, ∑ t ∈ T, β t = m ∧ ∀ t ∈ T, β t ≤ c t := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro c m hm
    simp only [Finset.sum_empty, Nat.le_zero] at hm
    exact ⟨fun _ => 0, by simp only [Finset.sum_empty, hm],
      fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert t₀ S ht₀ ih =>
    intro c m hm
    rw [Finset.sum_insert ht₀] at hm
    let d := min m (c t₀)
    have hd_le_m : d ≤ m := Nat.min_le_left _ _
    have hd_le_c : d ≤ c t₀ := Nat.min_le_right _ _
    have hrem : m - d ≤ ∑ t ∈ S, c t := by omega
    obtain ⟨β', hsum', hle'⟩ := ih c (m - d) hrem
    refine ⟨fun t => if t = t₀ then d else β' t, ?_, ?_⟩
    · rw [Finset.sum_insert ht₀]
      simp only [↓reduceIte]
      have hcongr : ∑ t ∈ S, (if t = t₀ then d else β' t) = ∑ t ∈ S, β' t := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have hne : t ≠ t₀ := fun heq => ht₀ (heq ▸ ht)
        simp only [hne, ↓reduceIte]
      rw [hcongr, hsum']
      omega
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | htS
      · simp only [↓reduceIte]; exact hd_le_c
      · simp only [show t ≠ t₀ from fun heq => ht₀ (heq ▸ htS), ↓reduceIte]
        exact hle' t htS

/-- Greedily distributing the weights of a set `S` of vertices among terminals `T` when
`∑_{v ∈ S} w_v ≤ ∑_{t ∈ T} c_t`. -/
private lemma exists_distribute_set {V : Type*} (T : Finset V) :
    ∀ (S : Finset V) (c w : V → ℕ), ∑ v ∈ S, w v ≤ ∑ t ∈ T, c t →
      ∃ α : V → V → ℕ, (∀ v ∈ S, ∑ t ∈ T, α v t = w v) ∧ ∀ t ∈ T, ∑ v ∈ S, α v t ≤ c t := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro c w _
    exact ⟨fun _ _ => 0, fun _ h => absurd h (Finset.notMem_empty _),
      fun _ _ => by simp only [Finset.sum_empty, Nat.zero_le]⟩
  | @insert v₀ R hv₀ ih =>
    intro c w hle
    rw [Finset.sum_insert hv₀] at hle
    obtain ⟨β, hβ_sum, hβ_le⟩ := exists_distribute_single T c (w v₀) (by omega)
    let c' : V → ℕ := fun t => c t - β t
    have hrem : ∑ v ∈ R, w v ≤ ∑ t ∈ T, c' t := by
      have hadd : ∑ t ∈ T, c' t + ∑ t ∈ T, β t = ∑ t ∈ T, c t := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t ht => Nat.sub_add_cancel (hβ_le t ht)
      omega
    obtain ⟨α', hα'_sum, hα'_le⟩ := ih c' w hrem
    refine ⟨fun v t => if v = v₀ then β t else α' v t, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvR
      · simp only [↓reduceIte]; exact hβ_sum
      · simp only [show v ≠ v₀ from fun heq => hv₀ (heq ▸ hvR), ↓reduceIte]
        exact hα'_sum v hvR
    · intro t ht
      rw [Finset.sum_insert hv₀]
      simp only [↓reduceIte]
      have hcongr : ∑ v ∈ R, (if v = v₀ then β t else α' v t) = ∑ v ∈ R, α' v t := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have hne : v ≠ v₀ := fun heq => hv₀ (heq ▸ hv)
        simp only [hne, ↓reduceIte]
      rw [hcongr]
      have hle_t := hα'_le t ht
      have hβ_t := hβ_le t ht
      dsimp only [c'] at hle_t
      omega

/-- A `k`-`T`-connected graph with `∑_{v ∈ V \ T} w_v ≤ ∑_{t ∈ T} c_t` satisfies the
Flow-Essential Split-Assignment Condition (proof of Theorem 3). -/
theorem satisfiesSplitAssignmentCondition_of_isKTConnected {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {T : Finset V} {k : ℕ} {c w : V → ℕ}
    (hkt : IsKTConnected G T k)
    (hfit : ∑ v ∈ Finset.univ \ T, w v ≤ ∑ t ∈ T, c t) :
    SatisfiesSplitAssignmentCondition G T c w := by
  have hS_eq : Finset.univ.filter (· ∉ T) = Finset.univ \ T := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  obtain ⟨α, hα_sum, hα_le⟩ := exists_distribute_set T (Finset.univ \ T) c w hfit
  refine ⟨α, ?_, ?_, ?_⟩
  · intro v hv
    exact hα_sum v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)
  · intro v hv t ht _
    exact isEssential_of_isKTConnected hkt ht hv
  · intro t ht
    rw [hS_eq]
    exact hα_le t ht

/-- **Theorem 3 (correctness part)**: for every valid `k`-`T`-connected weighted instance `I` with
positive non-terminal weights and `∑_{v ∈ V \ T} w_v ≤ ∑_{t ∈ T} c_t`,
`Algorithm.glWeightedSolve I` describes a valid weighted partition (`IsWeightedPartition`). -/
theorem theorem_3_correct :
    ∀ I : WeightedInstance, I.IsValid → HasPositiveWeights I → WeightFitsCapacity I →
      IsKTConnected I.graph I.terminalSet I.terminals.length →
      ∃ part : Fin I.n → Fin I.n, describesPartition (Algorithm.glWeightedSolve I) part ∧
        IsWeightedPartition I part := fun I hval hpos hfit hkt =>
  theorem_4_correct I hval hpos (satisfiesSplitAssignmentCondition_of_isKTConnected hkt hfit)

end Theorem3

section NonVacuity

/-- Concrete 3-vertex `2`-`T`-connected weighted graph for `theorem_3_correct` and
`theorem_4_correct`. -/
private abbrev witnessGLW : WeightedInstance where
  adj := [[1, 2], [], []]
  terminals := [1, 2]
  capacities := [1, 1]
  weights := [2, 0, 0]

/-- `witnessGLW` is `2`-`T`-connected. -/
private theorem witnessGLW_isKTConnected :
    IsKTConnected witnessGLW.graph witnessGLW.terminalSet witnessGLW.terminals.length := by
  refine ⟨by decide, fun v hv => ?_⟩
  fin_cases v
  · have hle := terminalConnectivity_le_card_terminals witnessGLW.graph witnessGLW.terminalSet 0
    have hcard : witnessGLW.terminalSet.card = 2 := by decide
    let P : Fin 2 → List (Fin 3) := fun i => if i.val = 0 then [0, 1] else [0, 2]
    have hP : IsDisjointTerminalPaths witnessGLW.graph witnessGLW.terminalSet 0 P := by
      refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij x hxi hxj => ?_⟩
      · fin_cases i
        · refine ⟨1, by decide, ⟨by decide, rfl, rfl, ?_⟩, by decide⟩
          exact List.isChain_cons_cons.mpr
            ⟨by dsimp only [WeightedInstance.graph, graphOf]; decide, List.isChain_singleton _⟩
        · refine ⟨2, by decide, ⟨by decide, rfl, rfl, ?_⟩, by decide⟩
          exact List.isChain_cons_cons.mpr
            ⟨by dsimp only [WeightedInstance.graph, graphOf]; decide, List.isChain_singleton _⟩
      · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
      · fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · fin_cases x <;> simp only [P] at hxi hxj <;>
            first | rfl | exact absurd hxi (by decide) | exact absurd hxj (by decide)
        · fin_cases x <;> simp only [P] at hxi hxj <;>
            first | rfl | exact absurd hxi (by decide) | exact absurd hxj (by decide)
        · exact absurd rfl hij
    have hle2 : terminalConnectivity witnessGLW.graph witnessGLW.terminalSet 0 ≤ 2 := hcard ▸ hle
    exact le_antisymm hle2 hP.le_terminalConnectivity
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv

/-- Non-vacuity witness for `theorem_3_correct` and `theorem_4_correct` on a 3-vertex
`2`-`T`-connected weighted graph (`0 → 1`, `0 → 2`, terminals `[1, 2]`, capacities `[1, 1]`,
weights `[2, 0, 0]`): all hypotheses hold simultaneously on a non-degenerate input. -/
example :
    ∃ I : WeightedInstance, I.IsValid ∧ HasPositiveWeights I ∧ WeightFitsCapacity I ∧
      IsKTConnected I.graph I.terminalSet I.terminals.length ∧
      SatisfiesSplitAssignmentCondition I.graph I.terminalSet I.capacity I.weight := by
  have hpos : HasPositiveWeights witnessGLW := by
    intro v hv; fin_cases v <;> revert hv <;> decide
  have hfit : WeightFitsCapacity witnessGLW := by
    unfold WeightFitsCapacity; decide
  exact ⟨witnessGLW, ⟨⟨by decide, by decide, by decide, rfl⟩, rfl⟩, hpos, hfit,
    witnessGLW_isKTConnected,
    satisfiesSplitAssignmentCondition_of_isKTConnected witnessGLW_isKTConnected hfit⟩

end NonVacuity

end Papers.arxiv_2608_30945

end
