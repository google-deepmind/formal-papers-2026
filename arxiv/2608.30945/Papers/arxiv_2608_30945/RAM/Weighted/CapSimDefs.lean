/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Algorithm.GLWeightedPartition
public import Papers.arxiv_2608_30945.RAM.Bridge.SplitCost
public import Papers.arxiv_2608_30945.Statement.Main

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD

/-!
# Capacity equivalence, capacity-insensitive oracles, and `lowerCapacities`

Foundational definitions and properties for the capacity-lowering simulation of Algorithm 4
(`Papers.arxiv_2608_30945.RAM.Weighted.CapSim`):

* `liveWeight` and `CapRel`: total weight of live non-terminals and state equivalence up to
  capacities strictly exceeding `liveWeight S`.
* `OptCapRel`: lifted capacity equivalence on `Option Algorithm.GLWState`.
* `IsCapInsensitive` and `flowSplitAssignmentOracle_isCapInsensitive`: any
  `RAM.flowSplitAssignmentOracle F ess` reads terminal capacities only through `min c_t W_live`
  in `RAM.splitCostFlowInstance`.
* `lowerCapacities`: replaces every terminal capacity `c_t` by `min c_t (W + 1)` and preserves
  validity, positive weights, and the Flow-Essential Split-Assignment Condition.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Weighted

open Finset

/-! ## Live weight and capacity equivalence -/

/-- Total weight `∑_{v ∈ V \ T} w_v` of the live non-terminals of state `S`. -/
@[expose] def liveWeight (S : Algorithm.GLWState) : ℕ :=
  (S.nonterminals.map fun v => S.weights.getD v 0).sum

/-- Two `GLWState`s are capacity-equivalent (`CapRel S S'`) if they agree in every field except
`capacities`, have capacity lists of the same length, and at each index `i` the two capacities are
either equal or both strictly greater than `liveWeight S`. -/
structure CapRel (S S' : Algorithm.GLWState) : Prop where
  /-- Same adjacency lists. -/
  adj_eq : S.adj = S'.adj
  /-- Same live vertex list. -/
  alive_eq : S.alive = S'.alive
  /-- Same terminal list. -/
  terminals_eq : S.terminals = S'.terminals
  /-- Same weight list. -/
  weights_eq : S.weights = S'.weights
  /-- Same partial partition list. -/
  part_eq : S.part = S'.part
  /-- Capacity lists have the same length. -/
  capacities_length : S.capacities.length = S'.capacities.length
  /-- At each valid index, the two capacities are equal or both exceed `liveWeight S`. -/
  cap_eq_or_gt : ∀ (i : ℕ) (hi : i < S.capacities.length) (hi' : i < S'.capacities.length),
    S.capacities[i] = S'.capacities[i] ∨
      (liveWeight S < S.capacities[i] ∧ liveWeight S < S'.capacities[i])

/-- `CapRel`-related states have identical live non-terminal lists. -/
theorem CapRel.nonterminals_eq {S S' : Algorithm.GLWState} (h : CapRel S S') :
    S.nonterminals = S'.nonterminals := by
  simp only [Algorithm.GLWState.nonterminals, h.alive_eq, h.terminals_eq]

/-- `CapRel`-related states have identical live non-terminal weights. -/
theorem CapRel.liveWeight_eq {S S' : Algorithm.GLWState} (h : CapRel S S') :
    liveWeight S = liveWeight S' := by
  simp only [liveWeight, h.nonterminals_eq, h.weights_eq]

/-- `CapRel` is reflexive. -/
theorem CapRel.refl (S : Algorithm.GLWState) : CapRel S S where
  adj_eq := rfl
  alive_eq := rfl
  terminals_eq := rfl
  weights_eq := rfl
  part_eq := rfl
  capacities_length := rfl
  cap_eq_or_gt _ _ _ := Or.inl rfl

/-- `CapRel` is symmetric. -/
theorem CapRel.symm {S S' : Algorithm.GLWState} (h : CapRel S S') : CapRel S' S where
  adj_eq := h.adj_eq.symm
  alive_eq := h.alive_eq.symm
  terminals_eq := h.terminals_eq.symm
  weights_eq := h.weights_eq.symm
  part_eq := h.part_eq.symm
  capacities_length := h.capacities_length.symm
  cap_eq_or_gt i hi' hi := by
    rw [← h.liveWeight_eq]
    exact (h.cap_eq_or_gt i hi hi').imp Eq.symm And.symm

/-- Two `Option GLWState` values are either both `none` or both `some` of `CapRel`-related
states. -/
@[expose] def OptCapRel : Option Algorithm.GLWState → Option Algorithm.GLWState → Prop
  | none, none => True
  | some S, some S' => CapRel S S'
  | _, _ => False

/-! ## Capacity-insensitive split-assignment oracles -/

/-- A split-assignment oracle is capacity-insensitive if it returns the same result on any two
`CapRel`-related states for every cost function `crt`. -/
@[expose] def IsCapInsensitive (A : Algorithm.SplitAssignmentOracle) : Prop :=
  ∀ {S S' : Algorithm.GLWState}, CapRel S S' → ∀ (crt : ℕ → ℕ → ℕ), A S crt = A S' crt

/-- Zipping a list with two capacity lists whose entries agree or both exceed `W` yields identical
lists after clamping capacities to `min · W`. -/
private theorem zip_map_min_eq {α : Type*} {ts caps caps' : List ℕ} {W : ℕ} (f : ℕ → ℕ → α)
    (hlen : caps.length = caps'.length)
    (hcap : ∀ (i : ℕ) (hi : i < caps.length) (hi' : i < caps'.length),
      caps[i] = caps'[i] ∨ (W < caps[i] ∧ W < caps'[i])) :
    (ts.zip caps).map (fun tc => f tc.1 (min tc.2 W)) =
      (ts.zip caps').map (fun tc => f tc.1 (min tc.2 W)) := by
  refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
  · simp only [List.length_map, List.length_zip, hlen]
  · simp only [List.getElem_map, List.getElem_zip]
    have hi : i < caps.length := by
      simp only [List.length_map, List.length_zip] at hi1
      exact Nat.lt_of_lt_of_le hi1 (Nat.min_le_right _ _)
    have hi' : i < caps'.length := hlen ▸ hi
    rcases hcap i hi hi' with heq | ⟨h1, h2⟩
    · rw [heq]
    · rw [Nat.min_eq_right (Nat.le_of_lt h1), Nat.min_eq_right (Nat.le_of_lt h2)]

/-- `splitCostLiveInstance` produces identical flow instances on `CapRel`-related states. -/
theorem splitCostLiveInstance_eq_of_capRel {S S' : Algorithm.GLWState} (h : CapRel S S')
    (crt : ℕ → ℕ → ℕ) (ess : ℕ → List ℕ) :
    splitCostLiveInstance S crt ess = splitCostLiveInstance S' crt ess := by
  unfold splitCostLiveInstance splitCostFlowInstance
  have hnt := h.nonterminals_eq
  have hterm :
      (S.terminals.zip S.capacities).map
          (fun tc => arc tc.1 (S.adj.length + 1)
            (min tc.2 (S.nonterminals.map fun v => S.weights.getD v 0).sum) 0) =
        (S'.terminals.zip S'.capacities).map
          (fun tc => arc tc.1 (S.adj.length + 1)
            (min tc.2 (S.nonterminals.map fun v => S.weights.getD v 0).sum) 0) := by
    rw [← h.terminals_eq]
    exact zip_map_min_eq (fun t u => arc t (S.adj.length + 1) u 0)
      h.capacities_length h.cap_eq_or_gt
  simp only [← h.adj_eq, ← h.weights_eq, ← hnt]
  congr 1
  rw [hterm]

/-- `flowSplitAssignmentOracle F ess` is capacity-insensitive for any flow oracle `F` and any
essential-terminals function `ess`. -/
theorem flowSplitAssignmentOracle_isCapInsensitive (F : FlowOracle)
    (ess : List (List ℕ) → List ℕ → ℕ → List ℕ) :
    IsCapInsensitive (flowSplitAssignmentOracle F ess) := by
  intro S S' h crt
  rw [flowSplitAssignmentOracle_def, flowSplitAssignmentOracle_def]
  unfold splitMatrixOfFlow
  have hess : ess S.adj S.terminals = ess S'.adj S'.terminals := by
    rw [h.adj_eq, h.terminals_eq]
  have hinst :
      splitCostLiveInstance S crt (ess S.adj S.terminals) =
        splitCostLiveInstance S' crt (ess S'.adj S'.terminals) := by
    rw [hess]
    exact splitCostLiveInstance_eq_of_capRel h crt (ess S'.adj S'.terminals)
  have hedges :
      (splitCostFlowInstance S.adj.length S.nonterminals S.terminals S.capacities
          (fun v => S.weights.getD v 0) crt (ess S.adj S.terminals)).edges =
        (splitCostFlowInstance S'.adj.length S'.nonterminals S'.terminals S'.capacities
          (fun v => S'.weights.getD v 0) crt (ess S'.adj S'.terminals)).edges :=
    congrArg MinCostFlow.Instance.edges hinst
  dsimp only
  rw [hinst, hedges, h.adj_eq]

/-! ## Lowering initial capacities to `min c_t (W + 1)` -/

/-- Instance obtained from `I` by replacing every terminal capacity `c_t` with
`min c_t (liveWeight (Algorithm.initialWState I) + 1)`. -/
@[expose] def lowerCapacities (I : WeightedInstance) : WeightedInstance where
  adj := I.adj
  terminals := I.terminals
  capacities := I.capacities.map (min · (liveWeight (Algorithm.initialWState I) + 1))
  weights := I.weights

/-- `lowerCapacities I` preserves instance validity. -/
theorem lowerCapacities_isValid {I : WeightedInstance} (h : I.IsValid) :
    (lowerCapacities I).IsValid where
  data :=
    { adj_lt := h.data.adj_lt
      terminals_nodup := h.data.terminals_nodup
      terminals_lt := h.data.terminals_lt
      capacities_length := by
        simp only [lowerCapacities, List.length_map, h.data.capacities_length] }
  weights_length := h.weights_length

/-- `lowerCapacities I` preserves positive non-terminal weights. -/
theorem lowerCapacities_hasPositiveWeights {I : WeightedInstance} (h : HasPositiveWeights I) :
    HasPositiveWeights (lowerCapacities I) :=
  h

/-- The capacity of any terminal `t ∈ I.terminalSet` in `lowerCapacities I` is
`min (I.capacity t) (liveWeight (Algorithm.initialWState I) + 1)`. -/
theorem lowerCapacities_capacity_eq {I : WeightedInstance} (hval : I.IsValid)
    {t : Fin I.n} (ht : t ∈ I.terminalSet) :
    (lowerCapacities I).capacity t =
      min (I.capacity t) (liveWeight (Algorithm.initialWState I) + 1) := by
  have hmem : (t : ℕ) ∈ I.terminals := by
    simp only [WeightedInstance.terminalSet, terminalSetOf, Finset.mem_filter,
      Finset.mem_univ, true_and] at ht
    exact ht
  have hidx : I.terminals.idxOf (t : ℕ) < I.capacities.length := by
    rw [hval.data.capacities_length]
    exact List.idxOf_lt_length_of_mem hmem
  simp only [WeightedInstance.capacity, capacityOf, lowerCapacities]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hidx),
    List.getD_eq_getElem _ _ hidx, List.getElem_map]

/-- `liveWeight (Algorithm.initialWState I)` equals the Finset sum of non-terminal weights of
`I`. -/
theorem liveWeight_initialWState_eq_finset_sum (I : WeightedInstance) :
    liveWeight (Algorithm.initialWState I) =
      ∑ v ∈ univ.filter (· ∉ I.terminalSet), I.weight v := by
  have hnd : (Algorithm.initialWState I).nonterminals.Nodup := List.nodup_range.filter _
  have hlt : ∀ v ∈ (Algorithm.initialWState I).nonterminals, v < I.n := fun v hv =>
    List.mem_range.mp (List.mem_filter.mp hv).left
  unfold liveWeight
  rw [← sum_filter_fin_eq_list_map (N := I.n) hnd hlt
    (fun v => (Algorithm.initialWState I).weights.getD v 0)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext v
  have hvlt : (v : ℕ) < I.n := v.isLt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Algorithm.GLWState.nonterminals,
    Algorithm.initialWState, List.mem_filter, List.mem_range, hvlt, WeightedInstance.terminalSet,
    terminalSetOf]
  exact decide_eq_true_iff

/-- `lowerCapacities I` preserves the Flow-Essential Split-Assignment Condition. -/
theorem lowerCapacities_satisfiesSplit {I : WeightedInstance} (hval : I.IsValid)
    (h : SatisfiesSplitAssignmentCondition I.graph I.terminalSet I.capacity I.weight) :
    SatisfiesSplitAssignmentCondition (lowerCapacities I).graph (lowerCapacities I).terminalSet
      (lowerCapacities I).capacity (lowerCapacities I).weight := by
  obtain ⟨α, hα⟩ := h
  refine ⟨α, hα.isSplitAssignment, hα.isEssential, fun t ht => ?_⟩
  rw [lowerCapacities_capacity_eq hval ht, le_min_iff]
  refine ⟨hα.sum_le t ht, Nat.le_succ_of_le ?_⟩
  rw [liveWeight_initialWState_eq_finset_sum]
  refine Finset.sum_le_sum fun v hv => ?_
  have hv_nt : v ∉ I.terminalSet := (Finset.mem_filter.mp hv).right
  rw [← hα.isSplitAssignment v hv_nt]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) ht

/-- `liveWeight (Algorithm.initialWState I) ≤ I.n * maxWeight I.terminalSet I.weight`. -/
theorem liveWeight_initialWState_le (I : WeightedInstance) :
    liveWeight (Algorithm.initialWState I) ≤ I.n * maxWeight I.terminalSet I.weight := by
  rw [liveWeight_initialWState_eq_finset_sum]
  calc ∑ v ∈ univ.filter (· ∉ I.terminalSet), I.weight v
      ≤ ∑ _v ∈ univ.filter (· ∉ I.terminalSet), maxWeight I.terminalSet I.weight :=
        Finset.sum_le_sum fun v hv => Finset.le_sup (f := I.weight) hv
    _ = (univ.filter (· ∉ I.terminalSet)).card * maxWeight I.terminalSet I.weight := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ I.n * maxWeight I.terminalSet I.weight := by
        have hcard : (univ.filter (· ∉ I.terminalSet)).card ≤ I.n := by
          simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter (· ∉ I.terminalSet))
        exact Nat.mul_le_mul_right _ hcard

/-- Every capacity in `lowerCapacities I` is at most
`liveWeight (Algorithm.initialWState I) + 1`. -/
theorem lowerCapacities_capacities_le (I : WeightedInstance) :
    ∀ c ∈ (lowerCapacities I).capacities, c ≤ liveWeight (Algorithm.initialWState I) + 1 := by
  intro c hc
  obtain ⟨c₀, _, rfl⟩ := List.mem_map.mp hc
  exact min_le_right c₀ (liveWeight (Algorithm.initialWState I) + 1)

/-- The initial states of `lowerCapacities I` and `I` are `CapRel`-related. -/
theorem initialWState_capRel_lowerCapacities (I : WeightedInstance) :
    CapRel (Algorithm.initialWState (lowerCapacities I)) (Algorithm.initialWState I) where
  adj_eq := rfl
  alive_eq := rfl
  terminals_eq := rfl
  weights_eq := rfl
  part_eq := rfl
  capacities_length := List.length_map _
  cap_eq_or_gt i hi hi' := by
    have hW : liveWeight (Algorithm.initialWState (lowerCapacities I)) =
        liveWeight (Algorithm.initialWState I) := rfl
    rw [hW]
    have hlhs : (Algorithm.initialWState (lowerCapacities I)).capacities[i]'hi =
        min (I.capacities[i]'hi') (liveWeight (Algorithm.initialWState I) + 1) :=
      List.getElem_map (f := fun c => min c (liveWeight (Algorithm.initialWState I) + 1))
    have hrhs : (Algorithm.initialWState I).capacities[i]'hi' = I.capacities[i]'hi' := rfl
    rw [hlhs, hrhs]
    by_cases hle : I.capacities[i]'hi' ≤ liveWeight (Algorithm.initialWState I) + 1
    · exact Or.inl (Nat.min_eq_left hle)
    · right
      rw [Nat.min_eq_right (Nat.le_of_not_le hle)]
      omega

end Papers.arxiv_2608_30945.RAM.Weighted

end
