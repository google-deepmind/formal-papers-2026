/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Algorithm.GLWeightedPartition
public import Papers.arxiv_2608_30945.Basic.Network
public import Papers.arxiv_2608_30945.Bridge.LiveGraph
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Papers.arxiv_2608_30945.Assign.Network
import Papers.arxiv_2608_30945.Cuts.Basic
import Papers.arxiv_2608_30945.Flow.EdmondsKarp
import Papers.arxiv_2608_30945.Flow.EssentialSpec
import Papers.arxiv_2608_30945.Flow.MinCostFlow

/-!
# Proposition 3.6 (reduction): `GLWState.minCostSplitAssignment`

Proves the reduction part of Proposition 3.6 for Algorithm 1 (`GLWState.minCostSplitAssignment` in
`Papers.arxiv_2608_30945.Algorithm.GLWeightedPartition`): on a valid `GLWState` with a cost
function `crt` bounded by `|V| = S.alive.length` on essential pairs, `minCostSplitAssignment crt`
returns `some α` witnessing a minimum-cost flow-essential split-assignment on the live graph, or
`none` if and only if no flow-essential split-assignment exists.

Following the proof of Proposition 3.6 in the paper, we establish a direct correspondence between
feasible integral flows of value `W = ∑_{v ∈ V \ T} w_v` in the bipartite network `H` and
split-assignment witnesses on the live graph, and show that the flow cost equals
`∑_{v ∈ V \ T} ∑_{t ∈ T} α(v, t) * crt(v, t)`.

## Main definitions

* `IsValidWState`: live-graph and list invariants on a `GLWState`.
* `splitAssignmentCost`: total cost `∑_{v ∈ V \ T} ∑_{t ∈ T} α(v, t) * crt(v, t)`.
* `IsMinCostSplitAssignment`: minimum-cost split-assignment witness predicate.
* `MinCostSplitAssignmentResultSpec`: specification of a split-assignment result on `(S, crt)`.
* `MinCostSplitAssignmentSpec`: specification of `GLWState.minCostSplitAssignment`.
* `IsSplitAssignmentOracle`: specification of an arbitrary minimum-cost split-assignment oracle.

## Main results

* `Assign.proposition_3_6`: correctness and optimality of `GLWState.minCostSplitAssignment`.
* `minCostSplitAssignment_isSplitAssignmentOracle`: `GLWState.minCostSplitAssignment` meets
  `IsSplitAssignmentOracle`.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset MaxFlow Cslib.Algorithms.Lean.MaxFlow Assign

section PublicDefs

/-- The list-level invariants on a `GLWState` needed for `minCostSplitAssignment` (Proposition 3.6):
the adjacency list satisfies `IsLiveAdj` with duplicate-free live vertices `< adj.length`, the
terminals are duplicate-free live vertices, and `capacities` matches `terminals` in length. -/
structure IsValidWState (S : Algorithm.GLWState) : Prop where
  /-- Dead vertices have empty rows and all listed out-neighbours are live. -/
  isLiveAdj : IsLiveAdj S.adj S.alive
  /-- The live vertices are pairwise distinct. -/
  alive_nodup : S.alive.Nodup
  /-- Every live vertex is a valid index `< S.adj.length`. -/
  alive_lt : ∀ v ∈ S.alive, v < S.adj.length
  /-- The terminals are pairwise distinct. -/
  terminals_nodup : S.terminals.Nodup
  /-- Every terminal is live. -/
  terminals_subset : ∀ t ∈ S.terminals, t ∈ S.alive
  /-- Terminals have no outgoing edges (Section 2 normalization). -/
  terminals_empty : ∀ t ∈ S.terminals, S.adj.getD t [] = []
  /-- There is one capacity per terminal. -/
  capacities_length : S.capacities.length = S.terminals.length

/-- The total cost `∑_{v ∈ V \ T} ∑_{t ∈ T} α(v, t) * crt(v, t)` of a split-assignment `α`
(Proposition 3.6). -/
@[expose] def splitAssignmentCost {V : Type*} [Fintype V] [DecidableEq V]
    (T : Finset V) (crt : V → V → ℕ) (α : V → V → ℕ) : ℕ :=
  ∑ v ∈ Finset.univ.filter (· ∉ T), ∑ t ∈ T, α v t * crt v t

/-- `α` is a minimum-cost flow-essential split-assignment witnessing the Flow-Essential
Split-Assignment Condition for `(G, T, c, w)` under cost `crt` (Proposition 3.6). -/
structure IsMinCostSplitAssignment {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (T : Finset V) (c w : V → ℕ) (crt : V → V → ℕ) (α : V → V → ℕ) : Prop where
  /-- `α` witnesses the Flow-Essential Split-Assignment Condition. -/
  witness : IsSplitAssignmentWitness G T c w α
  /-- `α` minimizes `splitAssignmentCost` among all witnesses. -/
  min_cost : ∀ β, IsSplitAssignmentWitness G T c w β →
    splitAssignmentCost T crt α ≤ splitAssignmentCost T crt β

/-- Specification of a result `res : Option (List (List ℕ))` for `MinCostSplitAssignment` on
`(S, crt)` (Proposition 3.6, reduction part): `some α` is a square `n × n` matrix with `entry α`
a minimum-cost split-assignment witness on the live graph, and `none` is returned if and only if
no split-assignment witness exists. -/
structure MinCostSplitAssignmentResultSpec (S : Algorithm.GLWState) (crt : ℕ → ℕ → ℕ)
    (res : Option (List (List ℕ))) : Prop where
  /-- Whenever `some α` is returned, `α` is a square `n × n` matrix. -/
  some_shape : ∀ α, res = some α →
    α.length = S.adj.length ∧ MaxFlow.IsSquare α
  /-- Whenever `some α` is returned, `entry α` is a minimum-cost split-assignment witness on the
  live graph. -/
  some_spec : ∀ α, res = some α →
    IsMinCostSplitAssignment (liveGraph S.adj S.alive)
      (liveTerminalSet S.adj S.alive S.terminals)
      (fun v => capacityOf S.terminals S.capacities v.1)
      (fun v => S.weights.getD v.1 0)
      (fun v t => crt v.1 t.1)
      (fun v t => MaxFlow.entry α v.1 t.1)
  /-- `none` is returned if and only if no split-assignment witness exists on the live graph. -/
  eq_none_iff : res = none ↔
    ¬ SatisfiesSplitAssignmentCondition (liveGraph S.adj S.alive)
        (liveTerminalSet S.adj S.alive S.terminals)
        (fun v => capacityOf S.terminals S.capacities v.1)
        (fun v => S.weights.getD v.1 0)

/-- Specification of `GLWState.minCostSplitAssignment` (Proposition 3.6, reduction part): it
returns `some α` with `entry α` a minimum-cost split-assignment witness on the live graph, and
returns `none` if and only if no split-assignment witness exists. -/
abbrev MinCostSplitAssignmentSpec (S : Algorithm.GLWState) (crt : ℕ → ℕ → ℕ) : Prop :=
  MinCostSplitAssignmentResultSpec S crt (S.minCostSplitAssignment crt)

/-- Specification of a minimum-cost split-assignment oracle `assignOracle` (Algorithm 1,
Proposition 3.6): for every valid `GLWState` `S` and cost function `crt` bounded by
`|V| = S.alive.length` on essential pairs, `assignOracle S crt` satisfies
`MinCostSplitAssignmentResultSpec`. -/
@[expose] def IsSplitAssignmentOracle (assignOracle : Algorithm.SplitAssignmentOracle) : Prop :=
  ∀ {S : Algorithm.GLWState}, IsValidWState S →
    ∀ (crt : ℕ → ℕ → ℕ),
      (∀ v t : {x : Fin S.adj.length // (x : ℕ) ∈ S.alive},
        IsEssential (liveGraph S.adj S.alive) (liveTerminalSet S.adj S.alive S.terminals) t v →
          crt v.1 t.1 ≤ S.alive.length) →
      MinCostSplitAssignmentResultSpec S crt (assignOracle S crt)

end PublicDefs

section Helpers

/-- Capacity matrix built by `GLWState.minCostSplitAssignment`. -/
private abbrev wCap (S : Algorithm.GLWState) : List (List ℕ) :=
  assignCap S.adj.length S.nonterminals S.terminals S.capacities
    (fun x => S.weights.getD x 0) (fun x t => Algorithm.isEssential S.adj S.terminals t x)

/-- Cost matrix built by `GLWState.minCostSplitAssignment`. -/
private abbrev wCost (S : Algorithm.GLWState) (crt : ℕ → ℕ → ℕ) : List (List ℕ) :=
  assignCost S.adj.length S.nonterminals S.terminals
    (fun x t => Algorithm.isEssential S.adj S.terminals t x) crt

/-- Extract the underlying `IsValidAssignNetwork` from `IsValidWState`. -/
private theorem isValidAssignNetwork_of_wState {S : Algorithm.GLWState} (hS : IsValidWState S) :
    IsValidAssignNetwork S.adj.length S.nonterminals S.terminals S.capacities where
  nt_nodup := hS.alive_nodup.filter _
  ts_nodup := hS.terminals_nodup
  disj _ hx hxt := (decide_eq_true_iff.mp (List.mem_filter.mp hx).right) hxt
  nt_lt x hx := hS.alive_lt x (List.mem_filter.mp hx).left
  ts_lt t ht := hS.alive_lt t (hS.terminals_subset t ht)
  cs_length := hS.capacities_length

/-- Embed a live vertex into the node set `Fin (wCap S).length`. -/
private def embedLive {S : Algorithm.GLWState}
    (v : {x : Fin S.adj.length // (x : ℕ) ∈ S.alive}) : Fin (wCap S).length :=
  ⟨v.val.val, by rw [wCap, length_assignCap]; omega⟩

/-- Sum over live non-terminals equals sum over the `S.nonterminals` filter in
`Fin (wCap S).length`. -/
private theorem sum_live_nonterm_eq {S : Algorithm.GLWState} (hS : IsValidWState S)
    (g : Fin (wCap S).length → ℕ) :
    ∑ v ∈ Finset.univ.filter (· ∉ liveTerminalSet S.adj S.alive S.terminals), g (embedLive v) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin (wCap S).length => u.1 ∈ S.nonterminals), g u := by
  refine Finset.sum_bij (fun v _ => embedLive v) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, liveTerminalSet] at hv ⊢
    exact List.mem_filter.mpr ⟨v.2, decide_eq_true hv⟩
  · intro a _ b _ hab
    exact Subtype.ext (Fin.ext (by simpa only [embedLive] using congrArg Fin.val hab))
  · intro u hu
    obtain ⟨halive, hnot⟩ := List.mem_filter.mp (Finset.mem_filter.mp hu).right
    refine ⟨⟨⟨u.1, hS.alive_lt u.1 halive⟩, halive⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, liveTerminalSet]
    exact decide_eq_true_iff.mp hnot
  · intro _ _
    rfl

/-- Sum over live terminals equals sum over the `S.terminals` filter in `Fin (wCap S).length`. -/
private theorem sum_live_term_eq {S : Algorithm.GLWState} (hS : IsValidWState S)
    (g : Fin (wCap S).length → ℕ) :
    ∑ t ∈ liveTerminalSet S.adj S.alive S.terminals, g (embedLive t) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin (wCap S).length => u.1 ∈ S.terminals), g u := by
  refine Finset.sum_bij (fun t _ => embedLive t) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, liveTerminalSet] at ht ⊢
    exact ht
  · intro a _ b _ hab
    exact Subtype.ext (Fin.ext (by simpa only [embedLive] using congrArg Fin.val hab))
  · intro u hu
    have huts : u.1 ∈ S.terminals := (Finset.mem_filter.mp hu).right
    have hlive := hS.terminals_subset u.1 huts
    refine ⟨⟨⟨u.1, hS.alive_lt u.1 hlive⟩, hlive⟩, ?_, Fin.ext rfl⟩
    simp only [liveTerminalSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact huts
  · intro _ _
    rfl

/-- Equivalence between `Algorithm.isEssential` and `IsEssential` on `liveGraph`. -/
private theorem isEssential_bool_iff_live {S : Algorithm.GLWState} (hS : IsValidWState S)
    {v t : {x : Fin S.adj.length // (x : ℕ) ∈ S.alive}} :
    Algorithm.isEssential S.adj S.terminals t.1 v.1 = true ↔
      IsEssential (liveGraph S.adj S.alive) (liveTerminalSet S.adj S.alive S.terminals) t v := by
  have hadj : ∀ row ∈ S.adj, ∀ u ∈ row, u < S.adj.length := fun row hrow u hu =>
    hS.alive_lt u (hS.isLiveAdj.mem_live row hrow u hu)
  have hts_lt : ∀ u ∈ S.terminals, u < S.adj.length := fun u hu =>
    hS.alive_lt u (hS.terminals_subset u hu)
  rw [Algorithm.isEssential_iff hadj hS.terminals_empty hts_lt t.1 v.1,
    isEssential_liveGraph_iff hS.isLiveAdj hS.terminals_subset t v]

/-- Shape of the square `n × n` matrix built by `(List.range n).map ...`. -/
private theorem rangeMatrix_shape (n : ℕ) (g : ℕ → ℕ → ℕ) :
    let M := (List.range n).map fun v => (List.range n).map fun t => g v t
    M.length = n ∧ IsSquare M := by
  intro M
  have hlen : M.length = n := by simp only [M, List.length_map, List.length_range]
  refine ⟨hlen, fun row hrow => ?_⟩
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hrow
  simp only [List.length_map, List.length_range, hlen]

/-- In-bounds entry formula for the square `n × n` matrix built by `(List.range n).map ...`. -/
private theorem rangeMatrix_entry (n : ℕ) (g : ℕ → ℕ → ℕ) {v t : ℕ} (hv : v < n) (ht : t < n) :
    entry ((List.range n).map fun v => (List.range n).map fun t => g v t) v t = g v t := by
  let M := (List.range n).map fun v => (List.range n).map fun t => g v t
  have hv' : v < M.length := by simp only [M, List.length_map, List.length_range]; exact hv
  have hrow : M.getD v [] = (List.range n).map fun t => g v t := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv', Option.getD_some]
    simp only [M, List.getElem_map, List.getElem_range]
  rw [entry, hrow, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp only [List.length_map, List.length_range]; exact ht),
    Option.getD_some, List.getElem_map, List.getElem_range]

end Helpers

section Correspondence

variable {S : Algorithm.GLWState}

/-- Every feasible integral flow of value `W = (S.nonterminals.map w).sum` on `wCap S` induces a
split-assignment witness on the live graph (Proposition 3.6, first direction). -/
private theorem isSplitAssignmentWitness_of_flow (hS : IsValidWState S)
    (f : (network (wCap S) srcNode sinkNode).Flow)
    (hval : ((S.nonterminals.map fun x => S.weights.getD x 0).sum : ℤ) ≤ f.value) :
    IsSplitAssignmentWitness (liveGraph S.adj S.alive)
      (liveTerminalSet S.adj S.alive S.terminals)
      (fun v => capacityOf S.terminals S.capacities v.1)
      (fun v => S.weights.getD v.1 0)
      (fun v t => f (embedLive v) (embedLive t)) := by
  have hvNet := isValidAssignNetwork_of_wState hS
  have hlen : (wCap S).length = S.adj.length + 2 := length_assignCap
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    have hvnt : (embedLive v).1 ∈ S.nonterminals :=
      List.mem_filter.mpr ⟨v.2, decide_eq_true (by
        simpa only [embedLive, liveTerminalSet, Finset.mem_filter, Finset.mem_univ,
          true_and] using hv)⟩
    rw [sum_live_term_eq hS (fun u => f (embedLive v) u),
      sum_mid_out_eq_source hvNet f hvnt,
      source_saturated_of_value_ge hvNet f hval hvnt]
    rfl
  · intro v hv t ht hpos
    have hvnt : (embedLive v).1 ∈ S.nonterminals :=
      List.mem_filter.mpr ⟨v.2, decide_eq_true (by
        simpa only [embedLive, liveTerminalSet, Finset.mem_filter, Finset.mem_univ,
          true_and] using hv)⟩
    have htts : (embedLive t).1 ∈ S.terminals := (Finset.mem_filter.mp ht).right
    have hcap : f (embedLive v) (embedLive t) ≤ entry (wCap S) (embedLive v).1 (embedLive t).1 :=
      f.le_cap _ _
    rw [entry_assignCap_mid hvNet hvnt htts] at hcap
    have hess : Algorithm.isEssential S.adj S.terminals t.1 v.1 = true := by
      by_contra hne
      have hne' : ¬ Algorithm.isEssential S.adj S.terminals (embedLive t).1 (embedLive v).1 =
          true := hne
      rw [ite_eq_right hne'] at hcap
      omega
    exact (isEssential_bool_iff_live hS).mp hess
  · intro t ht
    have htts : (embedLive t).1 ∈ S.terminals := (Finset.mem_filter.mp ht).right
    rw [sum_live_nonterm_eq hS (fun u => f u (embedLive t)), sum_mid_in_eq_sink hvNet f htts]
    have hcap : f (embedLive t) sinkNode ≤ entry (wCap S) (embedLive t).1 (S.adj.length + 1) :=
      f.le_cap _ _
    rw [entry_assignCap_sink hvNet (hlen ▸ (embedLive t).2), ite_eq_left htts] at hcap
    exact hcap

/-- For any feasible flow `f` on `wCap S`, its total cost under `wCost S crt` equals the
`splitAssignmentCost` of the induced split-assignment on the live graph. -/
private theorem flowCost_eq_splitAssignmentCost (hS : IsValidWState S) (crt : ℕ → ℕ → ℕ)
    (f : (network (wCap S) srcNode sinkNode).Flow) :
    (∑ u : Fin (wCap S).length, ∑ v : Fin (wCap S).length,
      f u v • (entry (wCost S crt) u v : ℤ)) =
      (splitAssignmentCost (liveTerminalSet S.adj S.alive S.terminals)
        (fun v t => crt v.1 t.1) (fun v t => f (embedLive v) (embedLive t)) : ℤ) := by
  have hvNet := isValidAssignNetwork_of_wState hS
  have hlen : (wCap S).length = S.adj.length + 2 := length_assignCap
  have hterm : ∀ u v : Fin (wCap S).length,
      f u v • (entry (wCost S crt) u v : ℤ) =
        if u.1 ∈ S.nonterminals ∧ v.1 ∈ S.terminals then
          ((f u v * crt u.1 v.1 : ℕ) : ℤ) else 0 := by
    intro u v
    rw [wCost, entry_assignCost hvNet (hlen ▸ u.2) (hlen ▸ v.2)]
    by_cases h1 : u.1 ∈ S.nonterminals ∧ v.1 ∈ S.terminals
    · by_cases h2 : Algorithm.isEssential S.adj S.terminals v.1 u.1 = true
      · simp only [h1, h2, and_self, ↓reduceIte, nsmul_eq_mul, Nat.cast_mul]
      · have hcap : f u v ≤ entry (wCap S) u.1 v.1 := f.le_cap u v
        rw [entry_assignCap_mid hvNet h1.left h1.right, ite_eq_right h2] at hcap
        have hf0 : f u v = 0 := by omega
        rw [hf0, ite_eq_left h1, zero_smul, Nat.zero_mul, Nat.cast_zero]
    · have hnot : ¬ (u.1 ∈ S.nonterminals ∧ v.1 ∈ S.terminals ∧
          Algorithm.isEssential S.adj S.terminals v.1 u.1 = true) := fun ⟨hu, hv, _⟩ => h1 ⟨hu, hv⟩
      rw [ite_eq_right hnot, ite_eq_right h1, Nat.cast_zero, smul_zero]
  have hsum_term :
      (∑ u : Fin (wCap S).length, ∑ v : Fin (wCap S).length,
        f u v • (entry (wCost S crt) u v : ℤ)) =
      ((∑ u ∈ Finset.univ.filter (fun u : Fin (wCap S).length => u.1 ∈ S.nonterminals),
        ∑ v ∈ Finset.univ.filter (fun v : Fin (wCap S).length => v.1 ∈ S.terminals),
          f u v * crt u.1 v.1 : ℕ) : ℤ) := by
    rw [Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hterm u v,
      Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u.1 ∈ S.nonterminals
    · simp only [hu, true_and, ↓reduceIte, Nat.cast_sum, Finset.sum_filter, Nat.cast_ite,
        Nat.cast_zero]
    · simp only [hu, false_and, ↓reduceIte, Finset.sum_const_zero]
  rw [hsum_term]
  congr 1
  unfold splitAssignmentCost
  rw [← sum_live_nonterm_eq hS]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← sum_live_term_eq hS]
  rfl

/-- Underlying arc flow function induced by a split-assignment `α` on the live graph. -/
private def splitFlowFun (S : Algorithm.GLWState) (hS : IsValidWState S)
    (α : {x : Fin S.adj.length // (x : ℕ) ∈ S.alive} →
         {x : Fin S.adj.length // (x : ℕ) ∈ S.alive} → ℕ)
    (u v : ℕ) : ℕ :=
  if u = S.adj.length ∧ v ∈ S.nonterminals then
    S.weights.getD v 0
  else if h : u ∈ S.nonterminals ∧ v ∈ S.terminals then
    α ⟨⟨u, hS.alive_lt u (List.mem_filter.mp h.left).left⟩, (List.mem_filter.mp h.left).left⟩
      ⟨⟨v, hS.alive_lt v (hS.terminals_subset v h.right)⟩, hS.terminals_subset v h.right⟩
  else if h : u ∈ S.terminals ∧ v = S.adj.length + 1 then
    ∑ x ∈ Finset.univ.filter (· ∉ liveTerminalSet S.adj S.alive S.terminals),
      α x ⟨⟨u, hS.alive_lt u (hS.terminals_subset u h.left)⟩, hS.terminals_subset u h.left⟩
  else 0

/-- Inflow into a live non-terminal `v ∈ S.nonterminals` under `splitFlowFun` equals its weight. -/
private theorem splitFlowFun_in_nt (hS : IsValidWState S)
    (α : {x : Fin S.adj.length // (x : ℕ) ∈ S.alive} →
         {x : Fin S.adj.length // (x : ℕ) ∈ S.alive} → ℕ)
    {v : Fin (wCap S).length} (hvnt : v.1 ∈ S.nonterminals) :
    ∑ u : Fin (wCap S).length, splitFlowFun S hS α u.1 v.1 = S.weights.getD v.1 0 := by
  have hvNet := isValidAssignNetwork_of_wState hS
  have hvlt : v.1 < S.adj.length := hvNet.nt_lt v.1 hvnt
  have hvnot : v.1 ∉ S.terminals := hvNet.disj hvnt
  rw [Finset.sum_eq_single srcNode]
  · unfold splitFlowFun; exact ite_eq_left ⟨rfl, hvnt⟩
  · intro u _ hus
    have hune : u.1 ≠ S.adj.length := fun h => hus (Fin.ext h)
    unfold splitFlowFun
    split_ifs with h1 h2 h3
    · exact absurd h1.left hune
    · exact absurd h2.right hvnot
    · omega
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Outflow from a live non-terminal `v ∈ S.nonterminals` under `splitFlowFun` equals its weight. -/
private theorem splitFlowFun_out_nt (hS : IsValidWState S)
    {α : {x : Fin S.adj.length // (x : ℕ) ∈ S.alive} →
         {x : Fin S.adj.length // (x : ℕ) ∈ S.alive} → ℕ}
    (hα : IsSplitAssignmentWitness (liveGraph S.adj S.alive)
      (liveTerminalSet S.adj S.alive S.terminals)
      (fun v => capacityOf S.terminals S.capacities v.1)
      (fun v => S.weights.getD v.1 0) α)
    {v : Fin (wCap S).length} (hvnt : v.1 ∈ S.nonterminals) :
    ∑ w : Fin (wCap S).length, splitFlowFun S hS α v.1 w.1 = S.weights.getD v.1 0 := by
  have hvNet := isValidAssignNetwork_of_wState hS
  have hvlt : v.1 < S.adj.length := hvNet.nt_lt v.1 hvnt
  have hvnot : v.1 ∉ S.terminals := hvNet.disj hvnt
  let vLive : {x : Fin S.adj.length // (x : ℕ) ∈ S.alive} :=
    ⟨⟨v.1, hvlt⟩, (List.mem_filter.mp hvnt).left⟩
  have hvLive_not : vLive ∉ liveTerminalSet S.adj S.alive S.terminals := by
    simpa only [liveTerminalSet, Finset.mem_filter, Finset.mem_univ, true_and, vLive] using hvnot
  have hsplit : ∑ t ∈ liveTerminalSet S.adj S.alive S.terminals, α vLive t =
      S.weights.getD v.1 0 := hα.isSplitAssignment vLive hvLive_not
  have hbij : ∑ t ∈ liveTerminalSet S.adj S.alive S.terminals, α vLive t =
      ∑ w ∈ Finset.univ.filter (fun u : Fin (wCap S).length => u.1 ∈ S.terminals),
        splitFlowFun S hS α v.1 w.1 := by
    rw [← sum_live_term_eq hS]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htts : (embedLive t).1 ∈ S.terminals := (Finset.mem_filter.mp ht).right
    unfold splitFlowFun
    rw [ite_eq_right (fun h => by omega), dite_eq_left ⟨hvnt, htts⟩]
    rfl
  rw [← hsplit, hbij]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
  have hwnot : w.1 ∉ S.terminals := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hw
  unfold splitFlowFun
  split_ifs with h1 h2 h3
  · omega
  · exact absurd h2.right hwnot
  · exact absurd h3.left hvnot
  · rfl

/-- Flow conservation for `splitFlowFun` at a live non-terminal `v ∈ S.nonterminals`. -/
private theorem splitFlowFun_conserve_nt (hS : IsValidWState S)
    {α : {x : Fin S.adj.length // (x : ℕ) ∈ S.alive} →
         {x : Fin S.adj.length // (x : ℕ) ∈ S.alive} → ℕ}
    (hα : IsSplitAssignmentWitness (liveGraph S.adj S.alive)
      (liveTerminalSet S.adj S.alive S.terminals)
      (fun v => capacityOf S.terminals S.capacities v.1)
      (fun v => S.weights.getD v.1 0) α)
    {v : Fin (wCap S).length} (hvnt : v.1 ∈ S.nonterminals) :
    ∑ u : Fin (wCap S).length, splitFlowFun S hS α u.1 v.1 =
      ∑ w : Fin (wCap S).length, splitFlowFun S hS α v.1 w.1 := by
  rw [splitFlowFun_in_nt hS α hvnt, splitFlowFun_out_nt hS hα hvnt]

/-- Outflow from a live terminal `t ∈ S.terminals` under `splitFlowFun` equals the total weight
assigned to `t`. -/
private theorem splitFlowFun_out_ts (hS : IsValidWState S)
    (α : {x : Fin S.adj.length // (x : ℕ) ∈ S.alive} →
         {x : Fin S.adj.length // (x : ℕ) ∈ S.alive} → ℕ)
    {t : Fin (wCap S).length} (htts : t.1 ∈ S.terminals) :
    ∑ w : Fin (wCap S).length, splitFlowFun S hS α t.1 w.1 =
      ∑ x ∈ Finset.univ.filter (· ∉ liveTerminalSet S.adj S.alive S.terminals),
        α x ⟨⟨t.1, (isValidAssignNetwork_of_wState hS).ts_lt t.1 htts⟩,
          hS.terminals_subset t.1 htts⟩ := by
  have hvNet := isValidAssignNetwork_of_wState hS
  have htlt : t.1 < S.adj.length := hvNet.ts_lt t.1 htts
  have htnot : t.1 ∉ S.nonterminals := fun h => hvNet.disj h htts
  rw [Finset.sum_eq_single sinkNode]
  · unfold splitFlowFun
    rw [ite_eq_right (fun h => by omega), dite_eq_right (fun h => htnot h.left),
      dite_eq_left ⟨htts, rfl⟩]
  · intro w _ hwt
    have hwne : w.1 ≠ S.adj.length + 1 := fun h => hwt (Fin.ext h)
    unfold splitFlowFun
    split_ifs with h1 h2 h3
    · omega
    · exact absurd h2.left htnot
    · exact absurd h3.right hwne
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Inflow into a live terminal `t ∈ S.terminals` under `splitFlowFun` equals the total weight
assigned to `t`. -/
private theorem splitFlowFun_in_ts (hS : IsValidWState S)
    (α : {x : Fin S.adj.length // (x : ℕ) ∈ S.alive} →
         {x : Fin S.adj.length // (x : ℕ) ∈ S.alive} → ℕ)
    {t : Fin (wCap S).length} (htts : t.1 ∈ S.terminals) :
    ∑ u : Fin (wCap S).length, splitFlowFun S hS α u.1 t.1 =
      ∑ x ∈ Finset.univ.filter (· ∉ liveTerminalSet S.adj S.alive S.terminals),
        α x ⟨⟨t.1, (isValidAssignNetwork_of_wState hS).ts_lt t.1 htts⟩,
          hS.terminals_subset t.1 htts⟩ := by
  have hvNet := isValidAssignNetwork_of_wState hS
  have htlt : t.1 < S.adj.length := hvNet.ts_lt t.1 htts
  have htnot : t.1 ∉ S.nonterminals := fun h => hvNet.disj h htts
  have hbij :
      ∑ x ∈ Finset.univ.filter (· ∉ liveTerminalSet S.adj S.alive S.terminals),
        α x ⟨⟨t.1, htlt⟩, hS.terminals_subset t.1 htts⟩ =
      ∑ u ∈ Finset.univ.filter (fun u : Fin (wCap S).length => u.1 ∈ S.nonterminals),
        splitFlowFun S hS α u.1 t.1 := by
    rw [← sum_live_nonterm_eq hS]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvnt : (embedLive v).1 ∈ S.nonterminals :=
      List.mem_filter.mpr ⟨v.2, decide_eq_true (by
        simpa only [embedLive, liveTerminalSet, Finset.mem_filter, Finset.mem_univ,
          true_and] using (Finset.mem_filter.mp hv).right)⟩
    unfold splitFlowFun
    rw [ite_eq_right (fun h => htnot h.right), dite_eq_left ⟨hvnt, htts⟩]
    rfl
  rw [hbij]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
  have hunot : u.1 ∉ S.nonterminals := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hu
  unfold splitFlowFun
  split_ifs with h1 h2 h3
  · exact absurd h1.right htnot
  · exact absurd h2.left hunot
  · omega
  · rfl

/-- Flow conservation for `splitFlowFun` at a live terminal `t ∈ S.terminals`. -/
private theorem splitFlowFun_conserve_ts (hS : IsValidWState S)
    (α : {x : Fin S.adj.length // (x : ℕ) ∈ S.alive} →
         {x : Fin S.adj.length // (x : ℕ) ∈ S.alive} → ℕ)
    {t : Fin (wCap S).length} (htts : t.1 ∈ S.terminals) :
    ∑ u : Fin (wCap S).length, splitFlowFun S hS α u.1 t.1 =
      ∑ w : Fin (wCap S).length, splitFlowFun S hS α t.1 w.1 := by
  rw [splitFlowFun_in_ts hS α htts, splitFlowFun_out_ts hS α htts]

/-- Flow conservation for `splitFlowFun` at a dead vertex `v < n` neither in `S.nonterminals` nor
in `S.terminals`. -/
private theorem splitFlowFun_conserve_dead (hS : IsValidWState S)
    (α : {x : Fin S.adj.length // (x : ℕ) ∈ S.alive} →
         {x : Fin S.adj.length // (x : ℕ) ∈ S.alive} → ℕ)
    {v : Fin (wCap S).length} (hvlt : v.1 < S.adj.length)
    (hvnt : v.1 ∉ S.nonterminals) (hvts : v.1 ∉ S.terminals) :
    ∑ u : Fin (wCap S).length, splitFlowFun S hS α u.1 v.1 =
      ∑ w : Fin (wCap S).length, splitFlowFun S hS α v.1 w.1 := by
  have hin : ∑ u : Fin (wCap S).length, splitFlowFun S hS α u.1 v.1 = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    unfold splitFlowFun
    split_ifs with h1 h2 h3
    · exact absurd h1.right hvnt
    · exact absurd h2.right hvts
    · omega
    · rfl
  have hout : ∑ w : Fin (wCap S).length, splitFlowFun S hS α v.1 w.1 = 0 := by
    refine Finset.sum_eq_zero fun w _ => ?_
    unfold splitFlowFun
    split_ifs with h1 h2 h3
    · omega
    · exact absurd h2.left hvnt
    · exact absurd h3.left hvts
    · rfl
  rw [hin, hout]

/-- Capacity bound for `splitFlowFun` on every arc `(u, v)`. -/
private theorem splitFlowFun_le_cap (hS : IsValidWState S)
    {α : {x : Fin S.adj.length // (x : ℕ) ∈ S.alive} →
         {x : Fin S.adj.length // (x : ℕ) ∈ S.alive} → ℕ}
    (hα : IsSplitAssignmentWitness (liveGraph S.adj S.alive)
      (liveTerminalSet S.adj S.alive S.terminals)
      (fun v => capacityOf S.terminals S.capacities v.1)
      (fun v => S.weights.getD v.1 0) α)
    (u v : Fin (wCap S).length) :
    splitFlowFun S hS α u.1 v.1 ≤ entry (wCap S) u.1 v.1 := by
  have hvNet := isValidAssignNetwork_of_wState hS
  have hlen : (wCap S).length = S.adj.length + 2 := length_assignCap
  unfold splitFlowFun
  split_ifs with h1 h2 h3
  · rw [h1.left, entry_assignCap_source hvNet (hlen ▸ v.2), ite_eq_left h1.right]
  · rw [entry_assignCap_mid hvNet h2.left h2.right]
    let uLive : {x : Fin S.adj.length // (x : ℕ) ∈ S.alive} :=
      ⟨⟨u.1, hS.alive_lt u.1 (List.mem_filter.mp h2.left).left⟩, (List.mem_filter.mp h2.left).left⟩
    let vLive : {x : Fin S.adj.length // (x : ℕ) ∈ S.alive} :=
      ⟨⟨v.1, hS.alive_lt v.1 (hS.terminals_subset v.1 h2.right)⟩, hS.terminals_subset v.1 h2.right⟩
    by_cases hpos : 0 < α uLive vLive
    · have hu_not : uLive ∉ liveTerminalSet S.adj S.alive S.terminals := by
        simpa only [liveTerminalSet, Finset.mem_filter, Finset.mem_univ, true_and, uLive] using
          (decide_eq_true_iff.mp (List.mem_filter.mp h2.left).right)
      have hv_mem : vLive ∈ liveTerminalSet S.adj S.alive S.terminals := by
        simpa only [liveTerminalSet, Finset.mem_filter, Finset.mem_univ, true_and, vLive] using
          h2.right
      have hess := (isEssential_bool_iff_live hS (v := uLive) (t := vLive)).mpr
        (hα.isEssential uLive hu_not vLive hv_mem hpos)
      dsimp only [uLive, vLive] at hess
      have hsplit : ∑ t ∈ liveTerminalSet S.adj S.alive S.terminals, α uLive t =
          S.weights.getD u.1 0 := hα.isSplitAssignment uLive hu_not
      rw [ite_eq_left hess, ← hsplit]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv_mem
    · have hz : α uLive vLive = 0 := by omega
      rw [hz]
      exact Nat.zero_le _
  · let uLive : {x : Fin S.adj.length // (x : ℕ) ∈ S.alive} :=
      ⟨⟨u.1, hS.alive_lt u.1 (hS.terminals_subset u.1 h3.left)⟩, hS.terminals_subset u.1 h3.left⟩
    have hu_mem : uLive ∈ liveTerminalSet S.adj S.alive S.terminals := by
      simpa only [liveTerminalSet, Finset.mem_filter, Finset.mem_univ, true_and, uLive] using
        h3.left
    have hcap_eq : entry (wCap S) u.1 v.1 = capacityOf S.terminals S.capacities uLive.1 := by
      rw [h3.right, entry_assignCap_sink hvNet (hlen ▸ u.2), ite_eq_left h3.left]
      rfl
    rw [hcap_eq]
    exact hα.sum_le uLive hu_mem
  · exact Nat.zero_le _

/-- Every split-assignment witness `α` on the live graph induces a feasible integral flow on
`wCap S` (Proposition 3.6, second direction). -/
private def flowOfSplitAssignment (hS : IsValidWState S)
    {α : {x : Fin S.adj.length // (x : ℕ) ∈ S.alive} →
         {x : Fin S.adj.length // (x : ℕ) ∈ S.alive} → ℕ}
    (hα : IsSplitAssignmentWitness (liveGraph S.adj S.alive)
      (liveTerminalSet S.adj S.alive S.terminals)
      (fun v => capacityOf S.terminals S.capacities v.1)
      (fun v => S.weights.getD v.1 0) α) :
    (network (wCap S) srcNode sinkNode).Flow where
  toFun u v := splitFlowFun S hS α u.1 v.1
  le_cap := splitFlowFun_le_cap hS hα
  conserve v hvs hvt := by
    have hlen : (wCap S).length = S.adj.length + 2 := length_assignCap
    have hvlt : v.1 < S.adj.length := by
      have h1 : v.1 ≠ S.adj.length := fun h => hvs (Fin.ext h)
      have h2 : v.1 ≠ S.adj.length + 1 := fun h => hvt (Fin.ext h)
      omega
    by_cases hvnt : v.1 ∈ S.nonterminals
    · exact splitFlowFun_conserve_nt hS hα hvnt
    · by_cases hvts : v.1 ∈ S.terminals
      · exact splitFlowFun_conserve_ts hS α hvts
      · exact splitFlowFun_conserve_dead hS α hvlt hvnt hvts

/-- The flow induced by a split-assignment witness has value `W = (S.nonterminals.map w).sum`. -/
private theorem value_flowOfSplitAssignment (hS : IsValidWState S)
    {α : {x : Fin S.adj.length // (x : ℕ) ∈ S.alive} →
         {x : Fin S.adj.length // (x : ℕ) ∈ S.alive} → ℕ}
    (hα : IsSplitAssignmentWitness (liveGraph S.adj S.alive)
      (liveTerminalSet S.adj S.alive S.terminals)
      (fun v => capacityOf S.terminals S.capacities v.1)
      (fun v => S.weights.getD v.1 0) α) :
    (flowOfSplitAssignment hS hα).value =
      ((S.nonterminals.map fun x => S.weights.getD x 0).sum : ℤ) := by
  have hvNet := isValidAssignNetwork_of_wState hS
  have hlen : (wCap S).length = S.adj.length + 2 := length_assignCap
  rw [flow_value_eq_sum_nt hvNet]
  congr 1
  rw [← sum_filter_fin_eq_list_map_sum (m := (wCap S).length) hvNet.nt_nodup
    (fun x hx => by have := hvNet.nt_lt x hx; omega)]
  refine Finset.sum_congr rfl fun v hv => ?_
  dsimp only [flowOfSplitAssignment, splitFlowFun]
  exact ite_eq_left ⟨rfl, (Finset.mem_filter.mp hv).right⟩

/-- On live non-terminal/terminal pairs, `flowOfSplitAssignment` recovers `α`. -/
private theorem flowOfSplitAssignment_live (hS : IsValidWState S)
    {α : {x : Fin S.adj.length // (x : ℕ) ∈ S.alive} →
         {x : Fin S.adj.length // (x : ℕ) ∈ S.alive} → ℕ}
    (hα : IsSplitAssignmentWitness (liveGraph S.adj S.alive)
      (liveTerminalSet S.adj S.alive S.terminals)
      (fun v => capacityOf S.terminals S.capacities v.1)
      (fun v => S.weights.getD v.1 0) α)
    {v t : {x : Fin S.adj.length // (x : ℕ) ∈ S.alive}}
    (hv : v ∉ liveTerminalSet S.adj S.alive S.terminals)
    (ht : t ∈ liveTerminalSet S.adj S.alive S.terminals) :
    flowOfSplitAssignment hS hα (embedLive v) (embedLive t) = α v t := by
  have hvnt : (embedLive v).1 ∈ S.nonterminals :=
    List.mem_filter.mpr ⟨v.2, decide_eq_true (by
      simpa only [embedLive, liveTerminalSet, Finset.mem_filter, Finset.mem_univ,
        true_and] using hv)⟩
  have htts : (embedLive t).1 ∈ S.terminals := (Finset.mem_filter.mp ht).right
  have hvlt : v.val.val < S.adj.length := v.val.isLt
  dsimp only [flowOfSplitAssignment, splitFlowFun]
  rw [ite_eq_right (fun h => by dsimp only [embedLive] at h; omega),
    dite_eq_left ⟨hvnt, htts⟩]
  rfl

end Correspondence

section MainTheorem

/-- The source outflow computed from `flowOn (wCap S) res n` equals `val` for a flow `f` in
`costNetwork` with residual matrix `res`. -/
private theorem source_flowOn_sum_eq_value {S : Algorithm.GLWState} (hS : IsValidWState S)
    {cost res : List (List ℕ)} {val : ℤ}
    (f : (costNetwork (wCap S) cost srcNode sinkNode val).Flow)
    (hf : IsMinCostMaxFlowRes (wCap S) cost res srcNode sinkNode val f) :
    (((List.range (S.adj.length + 2)).map (flowOn (wCap S) res S.adj.length)).sum : ℤ) = val := by
  have hvNet := isValidAssignNetwork_of_wState hS
  have hlen : (wCap S).length = S.adj.length + 2 := length_assignCap
  have hsum_eq : ((List.range (S.adj.length + 2)).map (flowOn (wCap S) res S.adj.length)).sum =
      ∑ w : Fin (wCap S).length, f.toNetworkFlow srcNode w := by
    rw [sum_map_range_eq_sum_fin]
    refine Finset.sum_bij (fun i _ => i.cast hlen.symm)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val h))
      (fun w _ => ⟨w.cast hlen, Finset.mem_univ _, Fin.ext rfl⟩) fun i _ => ?_
    have h0 := entry_assignCap_in_source_eq_zero (w := fun x => S.weights.getD x 0)
      (pred := fun x t => Algorithm.isEssential S.adj S.terminals t x) hvNet i.2
    exact flowOn_eq_of_residual f.toNetworkFlow (hf.residual_eq srcNode (i.cast hlen.symm)) h0
  have hin : (∑ u : Fin (wCap S).length, (f.toNetworkFlow u srcNode : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    have hu_lt : u.1 < S.adj.length + 2 := hlen ▸ u.2
    have hle : f.toNetworkFlow u srcNode ≤ entry (wCap S) u.1 S.adj.length :=
      f.toNetworkFlow.le_cap u _
    have h0 : entry (wCap S) u.1 S.adj.length = 0 := entry_assignCap_in_source_eq_zero
      (w := fun x => S.weights.getD x 0)
      (pred := fun x t => Algorithm.isEssential S.adj S.terminals t x) hvNet hu_lt
    have : f.toNetworkFlow u srcNode = 0 := by omega
    rw [this, Nat.cast_zero]
  have hnet : ((∑ w : Fin (wCap S).length, f.toNetworkFlow srcNode w : ℕ) : ℤ) =
      f.toNetworkFlow.value := by
    unfold Network.Flow.value Network.Flow.netOut
    rw [Nat.cast_sum]
    have hin' : (∑ u : Fin (wCap S).length, (f.toNetworkFlow u (network (wCap S) srcNode
        sinkNode).s : ℤ)) = 0 := hin
    rw [hin', sub_zero]
    rfl
  rw [hsum_eq, hnet]
  exact hf.value_eq srcNode_ne_sinkNode

/-- Every entry of `wCost S crt` is at most `S.alive.length` when `crt` is bounded on essential
pairs. -/
private theorem entry_wCost_le {S : Algorithm.GLWState} (hS : IsValidWState S) (crt : ℕ → ℕ → ℕ)
    (hcrt : ∀ v t : {x : Fin S.adj.length // (x : ℕ) ∈ S.alive},
      IsEssential (liveGraph S.adj S.alive) (liveTerminalSet S.adj S.alive S.terminals) t v →
        crt v.1 t.1 ≤ S.alive.length)
    (u v : Fin (wCap S).length) : entry (wCost S crt) u v ≤ S.alive.length :=
  entry_assignCost_le (isValidAssignNetwork_of_wState hS) (fun x hx t ht hp => by
    obtain ⟨hxl, _⟩ := List.mem_filter.mp hx
    have htl := hS.terminals_subset t ht
    let xLive : {a : Fin S.adj.length // (a : ℕ) ∈ S.alive} := ⟨⟨x, hS.alive_lt x hxl⟩, hxl⟩
    let tLive : {a : Fin S.adj.length // (a : ℕ) ∈ S.alive} := ⟨⟨t, hS.alive_lt t htl⟩, htl⟩
    exact hcrt xLive tLive ((isEssential_bool_iff_live hS).mp hp)) u v

/-- On live non-terminal/terminal pairs, the matrix returned by `minCostSplitAssignment` agrees
with `f.toNetworkFlow`. -/
private theorem outputMatrix_eq_flow {S : Algorithm.GLWState} (hS : IsValidWState S)
    {cost res : List (List ℕ)} {val : ℤ}
    (f : (costNetwork (wCap S) cost srcNode sinkNode val).Flow)
    (hf : IsMinCostMaxFlowRes (wCap S) cost res srcNode sinkNode val f)
    {v t : {x : Fin S.adj.length // (x : ℕ) ∈ S.alive}}
    (ht : t ∈ liveTerminalSet S.adj S.alive S.terminals) :
    entry ((List.range S.adj.length).map fun v =>
      (List.range S.adj.length).map fun t => flowOn (wCap S) res v t) v.1 t.1 =
      f.toNetworkFlow (embedLive v) (embedLive t) := by
  have hvNet := isValidAssignNetwork_of_wState hS
  rw [rangeMatrix_entry S.adj.length (flowOn (wCap S) res) v.val.isLt t.val.isLt]
  have htts : (embedLive t).1 ∈ S.terminals := (Finset.mem_filter.mp ht).right
  have hvlt : v.val.val < S.adj.length := v.val.isLt
  have h0 := entry_assignCap_out_ts_eq_zero (w := fun x => S.weights.getD x 0)
    (pred := fun x t => Algorithm.isEssential S.adj S.terminals t x) hvNet
    (u := (embedLive v).1) (by dsimp only [embedLive]; omega) htts
    (by dsimp only [embedLive]; omega)
  exact flowOn_eq_of_residual f.toNetworkFlow (hf.residual_eq (embedLive v) (embedLive t)) h0

/-- Two split-assignments agreeing on all terminal columns have the same `splitAssignmentCost`. -/
private theorem splitAssignmentCost_congr_term {V : Type*} [Fintype V] [DecidableEq V]
    {T : Finset V} {crt α β : V → V → ℕ}
    (h : ∀ v, v ∉ T → ∀ t ∈ T, α v t = β v t) :
    splitAssignmentCost T crt α = splitAssignmentCost T crt β :=
  Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun t ht => by
    rw [h v (Finset.mem_filter.mp hv).right t ht]

/-- A minimum-cost flow of value `W` with residual matrix `res` yields a minimum-cost
split-assignment witness via `flowOn (wCap S) res`. -/
private theorem isMinCostSplitAssignment_of_minCostFlow {S : Algorithm.GLWState}
    (hS : IsValidWState S) (crt : ℕ → ℕ → ℕ)
    {res : List (List ℕ)} {val : ℤ}
    (f : (costNetwork (wCap S) (wCost S crt) srcNode sinkNode val).Flow)
    (hf : IsMinCostMaxFlowRes (wCap S) (wCost S crt) res srcNode sinkNode val f)
    (hvalW : val = ((S.nonterminals.map fun x => S.weights.getD x 0).sum : ℤ)) :
    IsMinCostSplitAssignment (liveGraph S.adj S.alive)
      (liveTerminalSet S.adj S.alive S.terminals)
      (fun v => capacityOf S.terminals S.capacities v.1)
      (fun v => S.weights.getD v.1 0)
      (fun v t => crt v.1 t.1)
      (fun v t => entry ((List.range S.adj.length).map fun v =>
        (List.range S.adj.length).map fun t => flowOn (wCap S) res v t) v.1 t.1) := by
  let αMat := (List.range S.adj.length).map fun v =>
    (List.range S.adj.length).map fun t => flowOn (wCap S) res v t
  have hagree : ∀ v t, t ∈ liveTerminalSet S.adj S.alive S.terminals →
      entry αMat v.1 t.1 = f.toNetworkFlow (embedLive v) (embedLive t) := fun v t ht =>
    outputMatrix_eq_flow hS f hf ht
  have hf_val : ((S.nonterminals.map fun x => S.weights.getD x 0).sum : ℤ) ≤
      f.toNetworkFlow.value := by rw [hf.value_eq srcNode_ne_sinkNode, hvalW]
  have hwit_f := isSplitAssignmentWitness_of_flow hS f.toNetworkFlow hf_val
  have hwit : IsSplitAssignmentWitness (liveGraph S.adj S.alive)
      (liveTerminalSet S.adj S.alive S.terminals)
      (fun v => capacityOf S.terminals S.capacities v.1)
      (fun v => S.weights.getD v.1 0) (fun v t => entry αMat v.1 t.1) :=
    ⟨fun v hv => (Finset.sum_congr rfl fun t ht => hagree v t ht).trans
        (hwit_f.isSplitAssignment v hv),
      fun v hv t ht hpos => hwit_f.isEssential v hv t ht (hagree v t ht ▸ hpos),
      fun t ht => (Finset.sum_congr rfl fun v _ => hagree v t ht).trans_le (hwit_f.sum_le t ht)⟩
  refine ⟨hwit, fun β hβ => ?_⟩
  let g := flowOfSplitAssignment hS hβ
  have hg_val : g.value = val := (value_flowOfSplitAssignment hS hβ).trans hvalW.symm
  have hmin := hf.isMinCost
    (g.toCostFlowOfVal (fun u w : Fin (wCap S).length => (entry (wCost S crt) u w : ℤ)) hg_val)
  have hfc := flowCost_eq_splitAssignmentCost hS crt f.toNetworkFlow
  have hgc := flowCost_eq_splitAssignmentCost hS crt g
  have hcost_α := splitAssignmentCost_congr_term (crt := fun v t => crt v.1 t.1)
    fun v _ t ht => hagree v t ht
  have hcost_β := splitAssignmentCost_congr_term (crt := fun v t => crt v.1 t.1)
    fun v hv t ht => flowOfSplitAssignment_live hS hβ hv ht
  rw [hcost_α, ← hcost_β]
  exact Int.ofNat_le.mp (hfc ▸ hgc ▸ hmin)

/-- `minCostSplitAssignment` returns `none` if and only if no split-assignment witness exists. -/
private theorem minCostSplitAssignment_eq_none_iff {S : Algorithm.GLWState} (hS : IsValidWState S)
    (crt : ℕ → ℕ → ℕ) {res : List (List ℕ)} {val : ℤ}
    (f : (costNetwork (wCap S) (wCost S crt) srcNode sinkNode val).Flow)
    (hf : IsMinCostMaxFlowRes (wCap S) (wCost S crt) res srcNode sinkNode val f)
    (hdef : S.minCostSplitAssignment crt =
      if ((List.range (S.adj.length + 2)).map (flowOn (wCap S) res S.adj.length)).sum =
          (S.nonterminals.map fun x => S.weights.getD x 0).sum then
        some ((List.range S.adj.length).map fun v =>
          (List.range S.adj.length).map fun t => flowOn (wCap S) res v t)
      else none) :
    S.minCostSplitAssignment crt = none ↔
      ¬ SatisfiesSplitAssignmentCondition (liveGraph S.adj S.alive)
          (liveTerminalSet S.adj S.alive S.terminals)
          (fun v => capacityOf S.terminals S.capacities v.1)
          (fun v => S.weights.getD v.1 0) := by
  have hvNet := isValidAssignNetwork_of_wState hS
  let W : ℕ := (S.nonterminals.map fun x => S.weights.getD x 0).sum
  have hsrc_sum := source_flowOn_sum_eq_value hS f hf
  have hcond_iff : ((List.range (S.adj.length + 2)).map (flowOn (wCap S) res S.adj.length)).sum =
      W ↔ val = (W : ℤ) := by rw [← hsrc_sum]; exact Int.ofNat_inj.symm
  have hval_eq : f.toNetworkFlow.value = val := hf.value_eq srcNode_ne_sinkNode
  rw [hdef]
  constructor
  · intro hnone ⟨β, hβ⟩
    have hne : ((List.range (S.adj.length + 2)).map
        (flowOn (wCap S) res S.adj.length)).sum ≠ W := by
      intro hEq; rw [ite_eq_left hEq] at hnone; cases hnone
    have hleW : val ≤ (W : ℤ) := hval_eq ▸ flow_value_le_totalWeight hvNet f.toNetworkFlow
    have hg_ge : (W : ℤ) ≤ val := by
      have hmax := hf.isMaxFlow (flowOfSplitAssignment hS hβ)
      rw [value_flowOfSplitAssignment hS hβ, hval_eq] at hmax
      exact hmax
    exact hne (hcond_iff.mpr (by omega))
  · intro hno
    by_cases hEq :
        ((List.range (S.adj.length + 2)).map (flowOn (wCap S) res S.adj.length)).sum = W
    · have hf_ge : ((S.nonterminals.map fun x => S.weights.getD x 0).sum : ℤ) ≤
          f.toNetworkFlow.value := by rw [hval_eq, hcond_iff.mp hEq]
      exact absurd ⟨_, isSplitAssignmentWitness_of_flow hS f.toNetworkFlow hf_ge⟩ hno
    · exact ite_eq_right hEq

/-- **Proposition 3.6 (reduction part)**: on a valid `GLWState` with a cost function `crt` bounded
by `|V| = S.alive.length` on essential pairs, `S.minCostSplitAssignment crt` returns `some α`
whose entries form a minimum-cost flow-essential split-assignment on the live graph, and returns
`none` if and only if no split-assignment witness exists. -/
theorem Assign.proposition_3_6 {S : Algorithm.GLWState} (hS : IsValidWState S)
    (crt : ℕ → ℕ → ℕ)
    (hcrt : ∀ v t : {x : Fin S.adj.length // (x : ℕ) ∈ S.alive},
      IsEssential (liveGraph S.adj S.alive) (liveTerminalSet S.adj S.alive S.terminals) t v →
        crt v.1 t.1 ≤ S.alive.length) :
    MinCostSplitAssignmentSpec S crt := by
  have hvNet := isValidAssignNetwork_of_wState hS
  let res := minCostFlowResidual (wCap S) (wCost S crt) S.adj.length (S.adj.length + 1)
    S.alive.length
  let W : ℕ := (S.nonterminals.map fun x => S.weights.getD x 0).sum
  obtain ⟨val, f, hf⟩ := exists_isMinCost_minCostFlowResidual
    (s := srcNode) (t := sinkNode) isSquare_assignCap (noAntiparallel_assignCap hvNet)
    srcNode_ne_sinkNode (fun u v _ => entry_wCost_le hS crt hcrt u v)
  have hcond_iff : ((List.range (S.adj.length + 2)).map (flowOn (wCap S) res S.adj.length)).sum =
      W ↔ val = (W : ℤ) := by
    rw [← source_flowOn_sum_eq_value hS f hf]; exact Int.ofNat_inj.symm
  have hdef : S.minCostSplitAssignment crt =
      if ((List.range (S.adj.length + 2)).map (flowOn (wCap S) res S.adj.length)).sum = W then
        some ((List.range S.adj.length).map fun v =>
          (List.range S.adj.length).map fun t => flowOn (wCap S) res v t)
      else none := rfl
  refine ⟨?_, ?_, minCostSplitAssignment_eq_none_iff hS crt f hf hdef⟩
  · intro α hα
    rw [hdef] at hα; split_ifs at hα
    cases Option.some.inj hα
    exact rangeMatrix_shape S.adj.length (flowOn (wCap S) res)
  · intro α hα
    rw [hdef] at hα; split_ifs at hα with hEq
    cases Option.some.inj hα
    exact isMinCostSplitAssignment_of_minCostFlow hS crt f hf (hcond_iff.mp hEq)

/-- `Algorithm.GLWState.minCostSplitAssignment` satisfies `IsSplitAssignmentOracle`. -/
theorem minCostSplitAssignment_isSplitAssignmentOracle :
    IsSplitAssignmentOracle Algorithm.GLWState.minCostSplitAssignment :=
  fun hS crt hcrt => Assign.proposition_3_6 hS crt hcrt

end MainTheorem

section NonVacuity

/-- Concrete 3-vertex weighted state (`0 → 1`, `0 → 2`, terminals `1, 2`) used for non-vacuity of
`Assign.proposition_3_6`. -/
private abbrev witnessWState : Algorithm.GLWState :=
  { adj := [[1, 2], [], []]
    alive := [0, 1, 2]
    terminals := [1, 2]
    capacities := [2, 2]
    weights := [3, 0, 0]
    part := [0, 0, 0] }

/-- `witnessWState` satisfies `IsValidWState`. -/
private theorem witnessWState_isValid : IsValidWState witnessWState := by
  refine ⟨⟨?_, by decide⟩, by decide, by decide, by decide, by decide, by decide, rfl⟩
  intro u hu
  by_cases h0 : u = 0
  · exact absurd (h0 ▸ List.mem_cons_self) hu
  · by_cases h1 : u = 1
    · exact absurd (h1 ▸ List.mem_cons_of_mem _ List.mem_cons_self) hu
    · by_cases h2 : u = 2
      · exact absurd (h2 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hu
      · have hge : witnessWState.adj.length ≤ u := by
          dsimp only [witnessWState]
          simp only [List.length_cons, List.length_nil]
          omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
        rfl

/-- Both terminals `1` and `2` are essential for vertex `0` in `witnessWState`. -/
private theorem witnessWState_isEssential_zero (t : Fin witnessWState.adj.length)
    (ht : (t : ℕ) ∈ witnessWState.terminals) :
    IsEssential (graphOf witnessWState.adj)
      (terminalSetOf witnessWState.adj.length witnessWState.terminals) t ⟨0, by decide⟩ := by
  let P : Fin 2 → List (Fin witnessWState.adj.length) := fun i =>
    if i = 0 then [⟨0, by decide⟩, ⟨1, by decide⟩] else [⟨0, by decide⟩, ⟨2, by decide⟩]
  have hP : IsDisjointTerminalPaths (graphOf witnessWState.adj)
      (terminalSetOf witnessWState.adj.length witnessWState.terminals) ⟨0, by decide⟩ P := by
    refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij x hxi hxj => ?_⟩
    · fin_cases i
      · exact ⟨⟨1, by decide⟩, by decide,
          ⟨by decide, rfl, rfl, List.isChain_cons_cons.mpr
            ⟨by dsimp only [graphOf, witnessWState]; decide, List.isChain_singleton _⟩⟩, by decide⟩
      · exact ⟨⟨2, by decide⟩, by decide,
          ⟨by decide, rfl, rfl, List.isChain_cons_cons.mpr
            ⟨by dsimp only [graphOf, witnessWState]; decide, List.isChain_singleton _⟩⟩, by decide⟩
    · revert hij; fin_cases i <;> fin_cases j <;> decide
    · revert hij hxi hxj; fin_cases i <;> fin_cases j <;> fin_cases x <;> decide
  have hκ : terminalConnectivity (graphOf witnessWState.adj)
      (terminalSetOf witnessWState.adj.length witnessWState.terminals) ⟨0, by decide⟩ = 2 := by
    have hge := hP.le_terminalConnectivity
    have hle := terminalConnectivity_le_card_terminals (graphOf witnessWState.adj)
      (terminalSetOf witnessWState.adj.length witnessWState.terminals) ⟨0, by decide⟩
    have hcard : (terminalSetOf witnessWState.adj.length witnessWState.terminals).card = 2 := by
      decide
    omega
  have ht_mem : t ∈ terminalSetOf witnessWState.adj.length witnessWState.terminals := by
    simpa only [terminalSetOf, Finset.mem_filter, Finset.mem_univ, true_and] using ht
  have hle1 := terminalConnectivity_le_card_terminals (removeVertex (graphOf witnessWState.adj) t)
    ((terminalSetOf witnessWState.adj.length witnessWState.terminals).erase t) ⟨0, by decide⟩
  have hcard1 :
      ((terminalSetOf witnessWState.adj.length witnessWState.terminals).erase t).card = 1 := by
    have h1 := Finset.card_erase_add_one ht_mem
    have h2 : (terminalSetOf witnessWState.adj.length witnessWState.terminals).card = 2 := by decide
    omega
  have hge1 := terminalConnectivity_le_removeVertex_add_one (graphOf witnessWState.adj)
    (terminalSetOf witnessWState.adj.length witnessWState.terminals)
    (v := ⟨0, by decide⟩) (by decide) ht_mem
  exact ⟨by decide, ht_mem, by omega⟩

/-- The only live non-terminal of `witnessWState` is vertex `0`. -/
private theorem witnessWState_nonterm_eq_zero
    {v : {x : Fin witnessWState.adj.length // (x : ℕ) ∈ witnessWState.alive}}
    (hv : v ∉ liveTerminalSet witnessWState.adj witnessWState.alive witnessWState.terminals) :
    v.val = ⟨0, by decide⟩ := by
  obtain ⟨x, hx⟩ := v
  fin_cases x
  · rfl
  · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; decide⟩) hv
  · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; decide⟩) hv

/-- `witnessWState` satisfies the Flow-Essential Split-Assignment Condition. -/
private theorem witnessWState_satisfies_split :
    SatisfiesSplitAssignmentCondition (liveGraph witnessWState.adj witnessWState.alive)
      (liveTerminalSet witnessWState.adj witnessWState.alive witnessWState.terminals)
      (fun v => capacityOf witnessWState.terminals witnessWState.capacities v.val)
      (fun v => witnessWState.weights.getD v.val 0) := by
  let α : {x : Fin witnessWState.adj.length // (x : ℕ) ∈ witnessWState.alive} →
          {x : Fin witnessWState.adj.length // (x : ℕ) ∈ witnessWState.alive} → ℕ :=
    fun v t => if v.val.val = 0 ∧ t.val.val = 1 then 2
      else if v.val.val = 0 ∧ t.val.val = 2 then 1 else 0
  refine ⟨α, ?_, ?_, ?_⟩
  · intro v hv
    have hv0 := witnessWState_nonterm_eq_zero hv
    dsimp only [α]
    rw [hv0]
    decide
  · intro v hv t ht _
    rw [isEssential_liveGraph_iff witnessWState_isValid.isLiveAdj
      witnessWState_isValid.terminals_subset t v, witnessWState_nonterm_eq_zero hv]
    exact witnessWState_isEssential_zero t.val (Finset.mem_filter.mp ht).right
  · intro t ht
    obtain ⟨x, hx⟩ := t
    fin_cases x
    · exact absurd (Finset.mem_filter.mp ht).right (by dsimp only; decide)
    · exact (by decide :
        ∑ v ∈ Finset.univ.filter
            (· ∉ liveTerminalSet witnessWState.adj witnessWState.alive witnessWState.terminals),
          (if v.val.val = 0 ∧ 1 = 1 then 2 else if v.val.val = 0 ∧ 1 = 2 then 1 else 0) ≤
        capacityOf witnessWState.terminals witnessWState.capacities
          (⟨1, by decide⟩ : Fin witnessWState.adj.length))
    · exact (by decide :
        ∑ v ∈ Finset.univ.filter
            (· ∉ liveTerminalSet witnessWState.adj witnessWState.alive witnessWState.terminals),
          (if v.val.val = 0 ∧ 2 = 1 then 2 else if v.val.val = 0 ∧ 2 = 2 then 1 else 0) ≤
        capacityOf witnessWState.terminals witnessWState.capacities
          (⟨2, by decide⟩ : Fin witnessWState.adj.length))

/-- Non-vacuity witness showing that the state, cost-bound, and feasibility hypotheses of
`Assign.proposition_3_6` hold simultaneously on a non-degenerate 3-vertex graph with 2 terminals
(`0 → 1`, `0 → 2`, terminals `1, 2`). -/
example :
    let S : Algorithm.GLWState := witnessWState
    IsValidWState S ∧
      (∀ v t : {x : Fin S.adj.length // (x : ℕ) ∈ S.alive},
        IsEssential (liveGraph S.adj S.alive) (liveTerminalSet S.adj S.alive S.terminals) t v →
          (fun _ _ => 1) v.1 t.1 ≤ S.alive.length) ∧
      SatisfiesSplitAssignmentCondition (liveGraph S.adj S.alive)
        (liveTerminalSet S.adj S.alive S.terminals)
        (fun v => capacityOf S.terminals S.capacities v.1)
        (fun v => S.weights.getD v.1 0) :=
  ⟨witnessWState_isValid, fun _ _ _ => by dsimp only; decide, witnessWState_satisfies_split⟩

end NonVacuity

end Papers.arxiv_2608_30945

end
