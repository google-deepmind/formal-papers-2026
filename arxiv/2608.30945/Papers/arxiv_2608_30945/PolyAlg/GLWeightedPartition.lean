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
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2608_30945.Algorithm.GLWeightedPartition
public import Papers.arxiv_2608_30945.PolyAlg.GLWStateBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup
import Papers.arxiv_2608_30945.PolyAlg.ListCombinators
import Papers.arxiv_2608_30945.PolyTime.GraphOps
import Papers.arxiv_2608_30945.PolyTime.Essential
import Papers.arxiv_2608_30945.PolyTime.Combinators
import Papers.arxiv_2608_30945.PolyTime.MaxFlow
import Papers.arxiv_2608_30945.PolyTime.MinCostFlow

/-!
# Polynomial-time bounds for `GLWeightedPartition` and `glWeightedSolve`

This file proves `Turing.MultiTapeTM.ComputableInPolyTime` for the weighted algorithms of
`Papers.arxiv_2608_30945.Algorithm.GLWeightedPartition` (Algorithms 1, 4, and 5, and the
algorithm of Theorems 3 and 4), composing the polynomial-time subroutines of
`Papers.arxiv_2608_30945.PolyTime` with the reachable state-size bounds of
`Papers.arxiv_2608_30945.PolyAlg.GLWStateBounds`.

## Main results

* `Papers.arxiv_2608_30945.PolyTime.computableInPolyTime_glwStep`: one step of
  `GLWeightedPartition`.
* `Papers.arxiv_2608_30945.PolyTime.computableInPolyTime_glWeightedPartition`:
  `Algorithm.glWeightedPartition`.
* `Papers.arxiv_2608_30945.PolyTime.computableInPolyTime_glWeightedSolve`:
  `Algorithm.glWeightedSolve`.
-/

public section

namespace Papers.arxiv_2608_30945.PolyTime

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Basic `GLWState` operations -/

/-- `GLWState.nonterminals` is computable in polynomial time. -/
theorem computableInPolyTime_glwNonterminals :
    ComputableInPolyTime Algorithm.GLWState.nonterminals encGLWState (encList encNat) := by
  unfold Algorithm.GLWState.nonterminals
  refine filterWithInput (encGLWState_alive_polyTime id') ?_
  exact decide_not (decide_mem (encGLWState_terminals_polyTime (fst encGLWState encNat))
    (snd encGLWState encNat))

/-- `GLWState.removeTerminal` is computable in polynomial time. -/
private theorem computableInPolyTime_glwRemoveTerminal :
    ComputableInPolyTime (fun p : Algorithm.GLWState × ℕ => p.1.removeTerminal p.2)
      (encPair encGLWState encUnary) encGLWState := by
  have hS := fst encGLWState encUnary
  have hi := snd encGLWState encUnary
  have ht := listGetDWithInput (encGLWState_terminals_polyTime hS) hi 0
  unfold Algorithm.GLWState.removeTerminal
  dsimp only
  exact encGLWState_mk_polyTime
    (comp2 computableInPolyTime_deleteVertex (encGLWState_adj_polyTime hS) ht)
    (listEraseWithInput (encGLWState_alive_polyTime hS) ht)
    (listEraseIdx_unary encNat (encGLWState_terminals_polyTime hS) hi)
    (listEraseIdx_unary encNat (encGLWState_capacities_polyTime hS) hi)
    (encGLWState_weights_polyTime hS)
    (listSet_binary (encGLWState_part_polyTime hS) ht ht)

/-- `GLWState.contract` is computable in polynomial time. -/
private theorem computableInPolyTime_glwContract :
    ComputableInPolyTime (fun p : Algorithm.GLWState × ℕ × ℕ => p.1.contract p.2.1 p.2.2)
      (encPair encGLWState (encPair encNat encNat)) encGLWState := by
  have hS := fst encGLWState (encPair encNat encNat)
  have hp := (snd encGLWState (encPair encNat encNat)).fst'
  have ht := (snd encGLWState (encPair encNat encNat)).snd'
  have hidx := idxOfWithInput (encGLWState_terminals_polyTime hS) ht
  have hwp : ComputableInPolyTime
      (fun q : (Algorithm.GLWState × ℕ × ℕ) × ℕ => q.1.1.weights.getD q.1.2.1 0)
      (encPair (encPair encGLWState (encPair encNat encNat)) encNat) encNat :=
    listGetD_binary (encA := encNat) 0
      (encGLWState_weights_polyTime (fst _ encNat).fst')
      (fst _ encNat).snd'.fst'
  have hsub := binary_sub' (snd (encPair encGLWState (encPair encNat encNat)) encNat) hwp
  unfold Algorithm.GLWState.contract
  exact encGLWState_mk_polyTime
    (comp3L computableInPolyTime_contractInto (encGLWState_adj_polyTime hS) hp ht)
    (listEraseWithInput (encGLWState_alive_polyTime hS) hp)
    (encGLWState_terminals_polyTime hS)
    (listModify_unary (encGLWState_capacities_polyTime hS) hidx hsub)
    (encGLWState_weights_polyTime hS)
    (listSet_binary (encGLWState_part_polyTime hS) hp ht)

/-! ### `GLWState.criticalityCost`, `minCostSplitAssignment`, and `removeSafeEdge` -/

/-- `GLWState.criticalityCost` is computable in polynomial time (with binary output). -/
private theorem computableInPolyTime_glwCriticalityCost :
    ComputableInPolyTime
      (fun p : Algorithm.GLWState × List (ℕ × ℕ) × ℕ × ℕ =>
        p.1.criticalityCost p.2.1 p.2.2.1 p.2.2.2)
      (encPair encGLWState (encPair (encList (encPair encNat encNat)) (encPair encNat encNat)))
      encNat := by
  let encEdge := encPair encNat encNat
  let encIn := encPair encGLWState (encPair (encList encEdge) (encPair encNat encNat))
  have hE := (snd encGLWState (encPair (encList encEdge) (encPair encNat encNat))).fst'
  have htest : ComputableInPolyTime
      (fun q : (Algorithm.GLWState × List (ℕ × ℕ) × ℕ × ℕ) × (ℕ × ℕ) =>
        Algorithm.isCritical q.1.1.adj q.1.1.terminals q.2 q.1.2.2.1 q.1.2.2.2)
      (encPair encIn encEdge) encBool :=
    comp5L computableInPolyTime_isCritical
      (encGLWState_adj_polyTime (fst encIn encEdge).fst')
      (encGLWState_terminals_polyTime (fst encIn encEdge).fst')
      (snd encIn encEdge)
      (fst encIn encEdge).snd'.snd'.fst'
      (fst encIn encEdge).snd'.snd'.snd'
  have hfilt := filterWithInput
    (test := fun (p : Algorithm.GLWState × List (ℕ × ℕ) × ℕ × ℕ) (e : ℕ × ℕ) =>
      Algorithm.isCritical p.1.adj p.1.terminals e p.2.2.1 p.2.2.2)
    hE htest
  unfold Algorithm.GLWState.criticalityCost
  exact unary_to_binary.comp (comp' (length_list encEdge) hfilt)

/-- The essential `(v, t)` pairs built by `GLWState.minCostSplitAssignment`. -/
private def splitPairs (S : Algorithm.GLWState) : List (ℕ × ℕ) :=
  S.nonterminals.flatMap fun v =>
    (S.terminals.filter fun t => Algorithm.isEssential S.adj S.terminals t v).map (v, ·)

/-- The capacity-network arcs built by `GLWState.minCostSplitAssignment`. -/
private def splitCapArcs (S : Algorithm.GLWState) : List (ℕ × ℕ × ℕ) :=
  let n := S.adj.length
  let weight (v : ℕ) : ℕ := S.weights.getD v 0
  S.nonterminals.map (fun v => (n, v, weight v)) ++
    (splitPairs S).map (fun vt => (vt.1, vt.2, weight vt.1)) ++
    (S.terminals.zip S.capacities).map (fun tc => (tc.1, n + 1, tc.2))

/-- The capacity matrix built by `GLWState.minCostSplitAssignment`. -/
private def splitCap (S : Algorithm.GLWState) : List (List ℕ) :=
  MaxFlow.matrixOfArcs (S.adj.length + 2) (splitCapArcs S)

/-- The cost matrix built by `GLWState.minCostSplitAssignment (S.criticalityCost E)`. -/
private def splitCost (S : Algorithm.GLWState) (E : List (ℕ × ℕ)) : List (List ℕ) :=
  MaxFlow.matrixOfArcs (S.adj.length + 2)
    ((splitPairs S).map fun vt => (vt.1, vt.2, S.criticalityCost E vt.1 vt.2))

/-- The min-cost flow residual matrix computed by `GLWState.minCostSplitAssignment`. -/
private def splitRes (S : Algorithm.GLWState) (E : List (ℕ × ℕ)) : List (List ℕ) :=
  MaxFlow.minCostFlowResidual (splitCap S) (splitCost S E)
    S.adj.length (S.adj.length + 1) S.alive.length

/-- `splitPairs` is computable in polynomial time. -/
private theorem computableInPolyTime_splitPairs :
    ComputableInPolyTime splitPairs encGLWState (encList (encPair encNat encNat)) := by
  have hts := encGLWState_terminals_polyTime id'
  have hfilt := filterWithInput
    (test := fun (q : Algorithm.GLWState × ℕ) (t : ℕ) =>
      Algorithm.isEssential q.1.adj q.1.terminals t q.2)
    (comp' hts (fst encGLWState encNat))
    (comp4L computableInPolyTime_isEssential
      (encGLWState_adj_polyTime (fst (encPair encGLWState encNat) encNat).fst')
      (encGLWState_terminals_polyTime (fst (encPair encGLWState encNat) encNat).fst')
      (snd (encPair encGLWState encNat) encNat)
      (fst (encPair encGLWState encNat) encNat).snd')
  have hinner := mapWithInput
    (f := fun (q : Algorithm.GLWState × ℕ) (t : ℕ) => (q.2, t))
    hfilt
    ((fst (encPair encGLWState encNat) encNat).snd'.prod (snd (encPair encGLWState encNat) encNat))
  unfold splitPairs
  exact flatMapWithInput
    (f := fun (S : Algorithm.GLWState) (v : ℕ) =>
      (S.terminals.filter fun t => Algorithm.isEssential S.adj S.terminals t v).map (v, ·))
    computableInPolyTime_glwNonterminals hinner

/-- `splitCap` is computable in polynomial time. -/
private theorem computableInPolyTime_splitCap :
    ComputableInPolyTime splitCap encGLWState (encList (encList encNat)) := by
  let encArc := encPair encNat (encPair encNat encNat)
  have hadj := encGLWState_adj_polyTime id'
  have hts := encGLWState_terminals_polyTime id'
  have hcaps := encGLWState_capacities_polyTime id'
  have hnU := comp' (length_list (encList encNat)) hadj
  have hnB := comp' unary_to_binary hnU
  have hn1B := binary_add' hnB (const (encOut := encNat) 1)
  have ha1 := mapWithInput
    (f := fun (S : Algorithm.GLWState) (v : ℕ) => (S.adj.length, v, S.weights.getD v 0))
    computableInPolyTime_glwNonterminals
    ((comp' hnB (fst encGLWState encNat)).prod
      ((snd encGLWState encNat).prod
        (listGetD_binary (encA := encNat) 0
          (encGLWState_weights_polyTime (fst encGLWState encNat))
          (snd encGLWState encNat))))
  have ha2 := mapWithInput
    (f := fun (S : Algorithm.GLWState) (vt : ℕ × ℕ) => (vt.1, vt.2, S.weights.getD vt.1 0))
    computableInPolyTime_splitPairs
    ((snd encGLWState (encPair encNat encNat)).fst'.prod
      ((snd encGLWState (encPair encNat encNat)).snd'.prod
        (listGetD_binary (encA := encNat) 0
          (encGLWState_weights_polyTime (fst encGLWState (encPair encNat encNat)))
          (snd encGLWState (encPair encNat encNat)).fst')))
  have ha3 := mapWithInput
    (f := fun (S : Algorithm.GLWState) (tc : ℕ × ℕ) => (tc.1, S.adj.length + 1, tc.2))
    (comp2 (zip encNat encNat) hts hcaps)
    ((snd encGLWState (encPair encNat encNat)).fst'.prod
      ((comp' hn1B (fst encGLWState (encPair encNat encNat))).prod
        (snd encGLWState (encPair encNat encNat)).snd'))
  have harcs : ComputableInPolyTime splitCapArcs encGLWState (encList encArc) :=
    of_fun_eq (comp2 (listAppend encArc) (comp2 (listAppend encArc) ha1 ha2) ha3) fun _ => rfl
  unfold splitCap
  exact comp2 computableInPolyTime_matrixOfArcs (unary_add' hnU (const 2)) harcs

/-- `splitCost` is computable in polynomial time. -/
private theorem computableInPolyTime_splitCost :
    ComputableInPolyTime (fun p : Algorithm.GLWState × List (ℕ × ℕ) => splitCost p.1 p.2)
      (encPair encGLWState (encList (encPair encNat encNat)))
      (encList (encList encNat)) := by
  let encEdge := encPair encNat encNat
  let encSE := encPair encGLWState (encList encEdge)
  have hS := fst encGLWState (encList encEdge)
  have hnU := comp' (length_list (encList encNat)) (encGLWState_adj_polyTime hS)
  have hpairs := comp' computableInPolyTime_splitPairs hS
  have hcrt := comp4 computableInPolyTime_glwCriticalityCost
    (fst encSE encEdge).fst'
    (fst encSE encEdge).snd'
    (snd encSE encEdge).fst'
    (snd encSE encEdge).snd'
  have harcs := mapWithInput
    (f := fun (p : Algorithm.GLWState × List (ℕ × ℕ)) (vt : ℕ × ℕ) =>
      (vt.1, vt.2, p.1.criticalityCost p.2 vt.1 vt.2))
    hpairs
    ((snd encSE encEdge).fst'.prod ((snd encSE encEdge).snd'.prod hcrt))
  unfold splitCost
  exact comp2 computableInPolyTime_matrixOfArcs (unary_add' hnU (const 2)) harcs

/-- `splitRes` is computable in polynomial time. -/
private theorem computableInPolyTime_splitRes :
    ComputableInPolyTime (fun p : Algorithm.GLWState × List (ℕ × ℕ) => splitRes p.1 p.2)
      (encPair encGLWState (encList (encPair encNat encNat)))
      (encList (encList encNat)) := by
  let encEdge := encPair encNat encNat
  have hS := fst encGLWState (encList encEdge)
  have hnU := comp' (length_list (encList encNat)) (encGLWState_adj_polyTime hS)
  have hnB := comp' unary_to_binary hnU
  have hn1B := binary_add' hnB (const (encOut := encNat) 1)
  have hvU := comp' (length_list encNat) (encGLWState_alive_polyTime hS)
  unfold splitRes
  exact comp5L computableInPolyTime_minCostFlowResidual
    (comp' computableInPolyTime_splitCap hS)
    computableInPolyTime_splitCost
    hnB hn1B hvU

/-- Extracting the `n × n` split-assignment flow matrix from `splitRes` is computable in
polynomial time. -/
private theorem computableInPolyTime_splitFlowMatrix :
    ComputableInPolyTime
      (fun p : Algorithm.GLWState × List (ℕ × ℕ) =>
        (List.range p.1.adj.length).map fun v =>
          (List.range p.1.adj.length).map fun t =>
            MaxFlow.flowOn (splitCap p.1) (splitRes p.1 p.2) v t)
      (encPair encGLWState (encList (encPair encNat encNat)))
      (encList (encList encNat)) := by
  let encEdge := encPair encNat encNat
  let encSE := encPair encGLWState (encList encEdge)
  have hS := fst encGLWState (encList encEdge)
  have hnU := comp' (length_list (encList encNat)) (encGLWState_adj_polyTime hS)
  have hrow := mapWithInput
    (f := fun (q : (Algorithm.GLWState × List (ℕ × ℕ)) × ℕ) (t : ℕ) =>
      MaxFlow.flowOn (splitCap q.1.1) (splitRes q.1.1 q.1.2) q.2 t)
    (range_binary_withInput (comp' (length_list (encList encNat))
      (encGLWState_adj_polyTime (fst encSE encNat).fst')))
    (comp4L computableInPolyTime_flowOn
      (comp' computableInPolyTime_splitCap (fst (encPair encSE encNat) encNat).fst'.fst')
      (comp' computableInPolyTime_splitRes (fst (encPair encSE encNat) encNat).fst')
      (fst (encPair encSE encNat) encNat).snd'
      (snd (encPair encSE encNat) encNat))
  exact mapWithInput
    (f := fun (p : Algorithm.GLWState × List (ℕ × ℕ)) (v : ℕ) =>
      (List.range p.1.adj.length).map fun t =>
        MaxFlow.flowOn (splitCap p.1) (splitRes p.1 p.2) v t)
    (range_binary_withInput hnU) hrow

/-- `GLWState.minCostSplitAssignment (S.criticalityCost E)` is computable in polynomial time. -/
private theorem computableInPolyTime_glwMinCostSplitAssignment :
    ComputableInPolyTime
      (fun p : Algorithm.GLWState × List (ℕ × ℕ) =>
        p.1.minCostSplitAssignment (p.1.criticalityCost p.2))
      (encPair encGLWState (encList (encPair encNat encNat)))
      (encOption (encList (encList encNat))) := by
  let encEdge := encPair encNat encNat
  let encSE := encPair encGLWState (encList encEdge)
  have hS := fst encGLWState (encList encEdge)
  have hnU := comp' (length_list (encList encNat)) (encGLWState_adj_polyTime hS)
  have houtFlow : ComputableInPolyTime
      (fun p : Algorithm.GLWState × List (ℕ × ℕ) =>
        ((List.range (p.1.adj.length + 2)).map
          (MaxFlow.flowOn (splitCap p.1) (splitRes p.1 p.2) p.1.adj.length)).sum)
      encSE encNat :=
    comp' binary_sum (mapWithInput
      (f := fun (p : Algorithm.GLWState × List (ℕ × ℕ)) (w : ℕ) =>
        MaxFlow.flowOn (splitCap p.1) (splitRes p.1 p.2) p.1.adj.length w)
      (range_binary_withInput (unary_add' hnU (const 2)))
      (comp4L computableInPolyTime_flowOn
        (comp' computableInPolyTime_splitCap (fst encSE encNat).fst')
        (comp' computableInPolyTime_splitRes (fst encSE encNat))
        (unary_to_binary.comp (comp' (length_list (encList encNat))
          (encGLWState_adj_polyTime (fst encSE encNat).fst')))
        (snd encSE encNat)))
  have htotW : ComputableInPolyTime
      (fun p : Algorithm.GLWState × List (ℕ × ℕ) =>
        (p.1.nonterminals.map fun v => p.1.weights.getD v 0).sum)
      encSE encNat :=
    comp' binary_sum (mapWithInput
      (f := fun (p : Algorithm.GLWState × List (ℕ × ℕ)) (v : ℕ) => p.1.weights.getD v 0)
      (comp' computableInPolyTime_glwNonterminals hS)
      (listGetD_binary (encA := encNat) 0
        (encGLWState_weights_polyTime (fst encSE encNat).fst')
        (snd encSE encNat)))
  have hfull := ite' (binary_eq' houtFlow htotW)
    (comp' (optionSome (encList (encList encNat))) computableInPolyTime_splitFlowMatrix)
    (const (encOut := encOption (encList (encList encNat))) none)
  exact of_fun_eq hfull fun p => by
    unfold Algorithm.GLWState.minCostSplitAssignment splitRes splitCost splitCap
      splitCapArcs splitPairs
    simp only [decide_eq_true_eq]

/-- Finding the safe secondary edge in `GLWState.removeSafeEdge`. -/
private def findSafeEdge (S : Algorithm.GLWState) (E : List (ℕ × ℕ)) (α : List (List ℕ)) :
    Option (ℕ × ℕ) :=
  E.find? fun e => S.nonterminals.all fun v => S.terminals.all fun t =>
    !(decide (0 < MaxFlow.entry α v t) && Algorithm.isCritical S.adj S.terminals e v t)

/-- `findSafeEdge` is computable in polynomial time. -/
private theorem computableInPolyTime_findSafeEdge :
    ComputableInPolyTime
      (fun p : Algorithm.GLWState × List (ℕ × ℕ) × List (List ℕ) =>
        findSafeEdge p.1 p.2.1 p.2.2)
      (encPair encGLWState (encPair (encList (encPair encNat encNat)) (encList (encList encNat))))
      (encOption (encPair encNat encNat)) := by
  let encEdge := encPair encNat encNat
  let encMat := encList (encList encNat)
  let encIn := encPair encGLWState (encPair (encList encEdge) encMat)
  let encInE := encPair encIn encEdge
  let encInEV := encPair encInE encNat
  have hE := (snd encGLWState (encPair (encList encEdge) encMat)).fst'
  have hS_EV := (fst encInEV encNat).fst'.fst'.fst'
  have hα_EV := (fst encInEV encNat).fst'.fst'.snd'.snd'
  have he_EV := (fst encInEV encNat).fst'.snd'
  have hv_EV := (fst encInEV encNat).snd'
  have ht_EV := snd encInEV encNat
  have hpredT : ComputableInPolyTime
      (fun r : (((Algorithm.GLWState × List (ℕ × ℕ) × List (List ℕ)) × (ℕ × ℕ)) × ℕ) × ℕ =>
        !(decide (0 < MaxFlow.entry r.1.1.1.2.2 r.1.2 r.2) &&
          Algorithm.isCritical r.1.1.1.1.adj r.1.1.1.1.terminals r.1.1.2 r.1.2 r.2))
      (encPair encInEV encNat) encBool :=
    comp' bool_not
      (bool_and'
        (binary_lt' (const (encOut := encNat) 0)
          (comp3L computableInPolyTime_entry hα_EV hv_EV ht_EV))
        (comp5L computableInPolyTime_isCritical
          (encGLWState_adj_polyTime hS_EV)
          (encGLWState_terminals_polyTime hS_EV)
          he_EV hv_EV ht_EV))
  have hallT := allWithInput
    (test := fun (q : ((Algorithm.GLWState × List (ℕ × ℕ) × List (List ℕ)) × (ℕ × ℕ)) × ℕ)
        (t : ℕ) => !(decide (0 < MaxFlow.entry q.1.1.2.2 q.2 t) &&
          Algorithm.isCritical q.1.1.1.adj q.1.1.1.terminals q.1.2 q.2 t))
    (encGLWState_terminals_polyTime (fst encInE encNat).fst'.fst') hpredT
  have hallV := allWithInput
    (test := fun (q : (Algorithm.GLWState × List (ℕ × ℕ) × List (List ℕ)) × (ℕ × ℕ))
        (v : ℕ) => q.1.1.terminals.all fun t =>
          !(decide (0 < MaxFlow.entry q.1.2.2 v t) &&
            Algorithm.isCritical q.1.1.adj q.1.1.terminals q.2 v t))
    (comp' computableInPolyTime_glwNonterminals (fst encIn encEdge).fst') hallT
  unfold findSafeEdge
  exact findWithInput
    (test := fun (p : Algorithm.GLWState × List (ℕ × ℕ) × List (List ℕ)) (e : ℕ × ℕ) =>
      p.1.nonterminals.all fun v => p.1.terminals.all fun t =>
        !(decide (0 < MaxFlow.entry p.2.2 v t) &&
          Algorithm.isCritical p.1.adj p.1.terminals e v t))
    hE hallV

/-- The body of `GLWState.removeSafeEdge` after computing the secondary edges `E`. -/
private def removeSafeEdgeBody (S : Algorithm.GLWState) (E : List (ℕ × ℕ)) :
    Option Algorithm.GLWState :=
  (S.minCostSplitAssignment (S.criticalityCost E)).bind fun α =>
    (findSafeEdge S E α).map fun e =>
      { S with adj := Algorithm.deleteArc S.adj e.1 e.2 }

/-- `removeSafeEdgeBody` is computable in polynomial time. -/
private theorem computableInPolyTime_removeSafeEdgeBody :
    ComputableInPolyTime
      (fun p : Algorithm.GLWState × List (ℕ × ℕ) => removeSafeEdgeBody p.1 p.2)
      (encPair encGLWState (encList (encPair encNat encNat))) (encOption encGLWState) := by
  let encEdge := encPair encNat encNat
  let encMat := encList (encList encNat)
  let encSE := encPair encGLWState (encList encEdge)
  let encSEα := encPair encSE encMat
  have hdel : ComputableInPolyTime
      (fun q : ((Algorithm.GLWState × List (ℕ × ℕ)) × List (List ℕ)) × (ℕ × ℕ) =>
        ({ q.1.1.1 with adj := Algorithm.deleteArc q.1.1.1.adj q.2.1 q.2.2 } : Algorithm.GLWState))
      (encPair encSEα encEdge) encGLWState := by
    have hS := (fst encSEα encEdge).fst'.fst'
    have he := snd encSEα encEdge
    exact encGLWState_mk_polyTime
      (comp3L computableInPolyTime_deleteArc (encGLWState_adj_polyTime hS) he.fst' he.snd')
      (encGLWState_alive_polyTime hS)
      (encGLWState_terminals_polyTime hS)
      (encGLWState_capacities_polyTime hS)
      (encGLWState_weights_polyTime hS)
      (encGLWState_part_polyTime hS)
  have hafterα : ComputableInPolyTime
      (fun q : (Algorithm.GLWState × List (ℕ × ℕ)) × List (List ℕ) =>
        (findSafeEdge q.1.1 q.1.2 q.2).map fun e =>
          { q.1.1 with adj := Algorithm.deleteArc q.1.1.adj e.1 e.2 })
      encSEα (encOption encGLWState) :=
    ComputableInPolyTime.optionMapWithInput
      (f := fun (q : (Algorithm.GLWState × List (ℕ × ℕ)) × List (List ℕ)) (e : ℕ × ℕ) =>
        { q.1.1 with adj := Algorithm.deleteArc q.1.1.adj e.1 e.2 })
      (comp3 computableInPolyTime_findSafeEdge
        (fst encSE encMat).fst' (fst encSE encMat).snd' (snd encSE encMat))
      hdel
  unfold removeSafeEdgeBody
  exact optionBindWithInput
    (f := fun (p : Algorithm.GLWState × List (ℕ × ℕ)) (α : List (List ℕ)) =>
      (findSafeEdge p.1 p.2 α).map fun e =>
        { p.1 with adj := Algorithm.deleteArc p.1.adj e.1 e.2 })
    computableInPolyTime_glwMinCostSplitAssignment hafterα

/-- `GLWState.removeSafeEdge` is computable in polynomial time. -/
private theorem computableInPolyTime_glwRemoveSafeEdge :
    ComputableInPolyTime (fun p : Algorithm.GLWState × List (ℕ × ℕ) => p.1.removeSafeEdge p.2)
      (encPair encGLWState (encList (encPair encNat encNat))) (encOption encGLWState) := by
  let encEdge := encPair encNat encNat
  let encSE := encPair encGLWState (encList encEdge)
  have hfull := optionBindWithInput
    (f := fun (q : Algorithm.GLWState × List (ℕ × ℕ)) (E : List (ℕ × ℕ)) =>
      removeSafeEdgeBody q.1 E)
    (comp2 computableInPolyTime_secondaryEdges
      (encGLWState_adj_polyTime (fst encGLWState (encList encEdge)))
      (snd encGLWState (encList encEdge)))
    (comp2 computableInPolyTime_removeSafeEdgeBody
      (fst encSE (encList encEdge)).fst' (snd encSE (encList encEdge)))
  exact of_fun_eq hfull fun p => by
    unfold Algorithm.GLWState.removeSafeEdge Algorithm.GLWState.removeSafeEdgeWith
      removeSafeEdgeBody findSafeEdge
    simp only [Option.bind_eq_bind]
    cases Algorithm.secondaryEdges p.1.adj p.2 with
    | none => rfl
    | some E =>
      simp only [Option.bind_some]
      cases p.1.minCostSplitAssignment (p.1.criticalityCost E) with
      | none => rfl
      | some α =>
        simp only [Option.bind_some]
        cases E.find? (fun e => p.1.nonterminals.all fun v => p.1.terminals.all fun t =>
          !(decide (0 < MaxFlow.entry α v t) &&
            Algorithm.isCritical p.1.adj p.1.terminals e v t)) <;> rfl

/-! ### `GLWState.hallDeficientSet` and `GLWState.roundAndRemove` -/

/-- One shrink step of `GLWState.hallDeficientSet`. -/
private def hallShrinkStep (S : Algorithm.GLWState) (D : List ℕ) : List ℕ :=
  match D.find? (fun t => (Algorithm.terminalMatching S.adj S.nonterminals (D.erase t)).isNone) with
  | some t => D.erase t
  | none => D

/-- `hallShrinkStep` is computable in polynomial time. -/
private theorem computableInPolyTime_hallShrinkStep :
    ComputableInPolyTime (fun p : Algorithm.GLWState × List ℕ => hallShrinkStep p.1 p.2)
      (encPair encGLWState (encList encNat)) (encList encNat) := by
  let encIn := encPair encGLWState (encList encNat)
  have hD := snd encGLWState (encList encNat)
  have htest : ComputableInPolyTime
      (fun q : (Algorithm.GLWState × List ℕ) × ℕ =>
        (Algorithm.terminalMatching q.1.1.adj q.1.1.nonterminals (q.1.2.erase q.2)).isNone)
      (encPair encIn encNat) encBool := by
    have htm := comp3L computableInPolyTime_terminalMatching
      (encGLWState_adj_polyTime (fst encIn encNat).fst')
      (comp' computableInPolyTime_glwNonterminals (fst encIn encNat).fst')
      (listEraseWithInput (fst encIn encNat).snd' (snd encIn encNat))
    exact of_fun_eq (comp' bool_not (optionIsSome htm)) fun q => by
      cases Algorithm.terminalMatching q.1.1.adj q.1.1.nonterminals (q.1.2.erase q.2) <;> rfl
  have hfind := findWithInput
    (test := fun (p : Algorithm.GLWState × List ℕ) (t : ℕ) =>
      (Algorithm.terminalMatching p.1.adj p.1.nonterminals (p.2.erase t)).isNone)
    hD htest
  have hfull := optionElimWithInput
    (body := fun (p : Algorithm.GLWState × List ℕ) (t : ℕ) => p.2.erase t)
    hfind hD (listEraseWithInput (fst encIn encNat).snd' (snd encIn encNat))
  exact of_fun_eq hfull fun p => by
    unfold hallShrinkStep
    cases p.2.find?
      (fun t => (Algorithm.terminalMatching p.1.adj p.1.nonterminals (p.2.erase t)).isNone) <;> rfl

/-- `GLWState.hallDeficientSet` is computable in polynomial time. -/
private theorem computableInPolyTime_glwHallDeficientSet :
    ComputableInPolyTime Algorithm.GLWState.hallDeficientSet encGLWState (encList encNat) := by
  have hts := encGLWState_terminals_polyTime id'
  have hloop : ComputableInPolyTime
      (fun S : Algorithm.GLWState => (hallShrinkStep S)^[S.terminals.length] S.terminals)
      encGLWState (encList encNat) := by
    refine iterateWith (encPar := encGLWState) (encState := encList encNat)
      (par := id) (count := fun S => S.terminals.length) (init := fun S => S.terminals)
      (step := hallShrinkStep) id' (comp' (length_list encNat) hts) hts
      computableInPolyTime_hallShrinkStep
      (bound := fun S => (encGLWState S).length) .self ?_
    intro S i _
    have hsub := hallShrink_iterate_sublist
      (fun D t => (Algorithm.terminalMatching S.adj S.nonterminals (D.erase t)).isNone)
      S.terminals i
    exact (length_encList_sublist encNat hsub).trans (encGLWState_terminals_length_le S)
  have hnotAdj : ComputableInPolyTime
      (fun r : (Algorithm.GLWState × ℕ) × ℕ => decide (r.1.2 ∉ r.1.1.adj.getD r.2 []))
      (encPair (encPair encGLWState encNat) encNat) encBool :=
    decide_not (decide_mem
      (listGetD_binary (encA := encList encNat) []
        (encGLWState_adj_polyTime (fst (encPair encGLWState encNat) encNat).fst')
        (snd (encPair encGLWState encNat) encNat))
      (fst (encPair encGLWState encNat) encNat).snd')
  have hfind := findWithInput
    (test := fun (S : Algorithm.GLWState) (t : ℕ) =>
      S.nonterminals.all fun p => decide (t ∉ S.adj.getD p []))
    hts
    (allWithInput
      (test := fun (q : Algorithm.GLWState × ℕ) (p : ℕ) => decide (q.2 ∉ q.1.adj.getD p []))
      (comp' computableInPolyTime_glwNonterminals (fst encGLWState encNat)) hnotAdj)
  have hfull := optionElimWithInput
    (body := fun (_ : Algorithm.GLWState) (t : ℕ) => [t])
    hfind hloop
    (comp2 (cons encNat) (snd encGLWState encNat) (const (encOut := encList encNat) []))
  exact of_fun_eq hfull fun S => by
    unfold Algorithm.GLWState.hallDeficientSet Algorithm.GLWState.hallDeficientSetWith
      hallShrinkStep
    cases S.terminals.find? (fun t => S.nonterminals.all fun p => decide (t ∉ S.adj.getD p [])) <;>
      rfl

/-- The part-update fold of `GLWState.roundAndRemove`. -/
private def roundPartFold (part : List ℕ) (M : List (ℕ × ℕ)) : List ℕ :=
  M.foldl (fun acc pt => (acc.set pt.2 pt.2).set pt.1 pt.2) part

/-- `roundPartFold` is computable in polynomial time. -/
private theorem computableInPolyTime_roundPartFold :
    ComputableInPolyTime (fun p : List ℕ × List (ℕ × ℕ) => roundPartFold p.1 p.2)
      (encPair (encList encNat) (encList (encPair encNat encNat))) (encList encNat) := by
  let encEdge := encPair encNat encNat
  let encIn := encPair (encList encNat) (encList encEdge)
  have hstep : ComputableInPolyTime
      (fun q : List ℕ × (ℕ × ℕ) => (q.1.set q.2.2 q.2.2).set q.2.1 q.2.2)
      (encPair (encList encNat) encEdge) (encList encNat) := by
    have hacc := fst (encList encNat) encEdge
    have hp := (snd (encList encNat) encEdge).fst'
    have ht := (snd (encList encNat) encEdge).snd'
    exact listSet_binary (listSet_binary hacc ht ht) hp ht
  unfold roundPartFold
  refine foldl' (encA := encEdge) (encL := encList encEdge) (encB := encList encNat)
    (list := fun p => p.2) (init := fun p => p.1)
    (step := fun acc pt => (acc.set pt.2 pt.2).set pt.1 pt.2)
    (snd (encList encNat) (encList encEdge))
    (fst (encList encNat) (encList encEdge))
    hstep
    (B := fun p => (encIn p).length * (2 * (encIn p).length + 1))
    (PolyBounded.self.mul (((PolyBounded.const 2).mul PolyBounded.self).add (.const 1))) ?_
  intro p i _
  set L := (encIn p).length
  have hpL : (encList encNat p.1).length ≤ L := by simp only [L, encIn, length_encPair]; omega
  have hML : (encList encEdge p.2).length ≤ L := by simp only [L, encIn, length_encPair]; omega
  obtain ⟨hlen, hmem⟩ := foldl_roundPart_mem (p.2.take i) p.1
  have h1 := length_encList_le encNat
    ((p.2.take i).foldl (fun acc pt => (acc.set pt.2 pt.2).set pt.1 pt.2) p.1) (b := L)
    fun x hx => by
      rcases hmem x hx with ⟨pt, hpt, rfl⟩ | hpart
      · have hptM : pt ∈ p.2 := List.mem_of_mem_take hpt
        have hptL := SizedListEncoding.length_elem_le (encA := encEdge) (encL := encList encEdge)
          p.2 pt hptM
        have h2L : (encNat pt.2).length ≤ (encEdge pt).length := by
          simp only [encEdge, length_encPair]; omega
        exact h2L.trans (hptL.trans hML)
      · exact (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
          p.1 x hpart).trans hpL
  rw [hlen] at h1
  exact h1.trans (Nat.mul_le_mul_right _
    ((SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) p.1).trans hpL))

/-- The pre-terminals of `S.hallDeficientSet` in `GLWState.roundAndRemove`. -/
private def roundPts (S : Algorithm.GLWState) : List ℕ :=
  let D := S.hallDeficientSet
  S.nonterminals.filter fun p => (S.adj.getD p []).any (· ∈ D)

/-- `roundPts` is computable in polynomial time. -/
private theorem computableInPolyTime_roundPts :
    ComputableInPolyTime roundPts encGLWState (encList encNat) := by
  have hD := computableInPolyTime_glwHallDeficientSet
  have hany := anyWithInput
    (test := fun (q : Algorithm.GLWState × ℕ) (w : ℕ) => decide (w ∈ q.1.hallDeficientSet))
    (listGetD_binary (encA := encList encNat) []
      (encGLWState_adj_polyTime (fst encGLWState encNat)) (snd encGLWState encNat))
    (decide_mem (comp' hD (fst (encPair encGLWState encNat) encNat).fst')
      (snd (encPair encGLWState encNat) encNat))
  unfold roundPts
  exact filterWithInput
    (test := fun (S : Algorithm.GLWState) (p : ℕ) =>
      (S.adj.getD p []).any fun w => decide (w ∈ S.hallDeficientSet))
    computableInPolyTime_glwNonterminals hany

/-- The vertices `D ++ pts` removed by `GLWState.roundAndRemove`. -/
private def roundRemoved (S : Algorithm.GLWState) : List ℕ :=
  S.hallDeficientSet ++ roundPts S

/-- The updated state produced by `GLWState.roundAndRemove` given a matching `M`. -/
private def roundBuild (S : Algorithm.GLWState) (M : List (ℕ × ℕ)) : Algorithm.GLWState :=
  let D := S.hallDeficientSet
  let tD := D.headD 0
  let rm := roundRemoved S
  let kept := (S.terminals.zip S.capacities).filter (·.1 ∉ D)
  { S with
    adj := Algorithm.deleteVertices S.adj rm
    alive := S.alive.filter (· ∉ rm)
    terminals := kept.map (·.1)
    capacities := kept.map (·.2)
    part := roundPartFold (S.part.set tD tD) M }

/-- `GLWState.roundAndRemove` is computable in polynomial time. -/
private theorem computableInPolyTime_glwRoundAndRemove :
    ComputableInPolyTime Algorithm.GLWState.roundAndRemove encGLWState (encOption encGLWState) := by
  let encEdge := encPair encNat encNat
  let encSM := encPair encGLWState (encList encEdge)
  have hD := computableInPolyTime_glwHallDeficientSet
  have htD := listHeadDWithInput hD (const (encOut := encNat) 0)
  have hpts := computableInPolyTime_roundPts
  have hrm : ComputableInPolyTime roundRemoved encGLWState (encList encNat) :=
    comp2 (listAppend encNat) hD hpts
  have hM := comp3L computableInPolyTime_terminalMatching
    (encGLWState_adj_polyTime id') hpts (listEraseWithInput hD htD)
  have hS := fst encGLWState (encList encEdge)
  have hkept := filterWithInput
    (test := fun (q : Algorithm.GLWState × List (ℕ × ℕ)) (tc : ℕ × ℕ) =>
      decide (tc.1 ∉ q.1.hallDeficientSet))
    (comp2 (zip encNat encNat) (encGLWState_terminals_polyTime hS)
      (encGLWState_capacities_polyTime hS))
    (decide_not (decide_mem (comp' hD (fst encSM encEdge).fst') (snd encSM encEdge).fst'))
  have hbuild : ComputableInPolyTime
      (fun q : Algorithm.GLWState × List (ℕ × ℕ) => roundBuild q.1 q.2)
      encSM encGLWState := by
    have htDs := listHeadDWithInput (comp' hD hS) (const (encOut := encNat) 0)
    unfold roundBuild
    exact encGLWState_mk_polyTime
      (comp2 computableInPolyTime_deleteVertices (encGLWState_adj_polyTime hS) (comp' hrm hS))
      (filterWithInput
        (test := fun (q : Algorithm.GLWState × List (ℕ × ℕ)) (v : ℕ) =>
          decide (v ∉ roundRemoved q.1))
        (encGLWState_alive_polyTime hS)
        (decide_not (decide_mem (comp' hrm (fst encSM encNat).fst') (snd encSM encNat))))
      (mapWithInput (f := fun _ (tc : ℕ × ℕ) => tc.1) hkept (snd encSM encEdge).fst')
      (mapWithInput (f := fun _ (tc : ℕ × ℕ) => tc.2) hkept (snd encSM encEdge).snd')
      (encGLWState_weights_polyTime hS)
      (comp2 computableInPolyTime_roundPartFold
        (listSet_binary (encGLWState_part_polyTime hS) htDs htDs)
        (snd encGLWState (encList encEdge)))
  have hfull := ComputableInPolyTime.optionMapWithInput hM hbuild
  exact of_fun_eq hfull fun S => by
    unfold Algorithm.GLWState.roundAndRemove Algorithm.GLWState.roundAndRemoveWith
      roundBuild roundRemoved roundPts roundPartFold
    have hD_eq : S.hallDeficientSetWith Algorithm.terminalMatching = S.hallDeficientSet := rfl
    simp only [hD_eq, Option.bind_eq_bind]
    cases Algorithm.terminalMatching S.adj
      (S.nonterminals.filter fun p => (S.adj.getD p []).any (· ∈ S.hallDeficientSet))
      (S.hallDeficientSet.erase (S.hallDeficientSet.headD 0)) <;> rfl

/-! ### `GLWState.step`, `glWeightedPartition`, and `glWeightedSolve` -/

/-- The leaf-contraction branch of `Algorithm.GLWState.step` is computable in polynomial time. -/
private theorem computableInPolyTime_glwContractBranch :
    ComputableInPolyTime
      (fun q : Algorithm.GLWState × ℕ =>
        some (q.1.contract q.2 ((q.1.adj.getD q.2 []).headD 0)))
      (encPair encGLWState encNat) (encOption encGLWState) := by
  have hS := fst encGLWState encNat
  have hp := snd encGLWState encNat
  have ht := listHeadDWithInput (listGetD_binary [] (encGLWState_adj_polyTime hS) hp)
    (const (encOut := encNat) 0)
  exact comp' (optionSome encGLWState)
    (comp3 computableInPolyTime_glwContract hS hp ht)

/-- One step of `GLWeightedPartition` (`Algorithm.GLWState.step`) is computable in polynomial
time. -/
theorem computableInPolyTime_glwStep :
    ComputableInPolyTime Algorithm.GLWState.step encGLWState (encOption encGLWState) := by
  have hnil := decide_list_eq_nil encNat (encGLWState_alive_polyTime id')
  have hfindZero : ComputableInPolyTime
      (fun S : Algorithm.GLWState => S.capacities.findIdx? fun c => decide (c = 0))
      encGLWState (encOption encUnary) :=
    listFindIdx?_withInput encNat (encGLWState_capacities_polyTime id')
      (binary_eq' (snd encGLWState encNat) (const (encOut := encNat) 0))
  have hleaf : ComputableInPolyTime
      (fun S : Algorithm.GLWState => Algorithm.findLeaf S.adj S.terminals S.nonterminals)
      encGLWState (encOption encNat) :=
    comp3L computableInPolyTime_findLeaf
      (encGLWState_adj_polyTime id')
      (encGLWState_terminals_polyTime id')
      computableInPolyTime_glwNonterminals
  have hmatch : ComputableInPolyTime
      (fun S : Algorithm.GLWState => Algorithm.terminalMatching S.adj S.nonterminals S.terminals)
      encGLWState (encOption (encList (encPair encNat encNat))) :=
    comp3L computableInPolyTime_terminalMatching
      (encGLWState_adj_polyTime id')
      computableInPolyTime_glwNonterminals
      (encGLWState_terminals_polyTime id')
  have hmatchBranch := optionElimWithInput
    (body := fun (S : Algorithm.GLWState) (M : List (ℕ × ℕ)) => S.removeSafeEdge M)
    hmatch computableInPolyTime_glwRoundAndRemove computableInPolyTime_glwRemoveSafeEdge
  have hafterZero := optionElimWithInput
    (body := fun (S : Algorithm.GLWState) (p : ℕ) =>
      some (S.contract p ((S.adj.getD p []).headD 0)))
    hleaf hmatchBranch computableInPolyTime_glwContractBranch
  have hremBranch := comp' (optionSome encGLWState) computableInPolyTime_glwRemoveTerminal
  have hbody := optionElimWithInput
    (body := fun (S : Algorithm.GLWState) (i : ℕ) => some (S.removeTerminal i))
    hfindZero hafterZero hremBranch
  have hfull := ite' hnil (optionSome encGLWState) hbody
  exact of_fun_eq hfull fun S => by
    unfold Algorithm.GLWState.step Algorithm.GLWState.stepWith
    by_cases ha : S.alive = []
    · simp only [ha, decide_true, ↓reduceIte]
    · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte]
      cases S.capacities.findIdx? (fun c => decide (c = 0)) with
      | some i => rfl
      | none =>
        cases Algorithm.findLeaf S.adj S.terminals S.nonterminals with
        | some p => rfl
        | none =>
          cases Algorithm.terminalMatching S.adj S.nonterminals S.terminals <;> rfl

/-- `Algorithm.initialWState` is computable in polynomial time. -/
private theorem computableInPolyTime_initialWState :
    ComputableInPolyTime Algorithm.initialWState encWeightedInstance encGLWState := by
  have hadj := encWeightedInstance_adj_polyTime id'
  have hts := encWeightedInstance_terminals_polyTime id'
  have hn := comp' (length_list (encList encNat)) hadj
  unfold Algorithm.initialWState
  exact encGLWState_mk_polyTime
    (comp2 computableInPolyTime_normalize hadj hts)
    (range_binary_withInput hn)
    hts
    (encWeightedInstance_capacities_polyTime id')
    (encWeightedInstance_weights_polyTime id')
    (replicate hn (const (encOut := encNat) 0))

/-- `Algorithm.glWeightedBudget` is computable in polynomial time in unary. -/
private theorem computableInPolyTime_glWeightedBudget :
    ComputableInPolyTime Algorithm.glWeightedBudget encWeightedInstance encUnary := by
  have hadj := encWeightedInstance_adj_polyTime id'
  have hts := encWeightedInstance_terminals_polyTime id'
  unfold Algorithm.glWeightedBudget
  exact unary_add'
    (comp' (length_list (encList encNat)) hadj)
    (comp' computableInPolyTime_numEdges_unary (comp2 computableInPolyTime_normalize hadj hts))

/-- `glWStateSizeBound (encWeightedInstance I).length + 1` is polynomially bounded in the input
length. -/
private theorem polyBounded_glWStateSizeBound :
    PolyBounded (fun I : WeightedInstance => (encWeightedInstance I).length)
      (fun I => glWStateSizeBound (encWeightedInstance I).length + 1) := by
  unfold glWStateSizeBound
  have hL : PolyBounded (fun I : WeightedInstance => (encWeightedInstance I).length)
      (fun I => (encWeightedInstance I).length) := .self
  have hL1 := hL.add (.const 1)
  have h2L1 := ((PolyBounded.const 2).mul hL).add (.const 1)
  have h2L11 := ((PolyBounded.const 2).mul hL1).add (.const 1)
  have hpart := hL.mul h2L11
  have hcap := hL.mul h2L1
  have hadj := hL.mul (((PolyBounded.const 2).mul hpart).add (.const 1))
  exact (((((PolyBounded.const 2).mul hadj).add ((PolyBounded.const 6).mul hpart)).add
    ((PolyBounded.const 2).mul hcap)).add ((PolyBounded.const 4).mul hL)).add (.const 10)
    |>.add (.const 1)

/-- `Algorithm.glWeightedPartition` is computable in polynomial time on
`encWeightedInstance`. -/
theorem computableInPolyTime_glWeightedPartition :
    ComputableInPolyTime Algorithm.glWeightedPartition
      encWeightedInstance (encOption (encList encNat)) := by
  have hstepOpt : ComputableInPolyTime
      (fun s : Option Algorithm.GLWState => s.bind Algorithm.GLWState.step)
      (encOption encGLWState) (encOption encGLWState) :=
    optionBindWithInput
      (f := fun (_ : Option Algorithm.GLWState) (S : Algorithm.GLWState) => S.step)
      id' (comp' computableInPolyTime_glwStep (snd (encOption encGLWState) encGLWState))
  have hiter : ComputableInPolyTime
      (fun I : WeightedInstance =>
        (fun s : Option Algorithm.GLWState =>
          s.bind Algorithm.GLWState.step)^[Algorithm.glWeightedBudget I]
          (some (Algorithm.initialWState I)))
      encWeightedInstance (encOption encGLWState) :=
    iterate computableInPolyTime_glWeightedBudget
      (comp' (optionSome encGLWState) computableInPolyTime_initialWState)
      hstepOpt polyBounded_glWStateSizeBound
      (fun I i _ => length_encOption_encGLWState_iterate_le I i)
  have hpost : ComputableInPolyTime
      (fun p : WeightedInstance × Algorithm.GLWState =>
        if decide (p.2.alive = []) then some p.2.part else none)
      (encPair encWeightedInstance encGLWState) (encOption (encList encNat)) := by
    have hS := snd encWeightedInstance encGLWState
    exact ite' (decide_list_eq_nil encNat (encGLWState_alive_polyTime hS))
      (comp' (optionSome (encList encNat)) (encGLWState_part_polyTime hS))
      (const (encOut := encOption (encList encNat)) none)
  have hfull := optionElimWithInput
    (body := fun (_ : WeightedInstance) (S : Algorithm.GLWState) =>
      if decide (S.alive = []) then some S.part else none)
    hiter (const (encOut := encOption (encList encNat)) none) hpost
  exact of_fun_eq hfull fun I => by
    unfold Algorithm.glWeightedPartition Algorithm.glWeightedPartitionWith
    have hstep_eq : (fun S : Algorithm.GLWState =>
        S.stepWith Algorithm.terminalMatching Algorithm.GLWState.minCostSplitAssignment) =
        Algorithm.GLWState.step := rfl
    simp only [hstep_eq]
    cases (fun s : Option Algorithm.GLWState =>
        s.bind Algorithm.GLWState.step)^[Algorithm.glWeightedBudget I]
        (some (Algorithm.initialWState I)) with
    | none => rfl
    | some S =>
      by_cases ha : S.alive = []
      · simp only [Option.elim_some, ha, decide_true, ↓reduceIte]
      · simp only [Option.elim_some, ha, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- **Polynomial time of `glWeightedSolve` (Theorems 3 and 4, first conjunct):**
`Algorithm.glWeightedSolve` is computable in polynomial time on `encWeightedInstance`. -/
theorem computableInPolyTime_glWeightedSolve :
    ComputableInPolyTime Algorithm.glWeightedSolve encWeightedInstance (encList encNat) := by
  unfold Algorithm.glWeightedSolve Algorithm.glWeightedSolveWith
  exact optionGetDWithInput computableInPolyTime_glWeightedPartition
    (const (encOut := encList encNat) [])

end Papers.arxiv_2608_30945.PolyTime

end
