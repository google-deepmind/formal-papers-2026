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
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2608_30945.Algorithm.GraphOps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import Papers.arxiv_2608_30945.PolyTime.Combinators
import Papers.arxiv_2608_30945.PolyTime.MaxFlow

/-!
# Polynomial-time certificates for `Algorithm.GraphOps`

This file proves `Turing.MultiTapeTM.ComputableInPolyTime` for all functions of
`Papers.arxiv_2608_30945.Algorithm.GraphOps`: `normalize`, `numEdges` (both unary and binary),
`contractInto`, `deleteVertices`, `findLeaf`, `terminalMatching`, and `secondaryEdges`.
-/

public section

namespace Papers.arxiv_2608_30945.PolyTime

open Algorithm MaxFlow Turing.MultiTapeTM ComputableInPolyTime

private abbrev encAdj : List (List ℕ) ↪ List Bool := encList (encList encNat)
private abbrev encArc3' : (ℕ × ℕ × ℕ) ↪ List Bool := encPair encNat (encPair encNat encNat)

/-- `Algorithm.normalize` runs in polynomial time. -/
theorem computableInPolyTime_normalize :
    ComputableInPolyTime (fun p : List (List ℕ) × List ℕ => Algorithm.normalize p.1 p.2)
      (encPair (encList (encList encNat)) (encList encNat)) (encList (encList encNat)) := by
  let encIn := encPair encAdj (encList encNat)
  unfold Algorithm.normalize
  refine mapIdxWithInput (by fun_prop) ?_
  let Q := encPair encIn (encPair (encList encNat) encUnary)
  have hu : ComputableInPolyTime
      (fun q : (List (List ℕ) × List ℕ) × (List ℕ × ℕ) => q.2.2) Q encNat :=
    unary_to_binary.comp (by fun_prop)
  have hcond : ComputableInPolyTime
      (fun q : (List (List ℕ) × List ℕ) × (List ℕ × ℕ) => decide (q.2.2 ∈ q.1.2)) Q encBool :=
    decide_mem (encA := encNat) (by fun_prop) hu
  have hfilt : ComputableInPolyTime
      (fun q : (List (List ℕ) × List ℕ) × (List ℕ × ℕ) =>
        q.2.1.filter fun w => decide (w < q.1.1.length ∧ w ≠ q.2.2)) Q (encList encNat) := by
    refine filterWithInput (by fun_prop) ?_
    have hlt : ComputableInPolyTime
        (fun r : ((List (List ℕ) × List ℕ) × (List ℕ × ℕ)) × ℕ =>
          decide (r.2 < r.1.1.1.length)) (encPair Q encNat) encBool :=
      binary_lt' (by fun_prop) (unary_to_binary.comp (by fun_prop))
    have hne : ComputableInPolyTime
        (fun r : ((List (List ℕ) × List ℕ) × (List ℕ × ℕ)) × ℕ =>
          decide (r.2 ≠ r.1.2.2)) (encPair Q encNat) encBool :=
      decide_not (binary_eq' (by fun_prop) (unary_to_binary.comp (by fun_prop)))
    exact (bool_and' hlt hne).of_enc_eq fun r => congrArg encBool (by simp)
  exact ite_decide hcond (const []) (eraseDupsWithInput hfilt)

/-- `Algorithm.numEdges` runs in polynomial time with unary output (usable as a loop budget). -/
theorem computableInPolyTime_numEdges_unary :
    ComputableInPolyTime numEdges (encList (encList encNat)) encUnary := by
  unfold numEdges
  have hmap : ComputableInPolyTime (fun adj : List (List ℕ) => adj.map List.length)
      encAdj (encList encUnary) :=
    mapWithInput id' (by fun_prop)
  simpa only [Function.comp_def] using unary_sum.comp hmap

/-- `Algorithm.numEdges` runs in polynomial time with binary output. -/
theorem computableInPolyTime_numEdges :
    ComputableInPolyTime numEdges (encList (encList encNat)) encNat := by
  simpa only [Function.comp_def] using unary_to_binary.comp computableInPolyTime_numEdges_unary

/-- `Algorithm.contractInto` runs in polynomial time. -/
theorem computableInPolyTime_contractInto :
    ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × ℕ => contractInto p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encList encNat)) encNat) encNat) (encList (encList encNat)) := by
  let encIn := encPair (encPair encAdj encNat) encNat
  unfold contractInto
  have hmap : ComputableInPolyTime
      (fun p : (List (List ℕ) × ℕ) × ℕ =>
        p.1.1.map fun row => (row.map fun u => if u = p.1.2 then p.2 else u).eraseDups)
      encIn encAdj := by
    refine mapWithInput (by fun_prop) ?_
    refine eraseDupsWithInput (mapWithInput (by fun_prop) ?_)
    exact ite_decide (binary_eq' (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)
  exact listSet_binary hmap (by fun_prop) (const [])

/-- `Algorithm.deleteVertices` runs in polynomial time. -/
theorem computableInPolyTime_deleteVertices :
    ComputableInPolyTime (fun p : List (List ℕ) × List ℕ => deleteVertices p.1 p.2)
      (encPair (encList (encList encNat)) (encList encNat)) (encList (encList encNat)) := by
  let encIn := encPair encAdj (encList encNat)
  unfold deleteVertices
  refine mapIdxWithInput (by fun_prop) ?_
  let Q := encPair encIn (encPair (encList encNat) encUnary)
  have hu : ComputableInPolyTime
      (fun q : (List (List ℕ) × List ℕ) × (List ℕ × ℕ) => q.2.2) Q encNat :=
    unary_to_binary.comp (by fun_prop)
  have hcond : ComputableInPolyTime
      (fun q : (List (List ℕ) × List ℕ) × (List ℕ × ℕ) => decide (q.2.2 ∈ q.1.2)) Q encBool :=
    decide_mem (encA := encNat) (by fun_prop) hu
  have hfilt : ComputableInPolyTime
      (fun q : (List (List ℕ) × List ℕ) × (List ℕ × ℕ) =>
        q.2.1.filter fun w => decide (w ∉ q.1.2)) Q (encList encNat) :=
    filterWithInput (by fun_prop)
      (decide_not (decide_mem (encA := encNat) (by fun_prop) (by fun_prop)))
  exact ite_decide hcond (const []) hfilt

/-- `Algorithm.findLeaf` runs in polynomial time. -/
theorem computableInPolyTime_findLeaf :
    ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × List ℕ => findLeaf p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encList encNat)) (encList encNat)) (encList encNat))
      (encOption encNat) := by
  let encIn := encPair (encPair encAdj (encList encNat)) (encList encNat)
  unfold findLeaf
  refine findWithInput (by fun_prop) ?_
  let Q := encPair encIn encNat
  have hrow : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List ℕ) × List ℕ) × ℕ => q.1.1.1.getD q.2 [])
      Q (encList encNat) :=
    listGetD_binary (encA := encList encNat) (encL := encAdj) [] (by fun_prop) (by fun_prop)
  have hlen1 : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List ℕ) × List ℕ) × ℕ => (q.1.1.1.getD q.2 []).length == 1)
      Q encBool :=
    unary_beq' ((length_list encNat).comp hrow) (const 1)
  have hhead : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List ℕ) × List ℕ) × ℕ => (q.1.1.1.getD q.2 []).headD 0)
      Q encNat :=
    listHeadDWithInput hrow (const 0)
  have hmem : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List ℕ) × List ℕ) × ℕ =>
        decide ((q.1.1.1.getD q.2 []).headD 0 ∈ q.1.1.2)) Q encBool :=
    decide_mem (encA := encNat) (by fun_prop) hhead
  exact (bool_and' hlen1 hmem).of_enc_eq fun q => congrArg encBool (by
    cases h : q.1.1.1.getD q.2 [] with
    | nil => simp
    | cons t rest =>
      cases rest with
      | nil => simp
      | cons _ _ => simp)

/-- Middle bipartite edges of `terminalMatching` are computable in polynomial time. -/
private theorem computableInPolyTime_matchingEdgeArcs :
    ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × List ℕ =>
        p.1.2.flatMap fun q => ((p.1.1.getD q []).filter (· ∈ p.2)).map fun t => (q, t, 1))
      (encPair (encPair encAdj (encList encNat)) (encList encNat)) (encList encArc3') := by
  let encIn := encPair (encPair encAdj (encList encNat)) (encList encNat)
  refine flatMapWithInput (by fun_prop) ?_
  have hrow : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List ℕ) × List ℕ) × ℕ => q.1.1.1.getD q.2 [])
      (encPair encIn encNat) (encList encNat) :=
    listGetD_binary (encA := encList encNat) (encL := encAdj) [] (by fun_prop) (by fun_prop)
  have hfilt : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List ℕ) × List ℕ) × ℕ =>
        (q.1.1.1.getD q.2 []).filter (· ∈ q.1.2))
      (encPair encIn encNat) (encList encNat) :=
    filterWithInput hrow (decide_mem (encA := encNat) (by fun_prop) (by fun_prop))
  refine mapWithInput hfilt ?_
  exact (by fun_prop : ComputableInPolyTime
    (fun r : (((List (List ℕ) × List ℕ) × List ℕ) × ℕ) × ℕ => (r.1.2, (r.2, 1)))
    (encPair (encPair encIn encNat) encNat) encArc3')

/-- Arc list of the bipartite matching network for `terminalMatching` runs in polynomial time. -/
private theorem computableInPolyTime_matchingArcs :
    ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × List ℕ =>
        let n := p.1.1.length
        p.1.2.map (fun q => (n, q, 1)) ++
          p.1.2.flatMap (fun q => ((p.1.1.getD q []).filter (· ∈ p.2)).map fun t => (q, t, 1)) ++
          p.2.map fun t => (t, n + 1, 1))
      (encPair (encPair encAdj (encList encNat)) (encList encNat)) (encList encArc3') := by
  let encIn := encPair (encPair encAdj (encList encNat)) (encList encNat)
  have ha1 : ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × List ℕ => p.1.2.map fun q => (p.1.1.length, q, 1))
      encIn (encList encArc3') := by
    refine mapWithInput (by fun_prop) ?_
    exact (unary_to_binary.comp (by fun_prop)).prod ((by fun_prop : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List ℕ) × List ℕ) × ℕ => q.2) (encPair encIn encNat) encNat).prod
      (const 1))
  have ha3 : ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × List ℕ => p.2.map fun t => (t, p.1.1.length + 1, 1))
      encIn (encList encArc3') := by
    refine mapWithInput (by fun_prop) ?_
    have hn1 : ComputableInPolyTime
        (fun q : ((List (List ℕ) × List ℕ) × List ℕ) × ℕ => q.1.1.1.length + 1)
        (encPair encIn encNat) encNat :=
      binary_add' (unary_to_binary.comp (by fun_prop)) (const 1)
    exact (by fun_prop : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List ℕ) × List ℕ) × ℕ => q.2)
      (encPair encIn encNat) encNat).prod (hn1.prod (const 1))
  have ha12 : ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × List ℕ =>
        p.1.2.map (fun q => (p.1.1.length, q, 1)) ++
          p.1.2.flatMap (fun q => ((p.1.1.getD q []).filter (· ∈ p.2)).map fun t => (q, t, 1)))
      encIn (encList encArc3') := by
    simpa only [Function.comp_def] using
      (listAppend encArc3').comp (ha1.prod computableInPolyTime_matchingEdgeArcs)
  simpa only [Function.comp_def] using (listAppend encArc3').comp (ha12.prod ha3)

/-- Extracting the matched pre-terminal for each terminal from `(cap, res)` runs in polytime. -/
private theorem computableInPolyTime_matchingExtract :
    let encIn := encPair (encPair encAdj (encList encNat)) (encList encNat)
    let encW := encPair encIn (encPair encAdj encAdj)
    ComputableInPolyTime
      (fun w : ((List (List ℕ) × List ℕ) × List ℕ) × (List (List ℕ) × List (List ℕ)) =>
        w.1.2.mapM fun t =>
          (w.1.1.2.find? fun p => 0 < flowOn w.2.1 w.2.2 p t).map (·, t))
      encW (encOption (encList (encPair encNat encNat))) := by
  let encIn := encPair (encPair encAdj (encList encNat)) (encList encNat)
  let encW := encPair encIn (encPair encAdj encAdj)
  refine listMapMWithInput (by fun_prop) ?_
  refine optionMapWithInput ?_ (by fun_prop)
  refine findWithInput (by fun_prop) ?_
  have hflowArg : ComputableInPolyTime
      (fun r : ((((List (List ℕ) × List ℕ) × List ℕ) ×
          (List (List ℕ) × List (List ℕ))) × ℕ) × ℕ =>
        (((r.1.1.2.1, r.1.1.2.2), r.2), r.1.2))
      (encPair (encPair encW encNat) encNat)
      (encPair (encPair (encPair encAdj encAdj) encNat) encNat) := by fun_prop
  have hflow : ComputableInPolyTime
      (fun r : ((((List (List ℕ) × List ℕ) × List ℕ) ×
          (List (List ℕ) × List (List ℕ))) × ℕ) × ℕ =>
        flowOn r.1.1.2.1 r.1.1.2.2 r.2 r.1.2)
      (encPair (encPair encW encNat) encNat) encNat := by
    simpa only [Function.comp_def] using computableInPolyTime_flowOn.comp hflowArg
  exact binary_lt' (const 0) hflow

/-- `Algorithm.terminalMatching` runs in polynomial time. -/
theorem computableInPolyTime_terminalMatching :
    ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × List ℕ => terminalMatching p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encList encNat)) (encList encNat)) (encList encNat))
      (encOption (encList (encPair encNat encNat))) := by
  let encIn := encPair (encPair encAdj (encList encNat)) (encList encNat)
  have hdim : ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × List ℕ => p.1.1.length + 2) encIn encUnary :=
    unary_add' (by fun_prop) (const 2)
  have hcap : ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × List ℕ =>
        let n := p.1.1.length
        let arcs := p.1.2.map (fun q => (n, q, 1)) ++
          p.1.2.flatMap (fun q => ((p.1.1.getD q []).filter (· ∈ p.2)).map fun t => (q, t, 1)) ++
          p.2.map fun t => (t, n + 1, 1)
        matrixOfArcs (n + 2) arcs) encIn encAdj := by
    simpa only [Function.comp_def] using
      computableInPolyTime_matrixOfArcs.comp (hdim.prod computableInPolyTime_matchingArcs)
  have hn : ComputableInPolyTime (fun p : (List (List ℕ) × List ℕ) × List ℕ => p.1.1.length)
      encIn encNat := unary_to_binary.comp (by fun_prop)
  have hn1 : ComputableInPolyTime (fun p : (List (List ℕ) × List ℕ) × List ℕ => p.1.1.length + 1)
      encIn encNat := binary_add' hn (const 1)
  have hres : ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × List ℕ =>
        let n := p.1.1.length
        let arcs := p.1.2.map (fun q => (n, q, 1)) ++
          p.1.2.flatMap (fun q => ((p.1.1.getD q []).filter (· ∈ p.2)).map fun t => (q, t, 1)) ++
          p.2.map fun t => (t, n + 1, 1)
        maxFlowResidual (matrixOfArcs (n + 2) arcs) n (n + 1)) encIn encAdj := by
    simpa only [Function.comp_def] using
      computableInPolyTime_maxFlowResidual.comp ((hcap.prod hn).prod hn1)
  let encW := encPair encIn (encPair encAdj encAdj)
  have hwith : ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × List ℕ =>
        let n := p.1.1.length
        let arcs := p.1.2.map (fun q => (n, q, 1)) ++
          p.1.2.flatMap (fun q => ((p.1.1.getD q []).filter (· ∈ p.2)).map fun t => (q, t, 1)) ++
          p.2.map fun t => (t, n + 1, 1)
        let cap := matrixOfArcs (n + 2) arcs
        (p, (cap, maxFlowResidual cap n (n + 1)))) encIn encW :=
    id'.prod (hcap.prod hres)
  simpa only [Function.comp_def, terminalMatching] using
    computableInPolyTime_matchingExtract.comp hwith

/-- `Algorithm.secondaryEdges` runs in polynomial time. -/
theorem computableInPolyTime_secondaryEdges :
    ComputableInPolyTime
      (fun p : List (List ℕ) × List (ℕ × ℕ) => secondaryEdges p.1 p.2)
      (encPair (encList (encList encNat)) (encList (encPair encNat encNat)))
      (encOption (encList (encPair encNat encNat))) := by
  let encIn := encPair encAdj (encList (encPair encNat encNat))
  unfold secondaryEdges
  refine listMapMWithInput (by fun_prop) ?_
  refine optionMapWithInput (encA := encNat) ?_ (by fun_prop)
  have hrow : ComputableInPolyTime
      (fun q : (List (List ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) => q.1.1.getD q.2.1 [])
      (encPair encIn (encPair encNat encNat)) (encList encNat) :=
    listGetD_binary (encA := encList encNat) (encL := encAdj) [] (by fun_prop) (by fun_prop)
  refine findWithInput hrow ?_
  exact decide_not (binary_eq' (by fun_prop) (by fun_prop))

end Papers.arxiv_2608_30945.PolyTime

end
