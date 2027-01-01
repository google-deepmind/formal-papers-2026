/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2608_30945.Algorithm.Compact
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Papers.arxiv_2608_30945.PolyTime.GraphOps
import Papers.arxiv_2608_30945.PolyTime.Combinators
import Papers.arxiv_2608_30945.PolyTime.MaxFlow

/-!
# Polynomial-time certificate for `Algorithm.compactConnectivityTest` (Lemma A.12)

Proves `Turing.MultiTapeTM.ComputableInPolyTime` for the four functions of
`Papers.arxiv_2608_30945.Algorithm.Compact`:

* `computableInPolyTime_compactNetwork`
* `computableInPolyTime_isCompactConnected`
* `computableInPolyTime_compactAssignmentNetwork`
* `computableInPolyTime_compactConnectivityTest`
-/

public section

namespace Papers.arxiv_2608_30945.Compact

open Algorithm MaxFlow PolyTime Turing.MultiTapeTM ComputableInPolyTime

private abbrev encMat : List (List ℕ) ↪ List Bool := encList (encList encNat)
private abbrev encArc3 : (ℕ × ℕ × ℕ) ↪ List Bool := encPair encNat (encPair encNat encNat)
private abbrev encCmpIn : ((List (List ℕ) × List ℕ) × ℕ) × ℕ ↪ List Bool :=
  encPair (encPair (encPair encMat (encList encNat)) encNat) encNat

private theorem computableInPolyTime_compactSplitArcs :
    ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × ℕ) × ℕ =>
        (List.range p.1.1.1.length).map fun x =>
          (2 * x, 2 * x + 1, if x = p.1.2 ∨ x = p.2 then p.1.1.2.length else 1))
      encCmpIn (encList encArc3) := by
  have hn : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × ℕ) × ℕ => p.1.1.1.length) encCmpIn encUnary := by
    fun_prop
  refine mapWithInput (range.comp hn) ?_
  have hx : ComputableInPolyTime
      (fun q : (((List (List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => q.2)
      (encPair encCmpIn encUnary) encNat :=
    unary_to_binary.comp (by fun_prop)
  have hv : ComputableInPolyTime
      (fun q : (((List (List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => q.1.1.2)
      (encPair encCmpIn encUnary) encNat := by fun_prop
  have ht : ComputableInPolyTime
      (fun q : (((List (List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => q.1.2)
      (encPair encCmpIn encUnary) encNat := by fun_prop
  have hcond : ComputableInPolyTime
      (fun q : (((List (List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ =>
        decide (q.2 = q.1.1.2 ∨ q.2 = q.1.2))
      (encPair encCmpIn encUnary) encBool :=
    (bool_or' (binary_eq' hx hv) (binary_eq' hx ht)).of_enc_eq fun q =>
      congrArg encBool (by
        by_cases h1 : q.2 = q.1.1.2 <;> by_cases h2 : q.2 = q.1.2 <;>
          simp only [h1, h2, decide_true, decide_false, Bool.true_or, Bool.or_true,
            Bool.false_or, or_true, or_false, true_or])
  have hk : ComputableInPolyTime
      (fun q : (((List (List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.2.length)
      (encPair encCmpIn encUnary) encNat :=
    unary_to_binary.comp (by fun_prop)
  have hcap : ComputableInPolyTime
      (fun q : (((List (List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ =>
        if q.2 = q.1.1.2 ∨ q.2 = q.1.2 then q.1.1.1.2.length else 1)
      (encPair encCmpIn encUnary) encNat :=
    ite_decide hcond hk (const 1)
  exact (binary_mul' (const 2) hx).prod
    ((binary_add' (binary_mul' (const 2) hx) (const 1)).prod hcap)

private theorem computableInPolyTime_compactEdgeArcs :
    ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × ℕ) × ℕ =>
        (List.range p.1.1.1.length).flatMap fun x =>
          (p.1.1.1.getD x []).map fun y => (2 * x + 1, 2 * y, p.1.1.2.length))
      encCmpIn (encList encArc3) := by
  have hn : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × ℕ) × ℕ => p.1.1.1.length) encCmpIn encUnary := by
    fun_prop
  refine flatMapWithInput (range.comp hn) ?_
  have hrow : ComputableInPolyTime
      (fun q : (((List (List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1.getD q.2 [])
      (encPair encCmpIn encUnary) (encList encNat) :=
    listGetDWithInput (by fun_prop) (by fun_prop) []
  refine mapWithInput hrow ?_
  have hx : ComputableInPolyTime
      (fun r : ((((List (List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => r.1.2)
      (encPair (encPair encCmpIn encUnary) encNat) encNat :=
    unary_to_binary.comp (by fun_prop)
  have hk : ComputableInPolyTime
      (fun r : ((((List (List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => r.1.1.1.1.2.length)
      (encPair (encPair encCmpIn encUnary) encNat) encNat :=
    unary_to_binary.comp (by fun_prop)
  exact (binary_add' (binary_mul' (const 2) hx) (const 1)).prod
    ((binary_mul' (const 2) (by fun_prop)).prod hk)

private theorem computableInPolyTime_compactTermArcs :
    ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × ℕ) × ℕ =>
        p.1.1.2.map fun t' => (2 * t' + 1, 2 * p.1.1.1.length + 1, p.1.1.2.length))
      encCmpIn (encList encArc3) := by
  refine mapWithInput (by fun_prop) ?_
  have hn' : ComputableInPolyTime
      (fun q : (((List (List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1.length)
      (encPair encCmpIn encNat) encNat :=
    unary_to_binary.comp (by fun_prop)
  have hk' : ComputableInPolyTime
      (fun q : (((List (List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.2.length)
      (encPair encCmpIn encNat) encNat :=
    unary_to_binary.comp (by fun_prop)
  exact (binary_add' (binary_mul' (const 2) (by fun_prop)) (const 1)).prod
    ((binary_add' (binary_mul' (const 2) hn') (const 1)).prod hk')

/-- The source arc `[(2n, 2v, k)]` of `compactNetwork` is computable in polynomial time. -/
private theorem computableInPolyTime_compactSrcArc :
    ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × ℕ) × ℕ =>
        [(2 * p.1.1.1.length, 2 * p.1.2, p.1.1.2.length)])
      encCmpIn (encList encArc3) := by
  have hn : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × ℕ) × ℕ => p.1.1.1.length) encCmpIn encUnary := by
    fun_prop
  have hk : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × ℕ) × ℕ => p.1.1.2.length) encCmpIn encNat :=
    unary_to_binary.comp (by fun_prop)
  simpa only [Function.comp_def] using (cons encArc3).comp
    (((binary_mul' (const 2) (unary_to_binary.comp hn)).prod
      ((binary_mul' (const 2) (by fun_prop)).prod hk)).prod (const []))

/-- `Algorithm.compactNetwork` runs in polynomial time. -/
theorem computableInPolyTime_compactNetwork :
    ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × ℕ) × ℕ => compactNetwork p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList (encList encNat)) (encList encNat)) encNat) encNat)
      (encList (encList encNat)) := by
  have hn : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × ℕ) × ℕ => p.1.1.1.length) encCmpIn encUnary := by
    fun_prop
  have hdim : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × ℕ) × ℕ => 2 * p.1.1.1.length + 2) encCmpIn encUnary :=
    unary_add' (unary_mul' (const 2) hn) (const 2)
  have h12 : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × ℕ) × ℕ =>
        ((List.range p.1.1.1.length).map fun x =>
            (2 * x, 2 * x + 1, if x = p.1.2 ∨ x = p.2 then p.1.1.2.length else 1)) ++
          [(2 * p.1.1.1.length, 2 * p.1.2, p.1.1.2.length)])
      encCmpIn (encList encArc3) := by
    simpa only [Function.comp_def] using
      (listAppend encArc3).comp
        (computableInPolyTime_compactSplitArcs.prod computableInPolyTime_compactSrcArc)
  have h123 : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × ℕ) × ℕ =>
        ((List.range p.1.1.1.length).map fun x =>
            (2 * x, 2 * x + 1, if x = p.1.2 ∨ x = p.2 then p.1.1.2.length else 1)) ++
          [(2 * p.1.1.1.length, 2 * p.1.2, p.1.1.2.length)] ++
          (List.range p.1.1.1.length).flatMap fun x =>
            (p.1.1.1.getD x []).map fun y => (2 * x + 1, 2 * y, p.1.1.2.length))
      encCmpIn (encList encArc3) := by
    simpa only [Function.comp_def] using
      (listAppend encArc3).comp (h12.prod computableInPolyTime_compactEdgeArcs)
  have harcs : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × ℕ) × ℕ =>
        ((List.range p.1.1.1.length).map fun x =>
            (2 * x, 2 * x + 1, if x = p.1.2 ∨ x = p.2 then p.1.1.2.length else 1)) ++
          [(2 * p.1.1.1.length, 2 * p.1.2, p.1.1.2.length)] ++
          ((List.range p.1.1.1.length).flatMap fun x =>
            (p.1.1.1.getD x []).map fun y => (2 * x + 1, 2 * y, p.1.1.2.length)) ++
          p.1.1.2.map fun t' => (2 * t' + 1, 2 * p.1.1.1.length + 1, p.1.1.2.length))
      encCmpIn (encList encArc3) := by
    simpa only [Function.comp_def] using
      (listAppend encArc3).comp (h123.prod computableInPolyTime_compactTermArcs)
  simpa only [Function.comp_def, compactNetwork] using
    computableInPolyTime_matrixOfArcs.comp (hdim.prod harcs)

/-- `Algorithm.isCompactConnected` runs in polynomial time. -/
theorem computableInPolyTime_isCompactConnected :
    ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × ℕ) × ℕ => isCompactConnected p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList (encList encNat)) (encList encNat)) encNat) encNat)
      encBool := by
  have h2n : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × ℕ) × ℕ => 2 * p.1.1.1.length) encCmpIn encNat :=
    binary_mul' (const 2) (unary_to_binary.comp (by fun_prop))
  have h2n1 : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × ℕ) × ℕ => 2 * p.1.1.1.length + 1) encCmpIn encNat :=
    binary_add' h2n (const 1)
  have hmfv : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × ℕ) × ℕ =>
        maxFlowValue (compactNetwork p.1.1.1 p.1.1.2 p.1.2 p.2)
          (2 * p.1.1.1.length) (2 * p.1.1.1.length + 1)) encCmpIn encNat := by
    simpa only [Function.comp_def] using
      computableInPolyTime_maxFlowValue.comp
        ((computableInPolyTime_compactNetwork.prod h2n).prod h2n1)
  have hk : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × ℕ) × ℕ => p.1.1.2.length) encCmpIn encNat :=
    unary_to_binary.comp (by fun_prop)
  simpa only [isCompactConnected] using binary_beq' hmfv hk

private abbrev encAssgnIn : (List (List ℕ) × List ℕ) × List ℕ ↪ List Bool :=
  encPair (encPair encMat (encList encNat)) (encList encNat)

private theorem computableInPolyTime_nonterminals :
    ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × List ℕ =>
        (List.range p.1.1.length).filter (· ∉ p.1.2))
      encAssgnIn (encList encUnary) := by
  have hrange : ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × List ℕ => List.range p.1.1.length)
      encAssgnIn (encList encUnary) := by fun_prop
  refine filterWithInput hrange ?_
  have hv : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List ℕ) × List ℕ) × ℕ => q.2)
      (encPair encAssgnIn encUnary) encNat :=
    unary_to_binary.comp (by fun_prop)
  exact decide_not (decide_mem (encA := encNat) (by fun_prop) hv)

/-- The terminal-to-sink capacity arcs of `compactAssignmentNetwork` are computable in polynomial
time. -/
private theorem computableInPolyTime_cmpAssignSinkArcs :
    ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × List ℕ =>
        (p.1.2.zip p.2).map fun tc => (tc.1, p.1.1.length + 1, tc.2))
      encAssgnIn (encList encArc3) := by
  have hzip : ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × List ℕ => p.1.2.zip p.2)
      encAssgnIn (encList (encPair encNat encNat)) :=
    (zip encNat encNat).comp ((by fun_prop : ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × List ℕ => p.1.2) encAssgnIn (encList encNat)).prod
      (by fun_prop))
  refine mapWithInput hzip ?_
  have hn1 : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List ℕ) × List ℕ) × (ℕ × ℕ) => q.1.1.1.length + 1)
      (encPair encAssgnIn (encPair encNat encNat)) encNat :=
    binary_add' (unary_to_binary.comp (by fun_prop)) (const 1)
  exact (by fun_prop : ComputableInPolyTime
    (fun q : ((List (List ℕ) × List ℕ) × List ℕ) × (ℕ × ℕ) => q.2.1)
    (encPair encAssgnIn (encPair encNat encNat)) encNat).prod (hn1.prod (by fun_prop))

/-- The compact-connection bipartite arcs of `compactAssignmentNetwork` are computable in
polynomial time. -/
private theorem computableInPolyTime_cmpAssignEdgeArcs :
    ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × List ℕ =>
        ((List.range p.1.1.length).filter (· ∉ p.1.2)).flatMap fun v =>
          (p.1.2.filter fun t => isCompactConnected p.1.1 p.1.2 v t).map fun t => (v, t, 1))
      encAssgnIn (encList encArc3) := by
  refine flatMapWithInput computableInPolyTime_nonterminals ?_
  have hfilt : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List ℕ) × List ℕ) × ℕ =>
        q.1.1.2.filter fun t => isCompactConnected q.1.1.1 q.1.1.2 q.2 t)
      (encPair encAssgnIn encUnary) (encList encNat) := by
    refine filterWithInput (by fun_prop) ?_
    have harg : ComputableInPolyTime
        (fun r : (((List (List ℕ) × List ℕ) × List ℕ) × ℕ) × ℕ =>
          (((r.1.1.1.1, r.1.1.1.2), r.1.2), r.2))
        (encPair (encPair encAssgnIn encUnary) encNat) encCmpIn :=
      (((by fun_prop : ComputableInPolyTime
          (fun r : (((List (List ℕ) × List ℕ) × List ℕ) × ℕ) × ℕ => r.1.1.1.1)
          (encPair (encPair encAssgnIn encUnary) encNat) encMat).prod
        (by fun_prop)).prod
        (unary_to_binary.comp (by fun_prop))).prod (by fun_prop)
    simpa only [Function.comp_def] using computableInPolyTime_isCompactConnected.comp harg
  refine mapWithInput hfilt ?_
  have hv : ComputableInPolyTime
      (fun r : (((List (List ℕ) × List ℕ) × List ℕ) × ℕ) × ℕ => r.1.2)
      (encPair (encPair encAssgnIn encUnary) encNat) encNat :=
    unary_to_binary.comp (by fun_prop)
  exact hv.prod ((by fun_prop : ComputableInPolyTime
    (fun r : (((List (List ℕ) × List ℕ) × List ℕ) × ℕ) × ℕ => r.2)
    (encPair (encPair encAssgnIn encUnary) encNat) encNat).prod (const 1))

/-- `Algorithm.compactAssignmentNetwork` runs in polynomial time. -/
theorem computableInPolyTime_compactAssignmentNetwork :
    ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × List ℕ => compactAssignmentNetwork p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encList encNat)) (encList encNat)) (encList encNat))
      (encList (encList encNat)) := by
  have hdim : ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × List ℕ => p.1.1.length + 2) encAssgnIn encUnary :=
    unary_add' (by fun_prop) (const 2)
  have ha1 : ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × List ℕ =>
        ((List.range p.1.1.length).filter (· ∉ p.1.2)).map fun v => (p.1.1.length, v, 1))
      encAssgnIn (encList encArc3) := by
    refine mapWithInput computableInPolyTime_nonterminals ?_
    have hn : ComputableInPolyTime
        (fun q : ((List (List ℕ) × List ℕ) × List ℕ) × ℕ => q.1.1.1.length)
        (encPair encAssgnIn encUnary) encNat :=
      unary_to_binary.comp (by fun_prop)
    have hv : ComputableInPolyTime
        (fun q : ((List (List ℕ) × List ℕ) × List ℕ) × ℕ => q.2)
        (encPair encAssgnIn encUnary) encNat :=
      unary_to_binary.comp (by fun_prop)
    exact hn.prod (hv.prod (const 1))
  have ha12 : ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × List ℕ =>
        ((List.range p.1.1.length).filter (· ∉ p.1.2)).map (fun v => (p.1.1.length, v, 1)) ++
          (p.1.2.zip p.2).map fun tc => (tc.1, p.1.1.length + 1, tc.2))
      encAssgnIn (encList encArc3) := by
    simpa only [Function.comp_def] using
      (listAppend encArc3).comp (ha1.prod computableInPolyTime_cmpAssignSinkArcs)
  have harcs : ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × List ℕ =>
        ((List.range p.1.1.length).filter (· ∉ p.1.2)).map (fun v => (p.1.1.length, v, 1)) ++
          ((p.1.2.zip p.2).map fun tc => (tc.1, p.1.1.length + 1, tc.2)) ++
          ((List.range p.1.1.length).filter (· ∉ p.1.2)).flatMap fun v =>
            (p.1.2.filter fun t => isCompactConnected p.1.1 p.1.2 v t).map fun t => (v, t, 1))
      encAssgnIn (encList encArc3) := by
    simpa only [Function.comp_def] using
      (listAppend encArc3).comp (ha12.prod computableInPolyTime_cmpAssignEdgeArcs)
  simpa only [Function.comp_def, compactAssignmentNetwork] using
    computableInPolyTime_matrixOfArcs.comp (hdim.prod harcs)

/-- **First conjunct of Lemma A.12**: `Algorithm.compactConnectivityTest` runs in polynomial time
on binary-encoded instances. -/
theorem computableInPolyTime_compactConnectivityTest :
    ComputableInPolyTime Algorithm.compactConnectivityTest encInstance encBool := by
  have hadj : ComputableInPolyTime (fun I : Instance => I.adj) encInstance encMat :=
    encInstance_adj_polyTime id'
  have hts : ComputableInPolyTime (fun I : Instance => I.terminals) encInstance (encList encNat) :=
    encInstance_terminals_polyTime id'
  have hcs : ComputableInPolyTime (fun I : Instance => I.capacities) encInstance (encList encNat) :=
    encInstance_capacities_polyTime id'
  have hnorm : ComputableInPolyTime (fun I : Instance => Algorithm.normalize I.adj I.terminals)
      encInstance encMat := by
    simpa only [Function.comp_def] using computableInPolyTime_normalize.comp (hadj.prod hts)
  have hn : ComputableInPolyTime
      (fun I : Instance => (Algorithm.normalize I.adj I.terminals).length) encInstance encNat :=
    unary_to_binary.comp ((length_list (encList encNat)).comp hnorm)
  have hn1 : ComputableInPolyTime
      (fun I : Instance => (Algorithm.normalize I.adj I.terminals).length + 1)
      encInstance encNat :=
    binary_add' hn (const 1)
  have hk : ComputableInPolyTime (fun I : Instance => I.terminals.length) encInstance encNat :=
    unary_to_binary.comp ((length_list encNat).comp hts)
  have hnk : ComputableInPolyTime
      (fun I : Instance => (Algorithm.normalize I.adj I.terminals).length - I.terminals.length)
      encInstance encNat :=
    binary_sub' hn hk
  have hsum : ComputableInPolyTime (fun I : Instance => I.capacities.sum) encInstance encNat := by
    simpa only [Function.comp_def] using binary_sum.comp hcs
  have hnet : ComputableInPolyTime
      (fun I : Instance =>
        compactAssignmentNetwork (Algorithm.normalize I.adj I.terminals) I.terminals I.capacities)
      encInstance encMat := by
    simpa only [Function.comp_def] using
      computableInPolyTime_compactAssignmentNetwork.comp ((hnorm.prod hts).prod hcs)
  have hmfv : ComputableInPolyTime
      (fun I : Instance =>
      maxFlowValue
        (compactAssignmentNetwork (Algorithm.normalize I.adj I.terminals) I.terminals I.capacities)
        (Algorithm.normalize I.adj I.terminals).length
        ((Algorithm.normalize I.adj I.terminals).length + 1))
      encInstance encNat := by
    simpa only [Function.comp_def] using
      computableInPolyTime_maxFlowValue.comp ((hnet.prod hn).prod hn1)
  exact (bool_and' (binary_beq' hsum hnk) (binary_beq' hmfv hnk)).of_enc_eq fun _ => rfl

end Papers.arxiv_2608_30945.Compact

end
