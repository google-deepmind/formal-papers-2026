/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2608_30945.Algorithm.Essential
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Papers.arxiv_2608_30945.PolyTime.Combinators
import Papers.arxiv_2608_30945.PolyTime.MaxFlow

/-!
# Polynomial-time certificates for `Algorithm.Essential`

This file proves `Turing.MultiTapeTM.ComputableInPolyTime` for all functions of
`Papers.arxiv_2608_30945.Algorithm.Essential`: `deleteVertex`, `deleteArc`, `essentialNetwork`,
`transpose`, `reachesSink`, `essentialTerminals`, `isEssential`, and `isCritical`.

Adjacency lists and matrices are encoded with `encList (encList encNat)` and vertex/terminal
indices with `encNat`.
-/

public section

namespace Papers.arxiv_2608_30945.PolyTime

open Algorithm MaxFlow Turing.MultiTapeTM ComputableInPolyTime

private abbrev encMat : List (List ℕ) ↪ List Bool := encList (encList encNat)
private abbrev encArc3 : (ℕ × ℕ × ℕ) ↪ List Bool := encPair encNat (encPair encNat encNat)

/-- `Algorithm.deleteVertex` runs in polynomial time. -/
theorem computableInPolyTime_deleteVertex :
    ComputableInPolyTime (fun p : List (List ℕ) × ℕ => deleteVertex p.1 p.2)
      (encPair (encList (encList encNat)) encNat) (encList (encList encNat)) := by
  unfold deleteVertex
  have hmap : ComputableInPolyTime
      (fun p : List (List ℕ) × ℕ => p.1.map fun row => row.filter (· ≠ p.2))
      (encPair encMat encNat) encMat := by
    refine mapWithInput (by fun_prop) ?_
    refine filterWithInput (by fun_prop) ?_
    exact decide_not (binary_eq' (by fun_prop) (by fun_prop))
  exact listSet_binary hmap (by fun_prop) (const [])

/-- `Algorithm.deleteArc` runs in polynomial time. -/
theorem computableInPolyTime_deleteArc :
    ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × ℕ => deleteArc p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encList encNat)) encNat) encNat) (encList (encList encNat)) := by
  unfold deleteArc
  refine listModify_binary (by fun_prop) (by fun_prop) ?_
  refine filterWithInput (by fun_prop) ?_
  exact decide_not (binary_eq' (by fun_prop) (by fun_prop))

private theorem computableInPolyTime_essentialSplitArcs :
    ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × ℕ =>
        (List.range p.1.1.length).map fun x =>
          (2 * x, 2 * x + 1, if x = p.2 then p.1.2.length + 1 else 1))
      (encPair (encPair encMat (encList encNat)) encNat) (encList encArc3) := by
  let encIn := encPair (encPair encMat (encList encNat)) encNat
  have hn : ComputableInPolyTime (fun p : (List (List ℕ) × List ℕ) × ℕ => p.1.1.length)
      encIn encUnary := by fun_prop
  have hK : ComputableInPolyTime (fun p : (List (List ℕ) × List ℕ) × ℕ => p.1.2.length + 1)
      encIn encNat :=
    binary_add' (unary_to_binary.comp (by fun_prop)) (const 1)
  refine mapWithInput (range.comp hn) ?_
  have hx : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List ℕ) × ℕ) × ℕ => q.2) (encPair encIn encUnary) encNat :=
    unary_to_binary.comp (by fun_prop)
  have hcap : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List ℕ) × ℕ) × ℕ =>
        if q.2 = q.1.2 then q.1.1.2.length + 1 else 1)
      (encPair encIn encUnary) encNat :=
    ite_decide (binary_eq' hx (by fun_prop))
      (by simpa only [Function.comp_def] using hK.comp (fst encIn encUnary)) (const 1)
  exact (binary_mul' (const 2) hx).prod
    ((binary_add' (binary_mul' (const 2) hx) (const 1)).prod hcap)

private theorem computableInPolyTime_essentialEdgeArcs :
    ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × ℕ =>
        (List.range p.1.1.length).flatMap fun x =>
          (p.1.1.getD x []).map fun y => (2 * x + 1, 2 * y, p.1.2.length + 1))
      (encPair (encPair encMat (encList encNat)) encNat) (encList encArc3) := by
  let encIn := encPair (encPair encMat (encList encNat)) encNat
  have hn : ComputableInPolyTime (fun p : (List (List ℕ) × List ℕ) × ℕ => p.1.1.length)
      encIn encUnary := by fun_prop
  refine flatMapWithInput (range.comp hn) ?_
  have hrow : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List ℕ) × ℕ) × ℕ => q.1.1.1.getD q.2 [])
      (encPair encIn encUnary) (encList encNat) :=
    listGetDWithInput (by fun_prop) (by fun_prop) []
  refine mapWithInput hrow ?_
  have hx : ComputableInPolyTime
      (fun r : (((List (List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => r.1.2)
      (encPair (encPair encIn encUnary) encNat) encNat :=
    unary_to_binary.comp (by fun_prop)
  have hK : ComputableInPolyTime
      (fun r : (((List (List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => r.1.1.1.2.length + 1)
      (encPair (encPair encIn encUnary) encNat) encNat :=
    binary_add' (unary_to_binary.comp (by fun_prop)) (const 1)
  exact (binary_add' (binary_mul' (const 2) hx) (const 1)).prod
    ((binary_mul' (const 2) (by fun_prop)).prod hK)

private theorem computableInPolyTime_essentialTermArcs :
    ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × ℕ =>
        p.1.2.map fun t => (2 * t + 1, 2 * p.1.1.length + 1, p.1.2.length + 1))
      (encPair (encPair encMat (encList encNat)) encNat) (encList encArc3) := by
  let encIn := encPair (encPair encMat (encList encNat)) encNat
  refine mapWithInput (by fun_prop) ?_
  have hn' : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List ℕ) × ℕ) × ℕ => q.1.1.1.length)
      (encPair encIn encNat) encNat :=
    unary_to_binary.comp (by fun_prop)
  have hK' : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List ℕ) × ℕ) × ℕ => q.1.1.2.length + 1)
      (encPair encIn encNat) encNat :=
    binary_add' (unary_to_binary.comp (by fun_prop)) (const 1)
  exact (binary_add' (binary_mul' (const 2) (by fun_prop)) (const 1)).prod
    ((binary_add' (binary_mul' (const 2) hn') (const 1)).prod hK')

/-- Concatenating all arc lists of `Algorithm.essentialNetwork` runs in polynomial time. -/
private theorem computableInPolyTime_essentialArcs :
    ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × ℕ =>
        ((List.range p.1.1.length).map fun x =>
            (2 * x, 2 * x + 1, if x = p.2 then p.1.2.length + 1 else 1)) ++
          [(2 * p.1.1.length, 2 * p.2, p.1.2.length + 1)] ++
          ((List.range p.1.1.length).flatMap fun x =>
            (p.1.1.getD x []).map fun y => (2 * x + 1, 2 * y, p.1.2.length + 1)) ++
          p.1.2.map fun t => (2 * t + 1, 2 * p.1.1.length + 1, p.1.2.length + 1))
      (encPair (encPair encMat (encList encNat)) encNat) (encList encArc3) := by
  let encIn := encPair (encPair encMat (encList encNat)) encNat
  have hn : ComputableInPolyTime (fun p : (List (List ℕ) × List ℕ) × ℕ => p.1.1.length)
      encIn encUnary := by fun_prop
  have hK : ComputableInPolyTime (fun p : (List (List ℕ) × List ℕ) × ℕ => p.1.2.length + 1)
      encIn encNat := binary_add' (unary_to_binary.comp (by fun_prop)) (const 1)
  have harcs2 : ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × ℕ => [(2 * p.1.1.length, 2 * p.2, p.1.2.length + 1)])
      encIn (encList encArc3) := by
    simpa only [Function.comp_def] using (cons encArc3).comp
      (((binary_mul' (const 2) (unary_to_binary.comp hn)).prod
        ((binary_mul' (const 2) (by fun_prop)).prod hK)).prod (const []))
  have h12 : ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × ℕ =>
        ((List.range p.1.1.length).map fun x =>
            (2 * x, 2 * x + 1, if x = p.2 then p.1.2.length + 1 else 1)) ++
          [(2 * p.1.1.length, 2 * p.2, p.1.2.length + 1)])
      encIn (encList encArc3) := by
    simpa only [Function.comp_def] using
      (listAppend encArc3).comp (computableInPolyTime_essentialSplitArcs.prod harcs2)
  have h123 : ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × ℕ =>
        ((List.range p.1.1.length).map fun x =>
            (2 * x, 2 * x + 1, if x = p.2 then p.1.2.length + 1 else 1)) ++
          [(2 * p.1.1.length, 2 * p.2, p.1.2.length + 1)] ++
          (List.range p.1.1.length).flatMap fun x =>
            (p.1.1.getD x []).map fun y => (2 * x + 1, 2 * y, p.1.2.length + 1))
      encIn (encList encArc3) := by
    simpa only [Function.comp_def] using
      (listAppend encArc3).comp (h12.prod computableInPolyTime_essentialEdgeArcs)
  simpa only [Function.comp_def] using
    (listAppend encArc3).comp (h123.prod computableInPolyTime_essentialTermArcs)

/-- `Algorithm.essentialNetwork` runs in polynomial time. -/
theorem computableInPolyTime_essentialNetwork :
    ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × ℕ => essentialNetwork p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encList encNat)) (encList encNat)) encNat)
      (encList (encList encNat)) := by
  let encIn := encPair (encPair encMat (encList encNat)) encNat
  have hdim : ComputableInPolyTime (fun p : (List (List ℕ) × List ℕ) × ℕ => 2 * p.1.1.length + 2)
      encIn encUnary := unary_add' (unary_mul' (const 2) (by fun_prop)) (const 2)
  simpa only [Function.comp_def, essentialNetwork] using
    computableInPolyTime_matrixOfArcs.comp (hdim.prod computableInPolyTime_essentialArcs)

/-- `Algorithm.transpose` runs in polynomial time. -/
theorem computableInPolyTime_transpose :
    ComputableInPolyTime transpose
      (encList (encList encNat)) (encList (encList encNat)) := by
  unfold transpose
  refine mapWithInput (range.comp (length_list (encList encNat))) ?_
  refine mapWithInput (range.comp ((length_list (encList encNat)).comp (fst encMat encUnary))) ?_
  exact entry_polyTime (by fun_prop) (unary_to_binary.comp (by fun_prop))
    (unary_to_binary.comp (by fun_prop))

/-- `Algorithm.reachesSink` runs in polynomial time. -/
theorem computableInPolyTime_reachesSink :
    ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × ℕ => reachesSink p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encList encNat)) (encList encNat)) encNat) (encList encBool) := by
  let encIn := encPair (encPair encMat (encList encNat)) encNat
  have h2n : ComputableInPolyTime (fun p : (List (List ℕ) × List ℕ) × ℕ => 2 * p.1.1.length)
      encIn encNat :=
    binary_mul' (const 2) (unary_to_binary.comp (by fun_prop))
  have h2n1 : ComputableInPolyTime (fun p : (List (List ℕ) × List ℕ) × ℕ => 2 * p.1.1.length + 1)
      encIn encNat :=
    binary_add' h2n (const 1)
  have hres : ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × ℕ =>
        maxFlowResidual (essentialNetwork p.1.1 p.1.2 p.2) (2 * p.1.1.length)
          (2 * p.1.1.length + 1))
      encIn encMat := by
    simpa only [Function.comp_def] using
      computableInPolyTime_maxFlowResidual.comp
        ((computableInPolyTime_essentialNetwork.prod h2n).prod h2n1)
  have htrans : ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × ℕ =>
        transpose (maxFlowResidual (essentialNetwork p.1.1 p.1.2 p.2) (2 * p.1.1.length)
          (2 * p.1.1.length + 1)))
      encIn encMat := by
    simpa only [Function.comp_def] using computableInPolyTime_transpose.comp hres
  have hsearch : ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × ℕ =>
        search (transpose (maxFlowResidual (essentialNetwork p.1.1 p.1.2 p.2) (2 * p.1.1.length)
          (2 * p.1.1.length + 1))) (2 * p.1.1.length + 1))
      encIn encSearch := by
    simpa only [Function.comp_def] using computableInPolyTime_search.comp (htrans.prod h2n1)
  exact (encSearch_reached_polyTime hsearch).of_enc_eq fun p =>
    congrArg (encList encBool) rfl

/-- `Algorithm.essentialTerminals` runs in polynomial time. -/
theorem computableInPolyTime_essentialTerminals :
    ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × ℕ => essentialTerminals p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encList encNat)) (encList encNat)) encNat) (encList encNat) := by
  let encIn := encPair (encPair encMat (encList encNat)) encNat
  let encW := encPair encIn (encList encBool)
  have hwith : ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × ℕ => (p, reachesSink p.1.1 p.1.2 p.2)) encIn encW :=
    id'.prod computableInPolyTime_reachesSink
  have hfilt : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List ℕ) × ℕ) × List Bool =>
        q.1.1.2.filter fun t => q.2.getD (2 * t + 1) false && !q.2.getD (2 * t) false)
      encW (encList encNat) := by
    refine filterWithInput (by fun_prop) ?_
    have hR : ComputableInPolyTime
        (fun r : (((List (List ℕ) × List ℕ) × ℕ) × List Bool) × ℕ => r.1.2)
        (encPair encW encNat) (encList encBool) := by fun_prop
    have h2t : ComputableInPolyTime
        (fun r : (((List (List ℕ) × List ℕ) × ℕ) × List Bool) × ℕ => 2 * r.2)
        (encPair encW encNat) encNat :=
      binary_mul' (const 2) (by fun_prop)
    have h2t1 : ComputableInPolyTime
        (fun r : (((List (List ℕ) × List ℕ) × ℕ) × List Bool) × ℕ => 2 * r.2 + 1)
        (encPair encW encNat) encNat :=
      binary_add' h2t (const 1)
    exact bool_and'
      (listGetD_binary (encA := encBool) (encL := encList encBool) false hR h2t1)
      (bool_not.comp (listGetD_binary (encA := encBool) (encL := encList encBool) false hR h2t))
  simpa only [Function.comp_def, essentialTerminals] using hfilt.comp hwith

/-- `Algorithm.isEssential` runs in polynomial time. -/
theorem computableInPolyTime_isEssential :
    ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × ℕ) × ℕ => isEssential p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList (encList encNat)) (encList encNat)) encNat) encNat)
      encBool := by
  let encIn := encPair (encPair (encPair encMat (encList encNat)) encNat) encNat
  have hessArg : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × ℕ) × ℕ => ((p.1.1.1, p.1.1.2), p.2))
      encIn (encPair (encPair encMat (encList encNat)) encNat) := by fun_prop
  have hess : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × ℕ) × ℕ => essentialTerminals p.1.1.1 p.1.1.2 p.2)
      encIn (encList encNat) := by
    simpa only [Function.comp_def] using computableInPolyTime_essentialTerminals.comp hessArg
  have h1 : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × ℕ) × ℕ => !decide (p.2 ∈ p.1.1.2)) encIn encBool :=
    bool_not.comp (decide_mem (encA := encNat) (by fun_prop) (by fun_prop))
  have h2 : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × ℕ) × ℕ =>
        decide (p.1.2 ∈ essentialTerminals p.1.1.1 p.1.1.2 p.2)) encIn encBool :=
    decide_mem (encA := encNat) hess (by fun_prop)
  exact (bool_and' h1 h2).of_enc_eq fun p => congrArg encBool rfl

/-- `Algorithm.isCritical` runs in polynomial time. -/
theorem computableInPolyTime_isCritical :
    ComputableInPolyTime
      (fun p : (((List (List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ =>
        isCritical p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encList (encList encNat)) (encList encNat))
        (encPair encNat encNat)) encNat) encNat) encBool := by
  let encIn := encPair (encPair (encPair (encPair encMat (encList encNat))
    (encPair encNat encNat)) encNat) encNat
  have harg1 : ComputableInPolyTime
      (fun p : (((List (List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ =>
        (((p.1.1.1.1, p.1.1.1.2), p.2), p.1.2))
      encIn (encPair (encPair (encPair encMat (encList encNat)) encNat) encNat) := by fun_prop
  have he1 : ComputableInPolyTime
      (fun p : (((List (List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ =>
        isEssential p.1.1.1.1 p.1.1.1.2 p.2 p.1.2) encIn encBool := by
    simpa only [Function.comp_def] using computableInPolyTime_isEssential.comp harg1
  have hdelArg : ComputableInPolyTime
      (fun p : (((List (List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ =>
        ((p.1.1.1.1, p.1.1.2.1), p.1.1.2.2))
      encIn (encPair (encPair encMat encNat) encNat) := by fun_prop
  have hdel : ComputableInPolyTime
      (fun p : (((List (List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ =>
        deleteArc p.1.1.1.1 p.1.1.2.1 p.1.1.2.2) encIn encMat := by
    simpa only [Function.comp_def] using computableInPolyTime_deleteArc.comp hdelArg
  have harg2 : ComputableInPolyTime
      (fun p : (((List (List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ =>
        (((deleteArc p.1.1.1.1 p.1.1.2.1 p.1.1.2.2, p.1.1.1.2), p.2), p.1.2))
      encIn (encPair (encPair (encPair encMat (encList encNat)) encNat) encNat) :=
    ((hdel.prod (by fun_prop)).prod (by fun_prop)).prod (by fun_prop)
  have he2 : ComputableInPolyTime
      (fun p : (((List (List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ =>
        isEssential (deleteArc p.1.1.1.1 p.1.1.2.1 p.1.1.2.2) p.1.1.1.2 p.2 p.1.2)
      encIn encBool := by
    simpa only [Function.comp_def] using computableInPolyTime_isEssential.comp harg2
  exact (bool_and' he1 (bool_not.comp he2)).of_enc_eq fun p => congrArg encBool rfl

end Papers.arxiv_2608_30945.PolyTime

end
