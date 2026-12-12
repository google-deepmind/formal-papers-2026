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
public import Papers.arxiv_2608_30945.Algorithm.GLPartition
public import Papers.arxiv_2608_30945.PolyAlg.GLStateBounds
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

/-!
# Polynomial-time bounds for `GLPartition`, `findAssignment`, and `glSolve`

This file proves `Turing.MultiTapeTM.ComputableInPolyTime` for the unweighted algorithms of
`Papers.arxiv_2608_30945.Algorithm.GLPartition` (Algorithms 2 and 3, and the algorithm of
Theorems 1, 2, and 6), composing the polynomial-time subroutines of
`Papers.arxiv_2608_30945.PolyTime` with the reachable state-size bounds of
`Papers.arxiv_2608_30945.PolyAlg.GLStateBounds`.

## Main results

* `Papers.arxiv_2608_30945.PolyTime.computableInPolyTime_glStep`: one step of `GLPartition`.
* `Papers.arxiv_2608_30945.PolyTime.computableInPolyTime_glPartition`: `Algorithm.glPartition`.
* `Papers.arxiv_2608_30945.PolyTime.computableInPolyTime_findAssignment`:
  `Algorithm.findAssignment`.
* `Papers.arxiv_2608_30945.PolyTime.computableInPolyTime_glSolve`: `Algorithm.glSolve`.
-/

public section

namespace Papers.arxiv_2608_30945.PolyTime

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Component certificates for `GLState` -/

/-- `GLState.nonterminals` is computable in polynomial time. -/
theorem computableInPolyTime_glNonterminals :
    ComputableInPolyTime Algorithm.GLState.nonterminals encGLState (encList encNat) := by
  unfold Algorithm.GLState.nonterminals
  refine filterWithInput (encGLState_alive_polyTime id') ?_
  exact decide_not (decide_mem (encGLState_terminals_polyTime (fst encGLState encNat))
    (snd encGLState encNat))

/-- `GLState.removeTerminal` is computable in polynomial time. -/
private theorem computableInPolyTime_glRemoveTerminal :
    ComputableInPolyTime (fun p : Algorithm.GLState × ℕ => p.1.removeTerminal p.2)
      (encPair encGLState encUnary) encGLState := by
  have hS := fst encGLState encUnary
  have hi := snd encGLState encUnary
  have ht := listGetDWithInput (encGLState_terminals_polyTime hS) hi 0
  unfold Algorithm.GLState.removeTerminal
  dsimp only
  exact encGLState_mk_polyTime
    (comp2 computableInPolyTime_deleteVertex (encGLState_adj_polyTime hS) ht)
    (listEraseWithInput (encGLState_alive_polyTime hS) ht)
    (listEraseIdx_unary encNat (encGLState_terminals_polyTime hS) hi)
    (listEraseIdx_unary encNat (encGLState_capacities_polyTime hS) hi)
    (encGLState_assignment_polyTime hS)
    (listSet_binary (encGLState_part_polyTime hS) ht ht)

/-- `GLState.contract` is computable in polynomial time. -/
private theorem computableInPolyTime_glContract :
    ComputableInPolyTime (fun p : Algorithm.GLState × ℕ × ℕ => p.1.contract p.2.1 p.2.2)
      (encPair encGLState (encPair encNat encNat)) encGLState := by
  have hS := fst encGLState (encPair encNat encNat)
  have hv := (snd encGLState (encPair encNat encNat)).fst'
  have ht := (snd encGLState (encPair encNat encNat)).snd'
  have hidx := idxOfWithInput (encGLState_terminals_polyTime hS) ht
  have hsub : ComputableInPolyTime
      (fun q : (Algorithm.GLState × ℕ × ℕ) × ℕ => q.2 - 1)
      (encPair (encPair encGLState (encPair encNat encNat)) encNat) encNat :=
    binary_sub' (snd _ encNat) (const 1)
  unfold Algorithm.GLState.contract
  exact encGLState_mk_polyTime
    (comp3L computableInPolyTime_contractInto (encGLState_adj_polyTime hS) hv ht)
    (listEraseWithInput (encGLState_alive_polyTime hS) hv)
    (encGLState_terminals_polyTime hS)
    (listModify_unary (encGLState_capacities_polyTime hS) hidx hsub)
    (encGLState_assignment_polyTime hS)
    (listSet_binary (encGLState_part_polyTime hS) hv ht)

/-- `GLState.criticalFor` is computable in polynomial time. -/
private theorem computableInPolyTime_glCriticalFor :
    ComputableInPolyTime
      (fun p : Algorithm.GLState × List ℕ × (ℕ × ℕ) × ℕ =>
        p.1.criticalFor p.2.1 p.2.2.1 p.2.2.2)
      (encPair encGLState (encPair (encList encNat) (encPair (encPair encNat encNat) encNat)))
      encBool := by
  have hS := fst encGLState (encPair (encList encNat) (encPair (encPair encNat encNat) encNat))
  have hσ := (snd encGLState
    (encPair (encList encNat) (encPair (encPair encNat encNat) encNat))).fst'
  have he := (snd encGLState
    (encPair (encList encNat) (encPair (encPair encNat encNat) encNat))).snd'.fst'
  have hv := (snd encGLState
    (encPair (encList encNat) (encPair (encPair encNat encNat) encNat))).snd'.snd'
  have hσv := listGetD_binary (encA := encNat) 0 hσ hv
  unfold Algorithm.GLState.criticalFor
  exact comp5L computableInPolyTime_isCritical (encGLState_adj_polyTime hS)
    (encGLState_terminals_polyTime hS) he hv hσv

/-! ### Cycle computation and `GLState.shiftRound` -/

/-- The predecessor map on terminals in `GLState.shiftRound`. -/
private def predStep (ts σ labels : List ℕ) (t : ℕ) : ℕ :=
  σ.getD (labels.getD (ts.idxOf t) 0) 0

/-- Encoding of the parameter triple `(ts, σ, labels)` for `predStep`. -/
private abbrev encPredPar : (List ℕ × List ℕ × List ℕ) ↪ List Bool :=
  encPair (encList encNat) (encPair (encList encNat) (encList encNat))

/-- One step of `predStep` is polynomial-time. -/
private theorem computableInPolyTime_predStep :
    ComputableInPolyTime
      (fun p : (List ℕ × List ℕ × List ℕ) × ℕ => predStep p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair encPredPar encNat) encNat := by
  have hts := (fst encPredPar encNat).fst'
  have hσ := (fst encPredPar encNat).snd'.fst'
  have hlab := (fst encPredPar encNat).snd'.snd'
  have ht := snd encPredPar encNat
  unfold predStep
  exact listGetD_binary 0 hσ (listGetDWithInput hlab (idxOfWithInput hts ht) 0)

/-- Iterated predecessor function `predStep^[k] x` packaged for two-argument composition. -/
private def predIter (par : (List ℕ × List ℕ × List ℕ) × ℕ) (k : ℕ) : ℕ :=
  (predStep par.1.1 par.1.2.1 par.1.2.2)^[k] par.2

/-- Cycle extraction instantiated at `predStep`, packaged for two-argument composition. -/
private def cycleFromPred (par : (List ℕ × List ℕ × List ℕ) × ℕ) (k : ℕ) : List ℕ :=
  Algorithm.GLState.cycleFrom (predStep par.1.1 par.1.2.1 par.1.2.2) par.2 k

/-- Iterating `predStep` for a unary number of steps is polynomial-time. -/
private theorem computableInPolyTime_predIter :
    ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ × List ℕ) × ℕ) × ℕ => predIter p.1 p.2)
      (encPair (encPair encPredPar encNat) encUnary) encNat := by
  unfold predIter
  refine iterateWith (encPar := encPredPar) (encState := encNat)
    (par := fun p => p.1.1) (count := fun p => p.2) (init := fun p => p.1.2)
    (step := fun par t => predStep par.1 par.2.1 par.2.2 t)
    (fst (encPair encPredPar encNat) encUnary).fst'
    (snd (encPair encPredPar encNat) encUnary)
    (fst (encPair encPredPar encNat) encUnary).snd'
    computableInPolyTime_predStep
    (bound := fun p => (encPair (encPair encPredPar encNat) encUnary p).length)
    .self ?_
  intro p i _
  unfold predStep
  rcases iterate_pred_mem p.1.1.2.1 (fun t => p.1.1.2.2.getD (p.1.1.1.idxOf t) 0) p.1.2 i with
    h | h | h
  · rw [h]
    simp only [length_encPair]; omega
  · rw [h]
    simp only [encNat_apply, Nat.zero_bits, List.length_nil, Nat.zero_le]
  · have hmem := SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
      p.1.1.2.1 _ h
    simp only [length_encPair]
    omega

/-- `GLState.cycleFrom` instantiated at `predStep` is polynomial-time for a unary bound `k`. -/
private theorem computableInPolyTime_cycleFromPred :
    ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ × List ℕ) × ℕ) × ℕ => cycleFromPred p.1 p.2)
      (encPair (encPair encPredPar encNat) encUnary) (encList encNat) := by
  let encBase := encPair encPredPar encNat
  let encIn := encPair encBase encUnary
  have hk := snd encBase encUnary
  have hrange := comp' range hk
  have htest : ComputableInPolyTime
      (fun q : (((List ℕ × List ℕ × List ℕ) × ℕ) × ℕ) × ℕ =>
        decide (predIter q.1.1 (q.2 + 1) = q.1.1.2))
      (encPair encIn encUnary) encBool :=
    binary_eq'
      (comp2 computableInPolyTime_predIter (fst encIn encUnary).fst'
        (unary_add' (snd encIn encUnary) (const 1)))
      (fst encIn encUnary).fst'.snd'
  have hfind := findWithInput
    (test := fun (p : ((List ℕ × List ℕ × List ℕ) × ℕ) × ℕ) (j : ℕ) =>
      decide (predIter p.1 (j + 1) = p.1.2))
    hrange htest
  have hlen := optionGetDWithInput
    (ComputableInPolyTime.optionMapWithInput (f := fun _ j => j + 1) hfind
      (unary_add' (snd encIn encUnary) (const 1))) hk
  have hmap := mapWithInput
    (f := fun (p : ((List ℕ × List ℕ × List ℕ) × ℕ) × ℕ) (j : ℕ) => predIter p.1 j)
    (comp' range hlen)
    (comp2 computableInPolyTime_predIter (fst encIn encUnary).fst' (snd encIn encUnary))
  exact of_fun_eq hmap fun _ => rfl

/-- The cycle reassignment fold `(cycle.foldl (fun σ t => σ.set (label t) t) σ)` packaged for
two-argument composition. -/
private def shiftCycleFold (par σc : List ℕ × List ℕ) : List ℕ :=
  σc.2.foldl (fun σ t => σ.set (par.2.getD (par.1.idxOf t) 0) t) σc.1

/-- Applying `shiftCycleFold` is polynomial-time. -/
private theorem computableInPolyTime_shiftCycleFold :
    ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × (List ℕ × List ℕ) => shiftCycleFold p.1 p.2)
      (encPair (encPair (encList encNat) (encList encNat))
        (encPair (encList encNat) (encList encNat)))
      (encList encNat) := by
  unfold shiftCycleFold
  let encP := encPair (encList encNat) (encList encNat)
  let encIn := encPair encP (encPair (encList encNat) (encList encNat))
  have hstep : ComputableInPolyTime
      (fun q : ((List ℕ × List ℕ) × List ℕ) × ℕ =>
        q.1.2.set (q.1.1.2.getD (q.1.1.1.idxOf q.2) 0) q.2)
      (encPair (encPair encP (encList encNat)) encNat) (encList encNat) := by
    have hts := (fst (encPair encP (encList encNat)) encNat).fst'.fst'
    have hlab := (fst (encPair encP (encList encNat)) encNat).fst'.snd'
    have hσ := (fst (encPair encP (encList encNat)) encNat).snd'
    have ht := snd (encPair encP (encList encNat)) encNat
    exact listSet_binary hσ (listGetDWithInput hlab (idxOfWithInput hts ht) 0) ht
  refine foldlWith (encA := encNat) (encL := encList encNat) (encB := encList encNat)
    (encP := encP) (par := fun p => p.1) (list := fun p => p.2.2) (init := fun p => p.2.1)
    (step := fun par σ t => σ.set (par.2.getD (par.1.idxOf t) 0) t)
    (fst encP _) (snd encP _).snd' (snd encP _).fst' hstep
    (B := fun p => (encIn p).length * (2 * (encIn p).length + 1))
    (PolyBounded.self.mul (((PolyBounded.const 2).mul PolyBounded.self).add (.const 1))) ?_
  intro p i _
  set L := (encIn p).length
  have hσL : (encList encNat p.2.1).length ≤ L := by simp only [L, encIn, length_encPair]; omega
  have hcL : (encList encNat p.2.2).length ≤ L := by simp only [L, encIn, length_encPair]; omega
  obtain ⟨hlen, hmem⟩ := foldl_set_mem (fun t => p.1.2.getD (p.1.1.idxOf t) 0)
    (p.2.2.take i) p.2.1
  have h1 := length_encList_le encNat
    ((p.2.2.take i).foldl (fun σ t => σ.set (p.1.2.getD (p.1.1.idxOf t) 0) t) p.2.1) (b := L)
    fun a ha => by
      rcases hmem a ha with hc | hσ
      · exact (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
          p.2.2 a (List.mem_of_mem_take hc)).trans hcL
      · exact (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
          p.2.1 a hσ).trans hσL
  rw [hlen] at h1
  exact h1.trans (Nat.mul_le_mul_right _
    ((SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) p.2.1).trans hσL))

/-- The `labels` list built in the `none` branch of `GLState.shiftRound`. -/
private def shiftLabels (S : Algorithm.GLState) (E : List (ℕ × ℕ)) (σ : List ℕ) : List ℕ :=
  E.map fun e => (S.nonterminals.find? fun v => S.criticalFor σ e v).getD 0

/-- The shifted assignment built in the `none` branch of `GLState.shiftRound`. -/
private def shiftRoundNone (S : Algorithm.GLState) (E : List (ℕ × ℕ)) (σ : List ℕ) : List ℕ :=
  let labels := shiftLabels S E σ
  let label (t : ℕ) : ℕ := labels.getD (S.terminals.idxOf t) 0
  let pred (t : ℕ) : ℕ := σ.getD (label t) 0
  let k := S.terminals.length
  let cycle := Algorithm.GLState.cycleFrom pred (pred^[k] (S.terminals.headD 0)) k
  cycle.foldl (fun σ' t => σ'.set (label t) t) σ

/-- The non-critical edge search in `GLState.shiftRound`. -/
private def shiftFindEdge (S : Algorithm.GLState) (E : List (ℕ × ℕ)) (σ : List ℕ) :
    Option (ℕ × ℕ) :=
  E.find? fun e => S.nonterminals.all fun v => !S.criticalFor σ e v

/-- `shiftLabels` is computable in polynomial time. -/
private theorem computableInPolyTime_shiftLabels :
    ComputableInPolyTime
      (fun p : Algorithm.GLState × List (ℕ × ℕ) × List ℕ => shiftLabels p.1 p.2.1 p.2.2)
      (encPair encGLState (encPair (encList (encPair encNat encNat)) (encList encNat)))
      (encList encNat) := by
  let encEdge := encPair encNat encNat
  let encIn := encPair encGLState (encPair (encList encEdge) (encList encNat))
  have hE := (snd encGLState (encPair (encList encEdge) (encList encNat))).fst'
  have hnonterm : ComputableInPolyTime
      (fun q : (Algorithm.GLState × List (ℕ × ℕ) × List ℕ) × (ℕ × ℕ) => q.1.1.nonterminals)
      (encPair encIn encEdge) (encList encNat) :=
    comp' computableInPolyTime_glNonterminals (fst encIn encEdge).fst'
  have htest : ComputableInPolyTime
      (fun r : ((Algorithm.GLState × List (ℕ × ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ =>
        r.1.1.1.criticalFor r.1.1.2.2 r.1.2 r.2)
      (encPair (encPair encIn encEdge) encNat) encBool :=
    comp4 computableInPolyTime_glCriticalFor
      (fst (encPair encIn encEdge) encNat).fst'.fst'
      (fst (encPair encIn encEdge) encNat).fst'.snd'.snd'
      (fst (encPair encIn encEdge) encNat).snd'
      (snd (encPair encIn encEdge) encNat)
  have hfind := findWithInput
    (test := fun (q : (Algorithm.GLState × List (ℕ × ℕ) × List ℕ) × (ℕ × ℕ)) (v : ℕ) =>
      q.1.1.criticalFor q.1.2.2 q.2 v)
    hnonterm htest
  unfold shiftLabels
  exact mapWithInput
    (f := fun (p : Algorithm.GLState × List (ℕ × ℕ) × List ℕ) (e : ℕ × ℕ) =>
      (p.1.nonterminals.find? fun v => p.1.criticalFor p.2.2 e v).getD 0)
    hE (optionGetDWithInput hfind (const (encOut := encNat) 0))

/-- `shiftRoundNone` is computable in polynomial time. -/
private theorem computableInPolyTime_shiftRoundNone :
    ComputableInPolyTime
      (fun p : Algorithm.GLState × List (ℕ × ℕ) × List ℕ => shiftRoundNone p.1 p.2.1 p.2.2)
      (encPair encGLState (encPair (encList (encPair encNat encNat)) (encList encNat)))
      (encList encNat) := by
  let encEdge := encPair encNat encNat
  have hS := fst encGLState (encPair (encList encEdge) (encList encNat))
  have hσ := (snd encGLState (encPair (encList encEdge) (encList encNat))).snd'
  have hts := encGLState_terminals_polyTime hS
  have hlabels := computableInPolyTime_shiftLabels
  have hpar := hts.prod (hσ.prod hlabels)
  have hk := comp' (length_list encNat) hts
  have hx₀ := listHeadDWithInput hts (const (encOut := encNat) 0)
  have hx := comp2 computableInPolyTime_predIter (hpar.prod hx₀) hk
  have hcycle := comp2 computableInPolyTime_cycleFromPred (hpar.prod hx) hk
  have hfold := comp2 computableInPolyTime_shiftCycleFold (hts.prod hlabels) (hσ.prod hcycle)
  exact of_fun_eq hfold fun _ => rfl

/-- `shiftFindEdge` is computable in polynomial time. -/
private theorem computableInPolyTime_shiftFindEdge :
    ComputableInPolyTime
      (fun p : Algorithm.GLState × List (ℕ × ℕ) × List ℕ => shiftFindEdge p.1 p.2.1 p.2.2)
      (encPair encGLState (encPair (encList (encPair encNat encNat)) (encList encNat)))
      (encOption (encPair encNat encNat)) := by
  let encEdge := encPair encNat encNat
  let encIn := encPair encGLState (encPair (encList encEdge) (encList encNat))
  have hE := (snd encGLState (encPair (encList encEdge) (encList encNat))).fst'
  have hnonterm : ComputableInPolyTime
      (fun q : (Algorithm.GLState × List (ℕ × ℕ) × List ℕ) × (ℕ × ℕ) => q.1.1.nonterminals)
      (encPair encIn encEdge) (encList encNat) :=
    comp' computableInPolyTime_glNonterminals (fst encIn encEdge).fst'
  have hcritNot : ComputableInPolyTime
      (fun r : ((Algorithm.GLState × List (ℕ × ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ =>
        !r.1.1.1.criticalFor r.1.1.2.2 r.1.2 r.2)
      (encPair (encPair encIn encEdge) encNat) encBool :=
    comp' bool_not
      (comp4 computableInPolyTime_glCriticalFor
        (fst (encPair encIn encEdge) encNat).fst'.fst'
        (fst (encPair encIn encEdge) encNat).fst'.snd'.snd'
        (fst (encPair encIn encEdge) encNat).snd'
        (snd (encPair encIn encEdge) encNat))
  unfold shiftFindEdge
  exact findWithInput
    (test := fun (p : Algorithm.GLState × List (ℕ × ℕ) × List ℕ) (e : ℕ × ℕ) =>
      p.1.nonterminals.all fun v => !p.1.criticalFor p.2.2 e v)
    hE
    (allWithInput
      (test := fun (q : (Algorithm.GLState × List (ℕ × ℕ) × List ℕ) × (ℕ × ℕ)) (v : ℕ) =>
        !q.1.1.criticalFor q.1.2.2 q.2 v)
      hnonterm hcritNot)

/-- `GLState.shiftRound` is computable in polynomial time. -/
private theorem computableInPolyTime_glShiftRound :
    ComputableInPolyTime
      (fun p : (Algorithm.GLState × List (ℕ × ℕ)) × (List ℕ × Option (ℕ × ℕ)) =>
        p.1.1.shiftRound p.1.2 p.2)
      (encPair (encPair encGLState (encList (encPair encNat encNat)))
        (encPair (encList encNat) (encOption (encPair encNat encNat))))
      (encPair (encList encNat) (encOption (encPair encNat encNat))) := by
  let encEdge := encPair encNat encNat
  let encSE := encPair encGLState (encList encEdge)
  let encSt := encPair (encList encNat) (encOption encEdge)
  let encIn := encPair encSE encSt
  have hS := (fst encSE encSt).fst'
  have hE := (fst encSE encSt).snd'
  have hσ := (snd encSE encSt).fst'
  have hopt := (snd encSE encSt).snd'
  have hfind := comp3 computableInPolyTime_shiftFindEdge hS hE hσ
  have hnone := comp3 computableInPolyTime_shiftRoundNone hS hE hσ
  have hsomeBody : ComputableInPolyTime
      (fun q : ((Algorithm.GLState × List (ℕ × ℕ)) × (List ℕ × Option (ℕ × ℕ))) × (ℕ × ℕ) =>
        (q.1.2.1, some q.2))
      (encPair encIn encEdge) encSt :=
    (fst encIn encEdge).snd'.fst'.prod (comp' (optionSome encEdge) (snd encIn encEdge))
  have hbranchNone := optionElimWithInput
    (body := fun (p : (Algorithm.GLState × List (ℕ × ℕ)) × (List ℕ × Option (ℕ × ℕ)))
      (e : ℕ × ℕ) => (p.2.1, some e))
    hfind (hnone.prod (const (encOut := encOption encEdge) none)) hsomeBody
  have hfull := optionElimWithInput
    (body := fun (p : (Algorithm.GLState × List (ℕ × ℕ)) × (List ℕ × Option (ℕ × ℕ)))
      (e : ℕ × ℕ) => (p.2.1, some e))
    hopt hbranchNone hsomeBody
  exact of_fun_eq hfull fun p => by
    rcases p with ⟨⟨S, E⟩, ⟨σ, opt⟩⟩
    cases opt with
    | some e => rfl
    | none =>
      unfold Algorithm.GLState.shiftRound shiftFindEdge shiftRoundNone shiftLabels
      dsimp only
      cases E.find? (fun e => S.nonterminals.all fun v => !S.criticalFor σ e v) <;> rfl

/-- The iterated shift loop of `GLState.shiftAssignment`. -/
private def shiftLoop (S : Algorithm.GLState) (E : List (ℕ × ℕ)) :
    List ℕ × Option (ℕ × ℕ) :=
  (S.shiftRound E)^[S.terminals.length * S.nonterminals.length + 1] (S.assignment, none)

/-- `shiftLoop` is computable in polynomial time. -/
private theorem computableInPolyTime_shiftLoop :
    ComputableInPolyTime
      (fun p : Algorithm.GLState × List (ℕ × ℕ) => shiftLoop p.1 p.2)
      (encPair encGLState (encList (encPair encNat encNat)))
      (encPair (encList encNat) (encOption (encPair encNat encNat))) := by
  let encEdge := encPair encNat encNat
  let encSE := encPair encGLState (encList encEdge)
  let encSt := encPair (encList encNat) (encOption encEdge)
  have hS := fst encGLState (encList encEdge)
  have hcount : ComputableInPolyTime
      (fun p : Algorithm.GLState × List (ℕ × ℕ) =>
        p.1.terminals.length * p.1.nonterminals.length + 1)
      encSE encUnary :=
    unary_add'
      (unary_mul' (comp' (length_list encNat) (encGLState_terminals_polyTime hS))
        (comp' (length_list encNat) (comp' computableInPolyTime_glNonterminals hS)))
      (const 1)
  have hinit : ComputableInPolyTime
      (fun p : Algorithm.GLState × List (ℕ × ℕ) => (p.1.assignment, (none : Option (ℕ × ℕ))))
      encSE encSt :=
    (encGLState_assignment_polyTime hS).prod (const (encOut := encOption encEdge) none)
  unfold shiftLoop
  refine iterateWith (encPar := encSE) (encState := encSt)
    (par := id) (count := fun p => p.1.terminals.length * p.1.nonterminals.length + 1)
    (init := fun p => (p.1.assignment, none))
    (step := fun p st => p.1.shiftRound p.2 st)
    id' hcount hinit computableInPolyTime_glShiftRound
    (bound := fun p =>
      2 * ((encSE p).length * (2 * (encSE p).length + 1)) + (encSE p).length + 2)
    ((((PolyBounded.const 2).mul (PolyBounded.self.mul
      (((PolyBounded.const 2).mul PolyBounded.self).add (.const 1)))).add
        PolyBounded.self).add (.const 2)) ?_
  intro p i _
  exact length_encShiftState_le_of_inv (shiftRoundInv_iterate p.1 p.2 i)

/-- Post-processing `shiftLoop` into an optional `(assignment, edge)` pair. -/
private def shiftLoopResult (S : Algorithm.GLState) (E : List (ℕ × ℕ)) :
    Option (List ℕ × (ℕ × ℕ)) :=
  match shiftLoop S E with
  | (σ, some e) => some (σ, e)
  | (_, none) => none

/-- `shiftLoopResult` is computable in polynomial time. -/
private theorem computableInPolyTime_shiftLoopResult :
    ComputableInPolyTime
      (fun p : Algorithm.GLState × List (ℕ × ℕ) => shiftLoopResult p.1 p.2)
      (encPair encGLState (encList (encPair encNat encNat)))
      (encOption (encPair (encList encNat) (encPair encNat encNat))) := by
  let encEdge := encPair encNat encNat
  let encSE := encPair encGLState (encList encEdge)
  let encRes := encPair (encList encNat) encEdge
  have hloop := computableInPolyTime_shiftLoop
  have h := optionElimWithInput
    (body := fun (p : Algorithm.GLState × List (ℕ × ℕ)) (e : ℕ × ℕ) =>
      some ((shiftLoop p.1 p.2).1, e))
    hloop.snd' (const (encOut := encOption encRes) none)
    (comp' (optionSome encRes) ((comp' hloop.fst' (fst encSE encEdge)).prod (snd encSE encEdge)))
  exact of_fun_eq h fun p => by
    unfold shiftLoopResult
    cases shiftLoop p.1 p.2 with
    | mk σ opt => cases opt <;> rfl

/-- `GLState.shiftAssignment` is computable in polynomial time. -/
private theorem computableInPolyTime_glShiftAssignment :
    ComputableInPolyTime Algorithm.GLState.shiftAssignment
      encGLState (encOption (encPair (encList encNat) (encPair encNat encNat))) := by
  let encEdge := encPair encNat encNat
  let encSE := encPair encGLState (encList encEdge)
  have hM : ComputableInPolyTime Algorithm.GLState.preTerminalMatching
      encGLState (encOption (encList encEdge)) := by
    unfold Algorithm.GLState.preTerminalMatching
    exact comp3L computableInPolyTime_terminalMatching
      (encGLState_adj_polyTime id')
      computableInPolyTime_glNonterminals
      (encGLState_terminals_polyTime id')
  have hE : ComputableInPolyTime
      (fun q : Algorithm.GLState × List (ℕ × ℕ) =>
        (Algorithm.secondaryEdges q.1.adj q.2).bind (shiftLoopResult q.1))
      encSE (encOption (encPair (encList encNat) encEdge)) :=
    optionBindWithInput
      (f := fun (q : Algorithm.GLState × List (ℕ × ℕ)) (E : List (ℕ × ℕ)) =>
        shiftLoopResult q.1 E)
      (comp2 computableInPolyTime_secondaryEdges
        (encGLState_adj_polyTime (fst encGLState (encList encEdge)))
        (snd encGLState (encList encEdge)))
      (comp2 computableInPolyTime_shiftLoopResult
        (fst encSE (encList encEdge)).fst' (snd encSE (encList encEdge)))
  have hfull := optionBindWithInput
    (f := fun (S : Algorithm.GLState) (M : List (ℕ × ℕ)) =>
      (Algorithm.secondaryEdges S.adj M).bind (shiftLoopResult S))
    hM hE
  exact of_fun_eq hfull fun S => by
    unfold Algorithm.GLState.shiftAssignment shiftLoopResult shiftLoop
    rfl

/-! ### `GLState.step`, `glPartition`, `findAssignment`, and `glSolve` -/

/-- The shift-and-delete branch of `Algorithm.GLState.step` is computable in polynomial time. -/
private theorem computableInPolyTime_glShiftBranch :
    ComputableInPolyTime
      (fun S : Algorithm.GLState =>
        S.shiftAssignment.map fun r =>
          { S with assignment := r.1, adj := Algorithm.deleteArc S.adj r.2.1 r.2.2 })
      encGLState (encOption encGLState) := by
  have hS := fst encGLState (encPair (encList encNat) (encPair encNat encNat))
  have hr := snd encGLState (encPair (encList encNat) (encPair encNat encNat))
  exact ComputableInPolyTime.optionMapWithInput
    (f := fun (S : Algorithm.GLState) (r : List ℕ × (ℕ × ℕ)) =>
      { S with assignment := r.1, adj := Algorithm.deleteArc S.adj r.2.1 r.2.2 })
    computableInPolyTime_glShiftAssignment
    (encGLState_mk_polyTime
      (comp3L computableInPolyTime_deleteArc (encGLState_adj_polyTime hS)
        hr.snd'.fst' hr.snd'.snd')
      (encGLState_alive_polyTime hS)
      (encGLState_terminals_polyTime hS)
      (encGLState_capacities_polyTime hS)
      hr.fst'
      (encGLState_part_polyTime hS))

/-- The leaf-contraction branch of `Algorithm.GLState.step` is computable in polynomial time. -/
private theorem computableInPolyTime_glContractBranch :
    ComputableInPolyTime
      (fun p : Algorithm.GLState × ℕ =>
        some (p.1.contract p.2 ((p.1.adj.getD p.2 []).headD 0)))
      (encPair encGLState encNat) (encOption encGLState) := by
  have hS := fst encGLState encNat
  have hv := snd encGLState encNat
  have ht := listHeadDWithInput (listGetD_binary [] (encGLState_adj_polyTime hS) hv)
    (const (encOut := encNat) 0)
  exact comp' (optionSome encGLState)
    (comp3 computableInPolyTime_glContract hS hv ht)

/-- One step of `GLPartition` (`Algorithm.GLState.step`) is computable in polynomial time. -/
theorem computableInPolyTime_glStep :
    ComputableInPolyTime Algorithm.GLState.step encGLState (encOption encGLState) := by
  have hnil := decide_list_eq_nil encNat (encGLState_alive_polyTime id')
  have hfindZero : ComputableInPolyTime
      (fun S : Algorithm.GLState => S.capacities.findIdx? fun c => decide (c = 0))
      encGLState (encOption encUnary) :=
    listFindIdx?_withInput encNat (encGLState_capacities_polyTime id')
      (binary_eq' (snd encGLState encNat) (const (encOut := encNat) 0))
  have hleaf : ComputableInPolyTime
      (fun S : Algorithm.GLState => Algorithm.findLeaf S.adj S.terminals S.nonterminals)
      encGLState (encOption encNat) :=
    comp3L computableInPolyTime_findLeaf
      (encGLState_adj_polyTime id')
      (encGLState_terminals_polyTime id')
      computableInPolyTime_glNonterminals
  have hafterZero := optionElimWithInput
    (body := fun (S : Algorithm.GLState) (v : ℕ) =>
      some (S.contract v ((S.adj.getD v []).headD 0)))
    hleaf computableInPolyTime_glShiftBranch computableInPolyTime_glContractBranch
  have hremBranch := comp' (optionSome encGLState) computableInPolyTime_glRemoveTerminal
  have hbody := optionElimWithInput
    (body := fun (S : Algorithm.GLState) (i : ℕ) => some (S.removeTerminal i))
    hfindZero hafterZero hremBranch
  have hfull := ite' hnil (optionSome encGLState) hbody
  exact of_fun_eq hfull fun S => by
    unfold Algorithm.GLState.step
    by_cases ha : S.alive = []
    · simp only [ha, decide_true, ↓reduceIte]
    · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte]
      cases S.capacities.findIdx? (fun c => decide (c = 0)) with
      | some i => rfl
      | none =>
        cases Algorithm.findLeaf S.adj S.terminals S.nonterminals <;> rfl

/-- `Algorithm.initialState` is computable in polynomial time. -/
private theorem computableInPolyTime_initialState :
    ComputableInPolyTime Algorithm.initialState encAssignedInstance encGLState := by
  have hadj := encAssignedInstance_adj_polyTime id'
  have hts := encAssignedInstance_terminals_polyTime id'
  have hn := comp' (length_list (encList encNat)) hadj
  unfold Algorithm.initialState
  exact encGLState_mk_polyTime
    (comp2 computableInPolyTime_normalize hadj hts)
    (range_binary_withInput hn)
    hts
    (encAssignedInstance_capacities_polyTime id')
    (encAssignedInstance_assignment_polyTime id')
    (replicate hn (const (encOut := encNat) 0))

/-- `Algorithm.glBudget` is computable in polynomial time in unary. -/
private theorem computableInPolyTime_glBudget :
    ComputableInPolyTime Algorithm.glBudget encAssignedInstance encUnary := by
  have hadj := encAssignedInstance_adj_polyTime id'
  have hts := encAssignedInstance_terminals_polyTime id'
  unfold Algorithm.glBudget
  exact unary_add'
    (comp' (length_list (encList encNat)) hadj)
    (comp' computableInPolyTime_numEdges_unary (comp2 computableInPolyTime_normalize hadj hts))

/-- `glStateSizeBound (encAssignedInstance x).length + 1` is polynomially bounded in the input
length. -/
private theorem polyBounded_glStateSizeBound :
    PolyBounded (fun x : AssignedInstance => (encAssignedInstance x).length)
      (fun x => glStateSizeBound (encAssignedInstance x).length + 1) := by
  unfold glStateSizeBound
  have hL : PolyBounded (fun x : AssignedInstance => (encAssignedInstance x).length)
      (fun x => (encAssignedInstance x).length) := .self
  have hL1 := hL.add (.const 1)
  have h2L1 := ((PolyBounded.const 2).mul hL).add (.const 1)
  have h2L11 := ((PolyBounded.const 2).mul hL1).add (.const 1)
  have hpart := hL.mul h2L11
  have hcap := hL.mul h2L1
  have hadj := hL.mul (((PolyBounded.const 2).mul hpart).add (.const 1))
  exact (((((PolyBounded.const 2).mul hadj).add ((PolyBounded.const 6).mul hpart)).add
    ((PolyBounded.const 4).mul hcap)).add ((PolyBounded.const 2).mul hL)).add (.const 10)
    |>.add (.const 1)

/-- **Polynomial time of `GLPartition` (Theorem 6, first conjunct):** `Algorithm.glPartition` is
computable in polynomial time on `encAssignedInstance`. -/
theorem computableInPolyTime_glPartition :
    ComputableInPolyTime Algorithm.glPartition
      encAssignedInstance (encOption (encList encNat)) := by
  have hstepOpt : ComputableInPolyTime
      (fun s : Option Algorithm.GLState => s.bind Algorithm.GLState.step)
      (encOption encGLState) (encOption encGLState) :=
    optionBindWithInput
      (f := fun (_ : Option Algorithm.GLState) (S : Algorithm.GLState) => S.step)
      id' (comp' computableInPolyTime_glStep (snd (encOption encGLState) encGLState))
  have hiter : ComputableInPolyTime
      (fun x : AssignedInstance =>
        (fun s : Option Algorithm.GLState => s.bind Algorithm.GLState.step)^[Algorithm.glBudget x]
          (some (Algorithm.initialState x)))
      encAssignedInstance (encOption encGLState) :=
    iterate computableInPolyTime_glBudget
      (comp' (optionSome encGLState) computableInPolyTime_initialState)
      hstepOpt polyBounded_glStateSizeBound
      (fun x i _ => length_encOption_encGLState_iterate_le x i)
  have hpost : ComputableInPolyTime
      (fun p : AssignedInstance × Algorithm.GLState =>
        if decide (p.2.alive = []) then some p.2.part else none)
      (encPair encAssignedInstance encGLState) (encOption (encList encNat)) := by
    have hS := snd encAssignedInstance encGLState
    exact ite' (decide_list_eq_nil encNat (encGLState_alive_polyTime hS))
      (comp' (optionSome (encList encNat)) (encGLState_part_polyTime hS))
      (const (encOut := encOption (encList encNat)) none)
  have hfull := optionElimWithInput
    (body := fun (_ : AssignedInstance) (S : Algorithm.GLState) =>
      if decide (S.alive = []) then some S.part else none)
    hiter (const (encOut := encOption (encList encNat)) none) hpost
  exact of_fun_eq hfull fun x => by
    unfold Algorithm.glPartition
    cases (fun s : Option Algorithm.GLState => s.bind Algorithm.GLState.step)^[Algorithm.glBudget x]
        (some (Algorithm.initialState x)) with
    | none => rfl
    | some S =>
      by_cases ha : S.alive = []
      · simp only [Option.elim_some, ha, decide_true, ↓reduceIte]
      · simp only [Option.elim_some, ha, decide_false, Bool.false_eq_true, ↓reduceIte]

/-! ### `Algorithm.findAssignment` and `Algorithm.glSolve` -/

/-- The arc list of the maximum-flow network built by `Algorithm.findAssignment`. -/
private def findAssignmentArcs (I : Instance) : List (ℕ × ℕ × ℕ) :=
  let n := I.adj.length
  let adj := Algorithm.normalize I.adj I.terminals
  let nonterminals := (List.range n).filter (· ∉ I.terminals)
  nonterminals.map (fun v => (n, v, 1)) ++
    nonterminals.flatMap (fun v =>
      (I.terminals.filter fun t => Algorithm.isEssential adj I.terminals t v).map
        fun t => (v, t, 1)) ++
    (I.terminals.zip I.capacities).map (fun tc => (tc.1, n + 1, tc.2))

/-- The capacity matrix of the network built by `Algorithm.findAssignment`. -/
private def findAssignmentCap (I : Instance) : List (List ℕ) :=
  MaxFlow.matrixOfArcs (I.adj.length + 2) (findAssignmentArcs I)

/-- The residual matrix of the maximum flow computed by `Algorithm.findAssignment`. -/
private def findAssignmentRes (I : Instance) : List (List ℕ) :=
  MaxFlow.maxFlowResidual (findAssignmentCap I) I.adj.length (I.adj.length + 1)

/-- The essential non-terminal-to-terminal arcs of `findAssignmentArcs` are computable in
polynomial time. -/
private theorem computableInPolyTime_findAssignmentEssentialArcs :
    ComputableInPolyTime
      (fun I : Instance =>
        ((List.range I.adj.length).filter (· ∉ I.terminals)).flatMap fun v =>
          (I.terminals.filter fun t =>
            Algorithm.isEssential (Algorithm.normalize I.adj I.terminals) I.terminals t v).map
            fun t => (v, t, 1))
      encInstance (encList (encPair encNat (encPair encNat encNat))) := by
  have hadj := encInstance_adj_polyTime id'
  have hts := encInstance_terminals_polyTime id'
  have hnU := comp' (length_list (encList encNat)) hadj
  have hnorm := comp2 computableInPolyTime_normalize hadj hts
  have hnonterm : ComputableInPolyTime
      (fun I : Instance => (List.range I.adj.length).filter (· ∉ I.terminals))
      encInstance (encList encNat) :=
    filterWithInput
      (test := fun (I : Instance) (v : ℕ) => decide (v ∉ I.terminals))
      (range_binary_withInput hnU)
      (decide_not (decide_mem (comp' hts (fst encInstance encNat)) (snd encInstance encNat)))
  have hfilt := filterWithInput
    (test := fun (q : Instance × ℕ) (t : ℕ) =>
      Algorithm.isEssential (Algorithm.normalize q.1.adj q.1.terminals) q.1.terminals t q.2)
    (comp' hts (fst encInstance encNat))
    (comp4L computableInPolyTime_isEssential
      (comp' hnorm (fst (encPair encInstance encNat) encNat).fst')
      (comp' hts (fst (encPair encInstance encNat) encNat).fst')
      (snd (encPair encInstance encNat) encNat)
      (fst (encPair encInstance encNat) encNat).snd')
  exact flatMapWithInput
    (f := fun (I : Instance) (v : ℕ) =>
      (I.terminals.filter fun t =>
        Algorithm.isEssential (Algorithm.normalize I.adj I.terminals) I.terminals t v).map
        fun t => (v, t, 1))
    hnonterm
    (mapWithInput
      (f := fun (q : Instance × ℕ) (t : ℕ) => (q.2, t, 1))
      hfilt
      ((fst (encPair encInstance encNat) encNat).snd'.prod
        ((snd (encPair encInstance encNat) encNat).prod (const (encOut := encNat) 1))))

/-- `findAssignmentArcs` is computable in polynomial time. -/
private theorem computableInPolyTime_findAssignmentArcs :
    ComputableInPolyTime findAssignmentArcs
      encInstance (encList (encPair encNat (encPair encNat encNat))) := by
  let encArc := encPair encNat (encPair encNat encNat)
  have hadj := encInstance_adj_polyTime id'
  have hts := encInstance_terminals_polyTime id'
  have hcaps := encInstance_capacities_polyTime id'
  have hnU := comp' (length_list (encList encNat)) hadj
  have hnB := comp' unary_to_binary hnU
  have hn1B := binary_add' hnB (const (encOut := encNat) 1)
  have hnonterm : ComputableInPolyTime
      (fun I : Instance => (List.range I.adj.length).filter (· ∉ I.terminals))
      encInstance (encList encNat) :=
    filterWithInput
      (test := fun (I : Instance) (v : ℕ) => decide (v ∉ I.terminals))
      (range_binary_withInput hnU)
      (decide_not (decide_mem (comp' hts (fst encInstance encNat)) (snd encInstance encNat)))
  have ha1 := mapWithInput
    (f := fun (I : Instance) (v : ℕ) => (I.adj.length, v, 1))
    hnonterm
    ((comp' hnB (fst encInstance encNat)).prod
      ((snd encInstance encNat).prod (const (encOut := encNat) 1)))
  have ha3 := mapWithInput
    (f := fun (I : Instance) (tc : ℕ × ℕ) => (tc.1, I.adj.length + 1, tc.2))
    (comp2 (zip encNat encNat) hts hcaps)
    ((snd encInstance (encPair encNat encNat)).fst'.prod
      ((comp' hn1B (fst encInstance (encPair encNat encNat))).prod
        (snd encInstance (encPair encNat encNat)).snd'))
  exact of_fun_eq
    (comp2 (listAppend encArc)
      (comp2 (listAppend encArc) ha1 computableInPolyTime_findAssignmentEssentialArcs) ha3)
    fun _ => rfl

/-- `Algorithm.findAssignment` is computable in polynomial time. -/
theorem computableInPolyTime_findAssignment :
    ComputableInPolyTime Algorithm.findAssignment encInstance (encList encNat) := by
  have hadj := encInstance_adj_polyTime id'
  have hts := encInstance_terminals_polyTime id'
  have hnU := comp' (length_list (encList encNat)) hadj
  have hnB := comp' unary_to_binary hnU
  have hn1B := binary_add' hnB (const (encOut := encNat) 1)
  have hcap : ComputableInPolyTime findAssignmentCap encInstance (encList (encList encNat)) :=
    comp2 computableInPolyTime_matrixOfArcs (unary_add' hnU (const 2))
      computableInPolyTime_findAssignmentArcs
  have hres : ComputableInPolyTime findAssignmentRes encInstance (encList (encList encNat)) :=
    comp3L computableInPolyTime_maxFlowResidual hcap hnB hn1B
  have hflowTest : ComputableInPolyTime
      (fun r : (Instance × ℕ) × ℕ =>
        decide (0 < MaxFlow.flowOn (findAssignmentCap r.1.1) (findAssignmentRes r.1.1) r.1.2 r.2))
      (encPair (encPair encInstance encNat) encNat) encBool :=
    binary_lt' (const (encOut := encNat) 0)
      (comp4L computableInPolyTime_flowOn
        (comp' hcap (fst (encPair encInstance encNat) encNat).fst')
        (comp' hres (fst (encPair encInstance encNat) encNat).fst')
        (fst (encPair encInstance encNat) encNat).snd'
        (snd (encPair encInstance encNat) encNat))
  have hfind := findWithInput
    (test := fun (q : Instance × ℕ) (t : ℕ) =>
      decide (0 < MaxFlow.flowOn (findAssignmentCap q.1) (findAssignmentRes q.1) q.2 t))
    (comp' hts (fst encInstance encNat)) hflowTest
  have hmap := mapWithInput
    (f := fun (I : Instance) (v : ℕ) =>
      (I.terminals.find? fun t =>
        decide (0 < MaxFlow.flowOn (findAssignmentCap I) (findAssignmentRes I) v t)).getD 0)
    (range_binary_withInput hnU)
    (optionGetDWithInput hfind (const (encOut := encNat) 0))
  exact of_fun_eq hmap fun I => by
    unfold Algorithm.findAssignment findAssignmentRes findAssignmentCap findAssignmentArcs
    rfl

/-- **Polynomial time of `glSolve` (Theorems 1 and 2, first conjunct):** `Algorithm.glSolve` is
computable in polynomial time on `encInstance`. -/
theorem computableInPolyTime_glSolve :
    ComputableInPolyTime Algorithm.glSolve encInstance (encList encNat) := by
  have hmk : ComputableInPolyTime
      (fun I : Instance =>
        (⟨I.adj, I.terminals, I.capacities, Algorithm.findAssignment I⟩ : AssignedInstance))
      encInstance encAssignedInstance :=
    encAssignedInstance_mk_polyTime
      (encInstance_adj_polyTime id')
      (encInstance_terminals_polyTime id')
      (encInstance_capacities_polyTime id')
      computableInPolyTime_findAssignment
  unfold Algorithm.glSolve
  exact optionGetDWithInput (comp' computableInPolyTime_glPartition hmk)
    (const (encOut := encList encNat) [])

end Papers.arxiv_2608_30945.PolyTime

end
