/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2608_30945.Algorithm.Compact
public import Papers.arxiv_2608_30945.Statement.Main
public import Papers.arxiv_2608_30945.Statement.Relaxed
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Papers.arxiv_2608_30945.Relaxed.Hierarchy
import Papers.arxiv_2608_30945.Assign.Network
import Papers.arxiv_2608_30945.Bridge.Normalize
import Papers.arxiv_2608_30945.Bridge.Output
import Papers.arxiv_2608_30945.Compact.Flow
import Papers.arxiv_2608_30945.Compact.Normalize
import Papers.arxiv_2608_30945.Compact.PolyTime
import Papers.arxiv_2608_30945.Flow.Augment
import Papers.arxiv_2608_30945.Flow.EdmondsKarp
import Papers.arxiv_2608_30945.Theorems

/-!
# Recognizing compact connectivity (Lemma A.12) and Corollary A.15

Completes the proof of Lemma A.12 (Appendix A) and proves Corollary A.15:

* Identifies `Algorithm.compactAssignmentNetwork` with `Assign.assignCap` (same entries in a
  different arc order) to reuse the bipartite flow network properties of `Assign.Network`.
* Shows that an integral flow of value `n - k` in `compactAssignmentNetwork` exists if and only if
  a witness assignment `σ : V \ T → T` of Lemma A.8 (`IsCompactWitness`) exists, completing the
  correctness of `Algorithm.compactConnectivityTest`.
* Combines correctness with `Compact.computableInPolyTime_compactConnectivityTest` to prove
  `lemma_A_12`.
* Combines `lemma_A_14` with `theorem_2` to prove `corollary_A_15`.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset MaxFlow Cslib.Algorithms.Lean.MaxFlow Assign Turing.MultiTapeTM

section BipartiteNetwork

private abbrev cmpAdj (I : Instance) : List (List ℕ) :=
  Algorithm.normalize I.adj I.terminals

private abbrev cmpNonterm (adj : List (List ℕ)) (ts : List ℕ) : List ℕ :=
  (List.range adj.length).filter (· ∉ ts)

private abbrev cmpCap (adj : List (List ℕ)) (ts cs : List ℕ) : List (List ℕ) :=
  assignCap adj.length (cmpNonterm adj ts) ts cs (fun _ => 1)
    (Algorithm.isCompactConnected adj ts)

/-- `Algorithm.compactAssignmentNetwork` equals `Assign.assignCap` with unit non-terminal weights
and predicate `Algorithm.isCompactConnected` (the two matrices only reorder their arc groups). -/
private theorem compactAssignmentNetwork_eq_assignCap (adj : List (List ℕ)) (ts cs : List ℕ) :
    Algorithm.compactAssignmentNetwork adj ts cs = cmpCap adj ts cs := by
  let lhs := Algorithm.compactAssignmentNetwork adj ts cs
  let rhs := cmpCap adj ts cs
  have hlenL : lhs.length = adj.length + 2 := length_matrixOfArcs _ _
  have hlenR : rhs.length = adj.length + 2 := length_assignCap
  have hsqL : IsSquare lhs := isSquare_matrixOfArcs _ _
  have hsqR : IsSquare rhs := isSquare_assignCap
  refine List.ext_getElem (hlenL.trans hlenR.symm) fun u huL huR => ?_
  have hu : u < adj.length + 2 := hlenL ▸ huL
  have hrowL : lhs[u].length = adj.length + 2 := hlenL ▸ hsqL lhs[u] (List.getElem_mem huL)
  have hrowR : rhs[u].length = adj.length + 2 := hlenR ▸ hsqR rhs[u] (List.getElem_mem huR)
  refine List.ext_getElem (hrowL.trans hrowR.symm) fun w hwL hwR => ?_
  have hw : w < adj.length + 2 := hrowL ▸ hwL
  have heL : lhs[u][w] = entry lhs u w := by
    unfold entry
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem huL, Option.getD_some,
      List.getElem?_eq_getElem hwL, Option.getD_some]
  have heR : rhs[u][w] = entry rhs u w := by
    unfold entry
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem huR, Option.getD_some,
      List.getElem?_eq_getElem hwR, Option.getD_some]
  rw [heL, heR]
  dsimp only [lhs, rhs, Algorithm.compactAssignmentNetwork, cmpCap, assignCap, cmpNonterm]
  rw [entry_matrixOfArcs _ hu hw, entry_matrixOfArcs _ hu hw]
  simp only [List.map_append, List.sum_append]
  have hmid : (assignPairs ((List.range adj.length).filter (· ∉ ts)) ts
        (Algorithm.isCompactConnected adj ts)).map (fun vt => (vt.1, vt.2, 1)) =
      ((List.range adj.length).filter (· ∉ ts)).flatMap fun v =>
        (ts.filter fun t => Algorithm.isCompactConnected adj ts v t).map fun t => (v, t, 1) := by
    unfold assignPairs
    rw [List.map_flatMap]
    congr 1
    funext v
    rw [List.map_map]
    rfl
  rw [hmid]
  omega

/-- A valid instance yields a valid assignment network on its normalized adjacency list. -/
private theorem isValidAssignNetwork_of_instance {I : Instance} (hval : I.IsValid) :
    IsValidAssignNetwork (cmpAdj I).length (cmpNonterm (cmpAdj I) I.terminals)
      I.terminals I.capacities where
  nt_nodup := List.nodup_range.filter _
  ts_nodup := hval.terminals_nodup
  disj _ hx hxt := (decide_eq_true_iff.mp (List.mem_filter.mp hx).right) hxt
  nt_lt _ hx := List.mem_range.mp (List.mem_filter.mp hx).left
  ts_lt t ht := (normalize_length I.adj I.terminals).symm ▸ hval.terminals_lt t ht
  cs_length := hval.capacities_length

/-- Embed a vertex `v : Fin I.n` into the node set of
`cmpCap (cmpAdj I) I.terminals I.capacities`. -/
private def embedCmp {I : Instance} (v : Fin I.n) :
    Fin (cmpCap (cmpAdj I) I.terminals I.capacities).length :=
  ⟨v.1, by
    have hv : v.1 < I.adj.length := v.2
    rw [cmpCap, length_assignCap, normalize_length]
    omega⟩

private theorem sum_nonterm_eq {I : Instance}
    (g : Fin (cmpCap (cmpAdj I) I.terminals I.capacities).length → ℕ) :
    ∑ v ∈ Finset.univ.filter (· ∉ I.terminalSet), g (embedCmp v) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin (cmpCap (cmpAdj I) I.terminals I.capacities).length =>
        u.1 ∈ cmpNonterm (cmpAdj I) I.terminals), g u := by
  have hlen : (cmpAdj I).length = I.n := normalize_length I.adj I.terminals
  refine Finset.sum_bij (fun v _ => embedCmp v) ?_ ?_ ?_ ?_
  · intro v hv
    have hvnot : (v : ℕ) ∉ I.terminals := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Instance.terminalSet,
        mem_terminalSetOf] using hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      List.mem_filter.mpr ⟨List.mem_range.mpr (hlen.symm ▸ v.2), decide_eq_true hvnot⟩⟩
  · intro a _ b _ hab
    exact Fin.ext (by simpa only [embedCmp] using congrArg Fin.val hab)
  · intro u hu
    have hmem := List.mem_filter.mp (Finset.mem_filter.mp hu).2
    refine ⟨⟨u.1, hlen ▸ List.mem_range.mp hmem.left⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Instance.terminalSet,
      mem_terminalSetOf]
    exact decide_eq_true_iff.mp hmem.right
  · intro _ _
    rfl

private theorem sum_term_eq {I : Instance} (hval : I.IsValid)
    (g : Fin (cmpCap (cmpAdj I) I.terminals I.capacities).length → ℕ) :
    ∑ t ∈ I.terminalSet, g (embedCmp t) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin (cmpCap (cmpAdj I) I.terminals I.capacities).length =>
        u.1 ∈ I.terminals), g u := by
  refine Finset.sum_bij (fun t _ => embedCmp t) ?_ ?_ ?_ ?_
  · intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_terminalSetOf (n := I.n)).mp ht⟩
  · intro a _ b _ hab
    exact Fin.ext (by simpa only [embedCmp] using congrArg Fin.val hab)
  · intro u hu
    have huts : u.1 ∈ I.terminals := (Finset.mem_filter.mp hu).2
    exact ⟨⟨u.1, hval.terminals_lt u.1 huts⟩, mem_terminalSetOf.mpr huts, Fin.ext rfl⟩
  · intro _ _
    rfl

/-- Number of non-terminals equals `(cmpAdj I).length - I.terminals.length`. -/
private theorem length_cmpNonterm {I : Instance} (hval : I.IsValid) :
    (cmpNonterm (cmpAdj I) I.terminals).length = (cmpAdj I).length - I.terminals.length := by
  have hvNet := isValidAssignNetwork_of_instance hval
  have hlen : (cmpAdj I).length = I.n := normalize_length I.adj I.terminals
  have hcard1 : (Finset.univ.filter (· ∉ I.terminalSet)).card =
      (cmpNonterm (cmpAdj I) I.terminals).length := by
    have h1 : (Finset.univ.filter (· ∉ I.terminalSet)).card =
        ∑ _v ∈ Finset.univ.filter (· ∉ I.terminalSet), 1 := by
      simp only [Finset.sum_const, smul_eq_mul, Nat.mul_one]
    rw [h1, sum_nonterm_eq (fun _ => 1),
      sum_filter_fin_eq_list_map_sum (m := (cmpCap (cmpAdj I) I.terminals I.capacities).length)
        hvNet.nt_nodup
        (fun x hx => by rw [cmpCap, length_assignCap]; have := hvNet.nt_lt x hx; omega)
        (fun _ => 1),
      List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_one]
  have hcard2 : (Finset.univ.filter (· ∉ I.terminalSet)).card =
      I.n - I.terminals.length := by
    have hsdiff : Finset.univ.filter (· ∉ I.terminalSet) = Finset.univ \ I.terminalSet := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    rw [hsdiff, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Instance.terminalSet,
      card_terminalSetOf hval.terminals_nodup hval.terminals_lt]
  omega

/-- Equivalence between `Algorithm.isCompactConnected (cmpAdj I) I.terminals v t = true` and
`IsCompactConnected I.graph I.terminalSet t v`. -/
private theorem cmpPred_iff_isCompactConnected {I : Instance} (hval : I.IsValid)
    {v t : Fin I.n} (hv : v ∉ I.terminalSet) (ht : t ∈ I.terminalSet) :
    Algorithm.isCompactConnected (cmpAdj I) I.terminals v.1 t.1 = true ↔
      IsCompactConnected I.graph I.terminalSet t v := by
  have hlen : (cmpAdj I).length = I.n := normalize_length I.adj I.terminals
  let v' : Fin (cmpAdj I).length := v.cast hlen.symm
  let t' : Fin (cmpAdj I).length := t.cast hlen.symm
  have hv' : v' ∉ terminalSetOf (cmpAdj I).length I.terminals := by
    simpa only [v', Fin.val_cast, Instance.terminalSet, mem_terminalSetOf] using hv
  have ht' : t' ∈ terminalSetOf (cmpAdj I).length I.terminals := by
    simpa only [t', Fin.val_cast, Instance.terminalSet, mem_terminalSetOf] using ht
  have hts_lt' : ∀ u ∈ I.terminals, u < (cmpAdj I).length := fun u hu =>
    hlen.symm ▸ hval.terminals_lt u hu
  have h1 := isCompactConnected_iff (isNormalized_normalize I.adj I.terminals)
    hval.terminals_nodup hts_lt' v' t' hv' ht'
  have h2 := isCompactConnected_graphOf_normalize_iff I.adj I.terminals ht' v'
  exact h1.trans h2

end BipartiteNetwork

section WitnessFlowEquivalence

/-- Arc flow function induced by a compact-connectivity witness `σ`. -/
private def cmpFlowFun (I : Instance) (σ : Fin I.n → Fin I.n) (u v : ℕ) : ℕ :=
  if u = (cmpAdj I).length ∧ v ∈ cmpNonterm (cmpAdj I) I.terminals then 1
  else if h : u ∈ cmpNonterm (cmpAdj I) I.terminals ∧ v ∈ I.terminals then
    if (σ ⟨u, Nat.lt_of_lt_of_eq (List.mem_range.mp (List.mem_filter.mp h.left).left)
        (normalize_length I.adj I.terminals)⟩ : ℕ) = v then 1 else 0
  else if u ∈ I.terminals ∧ v = (cmpAdj I).length + 1 then
    I.capacities.getD (I.terminals.idxOf u) 0
  else 0

private theorem cmpFlowFun_conserve_nt {I : Instance} (hval : I.IsValid)
    {σ : Fin I.n → Fin I.n} (hσ : IsCompactWitness I.graph I.terminalSet I.capacity σ)
    {v : Fin (cmpCap (cmpAdj I) I.terminals I.capacities).length}
    (hvnt : v.1 ∈ cmpNonterm (cmpAdj I) I.terminals) :
    ∑ u : Fin (cmpCap (cmpAdj I) I.terminals I.capacities).length, cmpFlowFun I σ u.1 v.1 =
      ∑ w : Fin (cmpCap (cmpAdj I) I.terminals I.capacities).length, cmpFlowFun I σ v.1 w.1 := by
  have hvNet := isValidAssignNetwork_of_instance hval
  have hlen : (cmpAdj I).length = I.n := normalize_length I.adj I.terminals
  have hvlt : v.1 < (cmpAdj I).length := hvNet.nt_lt v.1 hvnt
  have hvnot : v.1 ∉ I.terminals := hvNet.disj hvnt
  have hin : ∑ u : Fin (cmpCap (cmpAdj I) I.terminals I.capacities).length,
      cmpFlowFun I σ u.1 v.1 = 1 := by
    rw [Finset.sum_eq_single srcNode]
    · unfold cmpFlowFun
      exact ite_eq_left ⟨rfl, hvnt⟩
    · intro u _ hus
      have hune : u.1 ≠ (cmpAdj I).length := fun h => hus (Fin.ext h)
      unfold cmpFlowFun
      split_ifs with h1 h2 h3 h4
      · exact absurd h1.left hune
      · exact absurd h2.right hvnot
      · exact absurd h2.right hvnot
      · omega
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  let vFin : Fin I.n := ⟨v.1, hlen ▸ hvlt⟩
  have hvFin_not : vFin ∉ I.terminalSet := by
    simpa only [Instance.terminalSet, mem_terminalSetOf, vFin] using hvnot
  have hσ_mem : σ vFin ∈ I.terminalSet := hσ.mem_terminals vFin hvFin_not
  have hσ_ts : (σ vFin : ℕ) ∈ I.terminals := mem_terminalSetOf.mp hσ_mem
  have hout : ∑ w : Fin (cmpCap (cmpAdj I) I.terminals I.capacities).length,
      cmpFlowFun I σ v.1 w.1 = 1 := by
    rw [Finset.sum_eq_single (embedCmp (σ vFin))]
    · unfold cmpFlowFun
      split_ifs with h1 h2 h3 h4
      · omega
      · rfl
      · exact absurd rfl h3
      · exact absurd ⟨hvnt, hσ_ts⟩ h2
      · exact absurd ⟨hvnt, hσ_ts⟩ h2
    · intro w _ hwne
      have hvalne : (σ vFin : ℕ) ≠ w.1 := fun h => hwne (Fin.ext h.symm)
      unfold cmpFlowFun
      rw [ite_eq_right (fun h => by omega)]
      by_cases h2 : v.1 ∈ cmpNonterm (cmpAdj I) I.terminals ∧ w.1 ∈ I.terminals
      · rw [dite_eq_left h2, ite_eq_right hvalne]
      · rw [dite_eq_right h2, ite_eq_right (fun h => hvnot h.left)]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hin, hout]

/-- Total outflow of `cmpFlowFun` from a terminal node `t` equals `I.capacity t`. -/
private theorem cmpFlowFun_sum_out_ts {I : Instance} (hval : I.IsValid)
    (σ : Fin I.n → Fin I.n)
    {t : Fin (cmpCap (cmpAdj I) I.terminals I.capacities).length} (htts : t.1 ∈ I.terminals) :
    ∑ w : Fin (cmpCap (cmpAdj I) I.terminals I.capacities).length, cmpFlowFun I σ t.1 w.1 =
      I.capacity ⟨t.1, hval.terminals_lt t.1 htts⟩ := by
  have hvNet := isValidAssignNetwork_of_instance hval
  have htlt : t.1 < (cmpAdj I).length := hvNet.ts_lt t.1 htts
  have htnot : t.1 ∉ cmpNonterm (cmpAdj I) I.terminals := fun h => hvNet.disj h htts
  rw [Finset.sum_eq_single sinkNode]
  · unfold cmpFlowFun
    split_ifs with h1 h2 h3 h4
    · omega
    · exact absurd h2.left htnot
    · exact absurd h2.left htnot
    · rfl
    · exact absurd ⟨htts, rfl⟩ h4
  · intro w _ hwt
    have hwne : w.1 ≠ (cmpAdj I).length + 1 := fun h => hwt (Fin.ext h)
    unfold cmpFlowFun
    split_ifs with h1 h2 h3 h4
    · omega
    · exact absurd h2.left htnot
    · exact absurd h2.left htnot
    · exact absurd h4.right hwne
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Total inflow of `cmpFlowFun` into a terminal node `t` equals `|(assignedTo T σ t)|`. -/
private theorem cmpFlowFun_sum_in_ts {I : Instance} (hval : I.IsValid)
    (σ : Fin I.n → Fin I.n)
    {t : Fin (cmpCap (cmpAdj I) I.terminals I.capacities).length} (htts : t.1 ∈ I.terminals) :
    ∑ u : Fin (cmpCap (cmpAdj I) I.terminals I.capacities).length, cmpFlowFun I σ u.1 t.1 =
      (assignedTo I.terminalSet σ ⟨t.1, hval.terminals_lt t.1 htts⟩).card := by
  have hvNet := isValidAssignNetwork_of_instance hval
  have hlen : (cmpAdj I).length = I.n := normalize_length I.adj I.terminals
  have htlt : t.1 < (cmpAdj I).length := hvNet.ts_lt t.1 htts
  have htnot : t.1 ∉ cmpNonterm (cmpAdj I) I.terminals := fun h => hvNet.disj h htts
  let tFin : Fin I.n := ⟨t.1, hval.terminals_lt t.1 htts⟩
  have hsub : ∑ u : Fin (cmpCap (cmpAdj I) I.terminals I.capacities).length,
        cmpFlowFun I σ u.1 t.1 =
      ∑ u ∈ Finset.univ.filter (fun u : Fin (cmpCap (cmpAdj I) I.terminals I.capacities).length =>
        u.1 ∈ cmpNonterm (cmpAdj I) I.terminals), cmpFlowFun I σ u.1 t.1 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
    have hunot : u.1 ∉ cmpNonterm (cmpAdj I) I.terminals := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hu
    unfold cmpFlowFun
    split_ifs with h1 h2 h3 h4
    · exact absurd h1.right htnot
    · exact absurd h2.left hunot
    · exact absurd h2.left hunot
    · omega
    · rfl
  rw [hsub, ← sum_nonterm_eq]
  have hcongr : ∑ v ∈ Finset.univ.filter (· ∉ I.terminalSet),
      cmpFlowFun I σ (embedCmp v).1 t.1 =
      ∑ v ∈ Finset.univ.filter (· ∉ I.terminalSet), if σ v = tFin then 1 else 0 := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvnt : (embedCmp v).1 ∈ cmpNonterm (cmpAdj I) I.terminals :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (hlen.symm ▸ v.2), decide_eq_true (by
        simpa only [embedCmp, Finset.mem_filter, Finset.mem_univ, true_and, Instance.terminalSet,
          mem_terminalSetOf] using hv)⟩
    unfold cmpFlowFun
    rw [ite_eq_right (fun h => htnot h.right), dite_eq_left ⟨hvnt, htts⟩]
    by_cases hEq : σ v = tFin
    · have hvalEq : (σ ⟨(embedCmp v).1, Nat.lt_of_lt_of_eq
          (List.mem_range.mp (List.mem_filter.mp hvnt).left)
          (normalize_length I.adj I.terminals)⟩ : ℕ) = t.1 := congrArg Fin.val hEq
      rw [ite_eq_left hvalEq, ite_eq_left hEq]
    · have hvalNe : (σ ⟨(embedCmp v).1, Nat.lt_of_lt_of_eq
          (List.mem_range.mp (List.mem_filter.mp hvnt).left)
          (normalize_length I.adj I.terminals)⟩ : ℕ) ≠ t.1 := fun h => hEq (Fin.ext h)
      rw [ite_eq_right hvalNe, ite_eq_right hEq]
  rw [hcongr, Finset.sum_boole, Nat.cast_id]
  congr 1; ext v
  simp only [assignedTo, Finset.mem_filter, Finset.mem_univ, true_and, tFin]

/-- Flow conservation of `cmpFlowFun` at every terminal node `t`. -/
private theorem cmpFlowFun_conserve_ts {I : Instance} (hval : I.IsValid)
    {σ : Fin I.n → Fin I.n} (hσ : IsCompactWitness I.graph I.terminalSet I.capacity σ)
    {t : Fin (cmpCap (cmpAdj I) I.terminals I.capacities).length} (htts : t.1 ∈ I.terminals) :
    ∑ u : Fin (cmpCap (cmpAdj I) I.terminals I.capacities).length, cmpFlowFun I σ u.1 t.1 =
      ∑ w : Fin (cmpCap (cmpAdj I) I.terminals I.capacities).length, cmpFlowFun I σ t.1 w.1 := by
  rw [cmpFlowFun_sum_in_ts hval σ htts, cmpFlowFun_sum_out_ts hval σ htts]
  exact hσ.card_assignedTo _ (mem_terminalSetOf.mpr htts)

/-- A compact-connectivity witness `σ` induces a feasible flow of value `n - k` in the bipartite
assignment network (Lemma A.12, paragraph 6). -/
private def flowOfCompactWitness {I : Instance} (hval : I.IsValid)
    {σ : Fin I.n → Fin I.n} (hσ : IsCompactWitness I.graph I.terminalSet I.capacity σ) :
    (network (cmpCap (cmpAdj I) I.terminals I.capacities) srcNode sinkNode).Flow where
  toFun u v := cmpFlowFun I σ u.1 v.1
  le_cap u v := by
    have hvNet := isValidAssignNetwork_of_instance hval
    have hlen : (cmpCap (cmpAdj I) I.terminals I.capacities).length = (cmpAdj I).length + 2 :=
      length_assignCap
    have hnormLen : (cmpAdj I).length = I.n := normalize_length I.adj I.terminals
    dsimp only [network]
    unfold cmpFlowFun
    split_ifs with h1 h2 h3 h4
    · rw [h1.left, entry_assignCap_source hvNet (hlen ▸ v.2), ite_eq_left h1.right]
    · rw [entry_assignCap_mid hvNet h2.left h2.right]
      let uFin : Fin I.n := ⟨u.1, hnormLen ▸ List.mem_range.mp (List.mem_filter.mp h2.left).left⟩
      let vFin : Fin I.n := ⟨v.1, hval.terminals_lt v.1 h2.right⟩
      have hu_not : uFin ∉ I.terminalSet := by
        simpa only [Instance.terminalSet, mem_terminalSetOf, uFin] using
          (decide_eq_true_iff.mp (List.mem_filter.mp h2.left).right)
      have hv_mem : vFin ∈ I.terminalSet := mem_terminalSetOf.mpr h2.right
      have hσ_eq : σ uFin = vFin := Fin.ext h3
      have hpred : Algorithm.isCompactConnected (cmpAdj I) I.terminals u.1 v.1 = true :=
        (cmpPred_iff_isCompactConnected hval hu_not hv_mem).mpr
          (hσ_eq ▸ hσ.isCompactConnected uFin hu_not)
      rw [ite_eq_left hpred]
    · exact Nat.zero_le _
    · rw [h4.right, entry_assignCap_sink hvNet (hlen ▸ u.2), ite_eq_left h4.left]
    · exact Nat.zero_le _
  conserve v hvs hvt := by
    have hlen : (cmpCap (cmpAdj I) I.terminals I.capacities).length = (cmpAdj I).length + 2 :=
      length_assignCap
    have hvlt : v.1 < (cmpAdj I).length := by
      have h1 : v.1 ≠ (cmpAdj I).length := fun h => hvs (Fin.ext h)
      have h2 : v.1 ≠ (cmpAdj I).length + 1 := fun h => hvt (Fin.ext h)
      omega
    by_cases hvts : v.1 ∈ I.terminals
    · exact cmpFlowFun_conserve_ts hval hσ hvts
    · have hvnt : v.1 ∈ cmpNonterm (cmpAdj I) I.terminals :=
        List.mem_filter.mpr ⟨List.mem_range.mpr hvlt, decide_eq_true hvts⟩
      exact cmpFlowFun_conserve_nt hval hσ hvnt

private theorem value_flowOfCompactWitness {I : Instance} (hval : I.IsValid)
    {σ : Fin I.n → Fin I.n} (hσ : IsCompactWitness I.graph I.terminalSet I.capacity σ) :
    (flowOfCompactWitness hval hσ).value = (((cmpAdj I).length - I.terminals.length : ℕ) : ℤ) := by
  have hvNet := isValidAssignNetwork_of_instance hval
  have hlen : (cmpCap (cmpAdj I) I.terminals I.capacities).length = (cmpAdj I).length + 2 :=
    length_assignCap
  rw [flow_value_eq_sum_nt hvNet]
  have h1 : ∑ v ∈ Finset.univ.filter
        (fun u : Fin (cmpCap (cmpAdj I) I.terminals I.capacities).length =>
          u.1 ∈ cmpNonterm (cmpAdj I) I.terminals),
        flowOfCompactWitness hval hσ srcNode v =
      ∑ _v ∈ Finset.univ.filter
        (fun u : Fin (cmpCap (cmpAdj I) I.terminals I.capacities).length =>
          u.1 ∈ cmpNonterm (cmpAdj I) I.terminals), 1 := by
    refine Finset.sum_congr rfl fun v hv => ?_
    dsimp only [flowOfCompactWitness, cmpFlowFun]
    exact ite_eq_left ⟨rfl, (Finset.mem_filter.mp hv).2⟩
  rw [h1, sum_filter_fin_eq_list_map_sum
      (m := (cmpCap (cmpAdj I) I.terminals I.capacities).length) hvNet.nt_nodup
      (fun x hx => by have := hvNet.nt_lt x hx; omega) (fun _ => 1),
    List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_one, length_cmpNonterm hval]

/-- If a sum of natural numbers over a finset equals `1`, a unique element takes value `1`. -/
private theorem exists_unique_of_sum_eq_one {α : Type*} {S : Finset α} {g : α → ℕ}
    (hsum : ∑ x ∈ S, g x = 1) :
    ∃ a ∈ S, g a = 1 ∧ ∀ x ∈ S, 0 < g x → x = a := by
  classical
  have hex : ∃ a ∈ S, 0 < g a := by
    by_contra hno
    push Not at hno
    have hz : ∑ x ∈ S, g x = 0 :=
      Finset.sum_eq_zero fun x hx => Nat.eq_zero_of_le_zero (hno x hx)
    omega
  obtain ⟨a, ha, hpos⟩ := hex
  have hsplit := Finset.add_sum_erase S g ha
  have hga : g a = 1 := by omega
  have hrest : ∑ x ∈ S.erase a, g x = 0 := by omega
  refine ⟨a, ha, hga, fun x hx hxpos => ?_⟩
  by_contra hne
  have hle : g x ≤ ∑ y ∈ S.erase a, g y :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne, hx⟩)
  omega

/-- In an integral flow of value `n - k`, every non-terminal `v` sends 1 unit of flow to a unique
terminal `t₀ ∈ I.terminalSet`. -/
private theorem flow_unique_target_of_nt {I : Instance} (hval : I.IsValid)
    (f : (network (cmpCap (cmpAdj I) I.terminals I.capacities) srcNode sinkNode).Flow)
    (hf_val : f.value = (((cmpAdj I).length - I.terminals.length : ℕ) : ℤ))
    {v : Fin I.n} (hv : v ∉ I.terminalSet) :
    ∃ t₀ ∈ I.terminalSet, f (embedCmp v) (embedCmp t₀) = 1 ∧
      ∀ t ∈ I.terminalSet, 0 < f (embedCmp v) (embedCmp t) → t = t₀ := by
  have hvNet := isValidAssignNetwork_of_instance hval
  have hnormLen : (cmpAdj I).length = I.n := normalize_length I.adj I.terminals
  have hW : ((cmpNonterm (cmpAdj I) I.terminals).map fun _ => 1).sum =
      (cmpAdj I).length - I.terminals.length := by
    rw [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_one, length_cmpNonterm hval]
  have hvnt : (embedCmp v).1 ∈ cmpNonterm (cmpAdj I) I.terminals :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (hnormLen.symm ▸ v.2), decide_eq_true (by
      simpa only [embedCmp, Instance.terminalSet, mem_terminalSetOf] using hv)⟩
  have hsrc : f srcNode (embedCmp v) = 1 :=
    source_saturated_of_value_ge hvNet f (by omega) hvnt
  have hsum_one : ∑ t ∈ I.terminalSet, f (embedCmp v) (embedCmp t) = 1 := by
    rw [sum_term_eq hval (fun u => f (embedCmp v) u), sum_mid_out_eq_source hvNet f hvnt, hsrc]
  exact exists_unique_of_sum_eq_one hsum_one

/-- Positive flow on the bipartite arc `(v, t)` certifies `IsCompactConnected` between `t` and
`v`. -/
private theorem isCompactConnected_of_flow_eq_one {I : Instance} (hval : I.IsValid)
    (f : (network (cmpCap (cmpAdj I) I.terminals I.capacities) srcNode sinkNode).Flow)
    {v t : Fin I.n} (hv : v ∉ I.terminalSet) (ht : t ∈ I.terminalSet)
    (hf1 : f (embedCmp v) (embedCmp t) = 1) :
    IsCompactConnected I.graph I.terminalSet t v := by
  have hvNet := isValidAssignNetwork_of_instance hval
  have hnormLen : (cmpAdj I).length = I.n := normalize_length I.adj I.terminals
  have hvnt : (embedCmp v).1 ∈ cmpNonterm (cmpAdj I) I.terminals :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (hnormLen.symm ▸ v.2), decide_eq_true (by
      simpa only [embedCmp, Instance.terminalSet, mem_terminalSetOf] using hv)⟩
  have htts : (embedCmp t).1 ∈ I.terminals := by
    simpa only [embedCmp, Instance.terminalSet, mem_terminalSetOf] using ht
  have hcap : f (embedCmp v) (embedCmp t) ≤
      entry (cmpCap (cmpAdj I) I.terminals I.capacities) (embedCmp v).1 (embedCmp t).1 :=
    f.le_cap _ _
  rw [entry_assignCap_mid hvNet hvnt htts, hf1] at hcap
  have hpred : Algorithm.isCompactConnected (cmpAdj I) I.terminals v.1 t.1 = true := by
    by_contra hne
    have hne' : ¬ Algorithm.isCompactConnected (cmpAdj I) I.terminals
        (embedCmp v).1 (embedCmp t).1 = true := hne
    rw [ite_eq_right hne'] at hcap
    omega
  exact (cmpPred_iff_isCompactConnected hval hv ht).mp hpred

/-- An integral flow of value `n - k` in the bipartite assignment network extracts a witness
assignment `σ` of Lemma A.8 (Lemma A.12, paragraph 6). -/
private theorem exists_compactWitness_of_flow {I : Instance} (hval : I.IsValid)
    (hcs : I.capacities.sum = (cmpAdj I).length - I.terminals.length)
    (f : (network (cmpCap (cmpAdj I) I.terminals I.capacities) srcNode sinkNode).Flow)
    (hf_val : f.value = (((cmpAdj I).length - I.terminals.length : ℕ) : ℤ)) :
    ∃ σ : Fin I.n → Fin I.n, IsCompactWitness I.graph I.terminalSet I.capacity σ := by
  have hvNet := isValidAssignNetwork_of_instance hval
  have huniq := fun v hv => flow_unique_target_of_nt hval f hf_val (v := v) hv
  let σ : Fin I.n → Fin I.n := fun v =>
    if hv : v ∉ I.terminalSet then Classical.choose (huniq v hv) else v
  have hσ_spec : ∀ v (hv : v ∉ I.terminalSet),
      σ v ∈ I.terminalSet ∧ f (embedCmp v) (embedCmp (σ v)) = 1 ∧
        ∀ t ∈ I.terminalSet, f (embedCmp v) (embedCmp t) = if σ v = t then 1 else 0 := by
    intro v hv
    obtain ⟨ht₀, hf1, honly⟩ := Classical.choose_spec (huniq v hv)
    have hσv : σ v = Classical.choose (huniq v hv) := dite_eq_left hv
    refine ⟨hσv ▸ ht₀, hσv ▸ hf1, fun t ht => ?_⟩
    rw [hσv]
    by_cases hEq : Classical.choose (huniq v hv) = t
    · rw [ite_eq_left hEq, ← hEq, hf1]
    · rw [ite_eq_right hEq]
      by_contra hnz
      exact hEq (honly t ht (Nat.pos_of_ne_zero hnz)).symm
  refine ⟨σ, fun v hv => (hσ_spec v hv).left, fun v hv => ?_, fun t ht => ?_⟩
  · obtain ⟨ht_mem, hf1, _⟩ := hσ_spec v hv
    exact isCompactConnected_of_flow_eq_one hval f hv ht_mem hf1
  · have htts : (embedCmp t).1 ∈ I.terminals := by
      simpa only [embedCmp, Instance.terminalSet, mem_terminalSetOf] using ht
    have hsink : f (embedCmp t) sinkNode = I.capacity t :=
      sink_saturated_of_value_ge hvNet f (by omega) htts
    have hcard : (assignedTo I.terminalSet σ t).card =
        ∑ v ∈ Finset.univ.filter (· ∉ I.terminalSet), f (embedCmp v) (embedCmp t) := by
      have hboole : ∑ v ∈ Finset.univ.filter (· ∉ I.terminalSet), f (embedCmp v) (embedCmp t) =
          ∑ v ∈ Finset.univ.filter (· ∉ I.terminalSet), if σ v = t then 1 else 0 :=
        Finset.sum_congr rfl fun v hv => by
          obtain ⟨_, _, hval_t⟩ := hσ_spec v (Finset.mem_filter.mp hv).right
          exact hval_t t ht
      rw [hboole, Finset.sum_boole, Nat.cast_id]
      congr 1; ext v
      simp only [assignedTo, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hcard, sum_nonterm_eq (fun u => f u (embedCmp t)), sum_mid_in_eq_sink hvNet f htts, hsink]

end WitnessFlowEquivalence

section MainTheorems

/-- **Lemma A.12** (Appendix A, Recognizing compact connectivity):
`Algorithm.compactConnectivityTest` runs in polynomial time and returns `true` on a well-formed
instance `I` if and only if `I.graph` satisfies the compact connectivity condition with respect to
`I.terminalSet` and `I.capacity`. -/
theorem lemma_A_12 :
    ComputableInPolyTime Algorithm.compactConnectivityTest encInstance encBool ∧
      ∀ I : Instance, I.IsValid →
        (Algorithm.compactConnectivityTest I = true ↔
          SatisfiesCompactConnectivityCondition I.graph I.terminalSet I.capacity) := by
  refine ⟨Compact.computableInPolyTime_compactConnectivityTest, fun I hval => ?_⟩
  have hnormLen : (cmpAdj I).length = I.n := normalize_length I.adj I.terminals
  have hcap_sum : ∑ t ∈ I.terminalSet, I.capacity t = I.capacities.sum :=
    sum_capacityOf hval.terminals_nodup hval.terminals_lt hval.capacities_length
  have hcard_eq : Fintype.card (Fin I.n) - I.terminalSet.card =
      (cmpAdj I).length - I.terminals.length := by
    rw [Fintype.card_fin, Instance.terminalSet,
      card_terminalSetOf hval.terminals_nodup hval.terminals_lt, hnormLen]
  have hvNet := isValidAssignNetwork_of_instance hval
  obtain ⟨f, hf_max, hf_res⟩ := exists_isMaxFlow_maxFlowResidual (s := srcNode) (t := sinkNode)
    (cap := cmpCap (cmpAdj I) I.terminals I.capacities) isSquare_assignCap srcNode_ne_sinkNode
  have hmfv : (maxFlowValue (cmpCap (cmpAdj I) I.terminals I.capacities)
      (cmpAdj I).length ((cmpAdj I).length + 1) : ℤ) = f.value :=
    maxFlowValue_eq_value_of_residual f hf_res fun u =>
      entry_assignCap_in_source_eq_zero hvNet (length_assignCap ▸ u.2)
  have hf_le : f.value ≤ (((cmpAdj I).length - I.terminals.length : ℕ) : ℤ) := by
    have h1 := flow_value_le_totalWeight hvNet f
    rw [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_one, length_cmpNonterm hval] at h1
    exact h1
  unfold Algorithm.compactConnectivityTest
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq, compactAssignmentNetwork_eq_assignCap]
  constructor
  · rintro ⟨hcs, hflow⟩
    have hc : ∑ t ∈ I.terminalSet, I.capacity t = Fintype.card (Fin I.n) - I.terminalSet.card := by
      rw [hcap_sum, hcard_eq, hcs]
    have hf_eq : f.value = (((cmpAdj I).length - I.terminals.length : ℕ) : ℤ) := by
      rw [← hmfv, hflow]
    exact (lemma_A_8 I.graph I.terminalSet I.capacity hc).mpr
      (exists_compactWitness_of_flow hval hcs f hf_eq)
  · intro hcomp
    have hcs : I.capacities.sum = (cmpAdj I).length - I.terminals.length := by
      rw [← hcap_sum, ← hcard_eq]
      exact hcomp.left
    obtain ⟨σ, hσ⟩ := (lemma_A_8 I.graph I.terminalSet I.capacity hcomp.left).mp hcomp
    have hf_ge : (((cmpAdj I).length - I.terminals.length : ℕ) : ℤ) ≤ f.value :=
      value_flowOfCompactWitness hval hσ ▸ hf_max (flowOfCompactWitness hval hσ)
    have hfeq : (maxFlowValue (cmpCap (cmpAdj I) I.terminals I.capacities)
        (cmpAdj I).length ((cmpAdj I).length + 1) : ℤ) =
        (((cmpAdj I).length - I.terminals.length : ℕ) : ℤ) := by omega
    exact ⟨hcs, Int.ofNat.inj hfeq⟩

/-- **Corollary A.15** (Appendix A): every well-formed instance satisfying the compact connectivity
condition also satisfies the Flow-Essential Assignment Condition, and `Algorithm.glSolve` partitions
it in polynomial time into connected parts `V_1, …, V_k` with `|V_i| = c_i + 1`. -/
theorem corollary_A_15 :
    ComputableInPolyTime Algorithm.glSolve encInstance (encList encNat) ∧
      ∀ I : Instance, I.IsValid →
        SatisfiesCompactConnectivityCondition I.graph I.terminalSet I.capacity →
          SatisfiesFlowEssentialAssignmentCondition I.graph I.terminalSet I.capacity ∧
            ∃ part : Fin I.n → Fin I.n, describesPartition (Algorithm.glSolve I) part ∧
              IsGLPartition I.graph I.terminalSet I.capacity part := by
  refine ⟨theorem_2.left, fun I hval hcomp => ?_⟩
  have hfea : SatisfiesFlowEssentialAssignmentCondition I.graph I.terminalSet I.capacity :=
    lemma_A_14 I.graph I.terminalSet I.capacity hcomp
  have hsum : I.capacities.sum = (Finset.univ \ I.terminalSet).card := by
    rw [← sum_capacityOf hval.terminals_nodup hval.terminals_lt hval.capacities_length,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    exact hcomp.left
  exact ⟨hfea, theorem_2.right I hval hfea hsum⟩

end MainTheorems

section NonVacuity

/-- Non-vacuity witness showing that a non-degenerate 3-vertex instance (`0 → 1`, `0 → 2`,
terminals `1, 2`, capacities `[1, 0]`) satisfies both `I.IsValid` and
`SatisfiesCompactConnectivityCondition`, and `Algorithm.compactConnectivityTest I = true`. -/
example :
    let I : Instance := { adj := [[1, 2], [], []], terminals := [1, 2], capacities := [1, 0] }
    I.IsValid ∧ SatisfiesCompactConnectivityCondition I.graph I.terminalSet I.capacity ∧
      Algorithm.compactConnectivityTest I = true := by
  let I : Instance := { adj := [[1, 2], [], []], terminals := [1, 2], capacities := [1, 0] }
  have hval : I.IsValid := by
    refine ⟨?_, by decide, by decide, rfl⟩
    decide
  have hcomp : SatisfiesCompactConnectivityCondition I.graph I.terminalSet I.capacity := by
    have hc : ∑ t ∈ I.terminalSet, I.capacity t = Fintype.card (Fin I.n) - I.terminalSet.card := by
      decide
    refine (lemma_A_8 I.graph I.terminalSet I.capacity hc).mpr ⟨fun _ => ⟨1, by decide⟩, ?_, ?_, ?_⟩
    · intro _ _; decide
    · intro v hv
      have hv0 : v = ⟨0, by decide⟩ := by
        fin_cases v
        · rfl
        · exact absurd (by decide) hv
        · exact absurd (by decide) hv
      have hadj : I.graph.Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := List.mem_cons_self
      exact ⟨hv, Or.inl (hv0 ▸ hadj)⟩
    · intro t ht
      fin_cases t
      · exact absurd ht (by decide)
      · decide
      · decide
  exact ⟨hval, hcomp, (lemma_A_12.right I hval).mpr hcomp⟩

end NonVacuity

end Papers.arxiv_2608_30945

end
