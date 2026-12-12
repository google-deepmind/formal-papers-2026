/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Algorithm.GLPartition
public import Papers.arxiv_2608_30945.Bridge.Normalize
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Papers.arxiv_2608_30945.Assign.Network
import Papers.arxiv_2608_30945.Bridge.Output
import Papers.arxiv_2608_30945.Cuts.Basic
import Papers.arxiv_2608_30945.Flow.EdmondsKarp
import Papers.arxiv_2608_30945.Flow.EssentialSpec

/-!
# Correctness of `findAssignment` (Proof of Theorem 2)

Proves that `Algorithm.findAssignment` (in `Papers.arxiv_2608_30945.Algorithm.GLPartition`) returns
a valid flow-essential assignment whenever the Flow-Essential Assignment Condition holds (proof of
Theorem 2 in Section 4).

Following the paper's proof of Theorem 2, `findAssignment` builds the bipartite flow network between
`V \ T` (capacity `1` from the source) and `T` (capacity `c_t` to the sink), joining each
non-terminal `v` to its essential terminals (in the normalized graph) with unit-capacity arcs. Any
witnessing assignment induces a flow of value `|V \ T| = ∑_{t ∈ T} c_t`, so a maximum flow saturates
all source and sink arcs and assigns each non-terminal `v` to the unique essential terminal
receiving its unit of flow.

## Main results

* `assignedInstance_findAssignment_isValid`: for any valid `I : Instance`, pairing `I` with
  `Algorithm.findAssignment I` gives a valid `AssignedInstance`.
* `findAssignment_spec`: if `SatisfiesFlowEssentialAssignmentCondition` holds for `I.graph`, then
  `Algorithm.findAssignment I` witnesses `IsFlowEssentialAssignment` for `I.graph`.
* `findAssignment_spec_normalized`: the same for `normalizedGraph I.adj I.terminals`.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset MaxFlow Cslib.Algorithms.Lean.MaxFlow Assign

section Setup

/-- The list of non-terminals `(List.range I.n).filter (· ∉ I.terminals)` used by
`Algorithm.findAssignment`. -/
private abbrev faNonterm (I : Instance) : List ℕ :=
  (List.range I.n).filter (· ∉ I.terminals)

/-- The essentiality predicate on the normalized graph used by `Algorithm.findAssignment`. -/
private abbrev faPred (I : Instance) (v t : ℕ) : Bool :=
  Algorithm.isEssential (Algorithm.normalize I.adj I.terminals) I.terminals t v

/-- The capacity matrix constructed by `Algorithm.findAssignment`, written via `assignCap`. -/
private abbrev faCap (I : Instance) : List (List ℕ) :=
  assignCap I.n (faNonterm I) I.terminals I.capacities (fun _ => 1) (faPred I)

/-- The capacity matrix built inside `Algorithm.findAssignment` equals `faCap I`. -/
private theorem findAssignment_cap_eq (I : Instance) :
    matrixOfArcs (I.n + 2)
      ((faNonterm I).map (fun v => (I.n, v, 1)) ++
        (faNonterm I).flatMap (fun v =>
          (I.terminals.filter fun t => faPred I v t).map fun t => (v, t, 1)) ++
        (I.terminals.zip I.capacities).map (fun tc => (tc.1, I.n + 1, tc.2))) =
      faCap I := by
  unfold faCap assignCap assignPairs
  congr 1; congr 1; congr 1
  rw [List.map_flatMap]
  congr 1
  funext v
  rw [List.map_map]
  rfl

/-- `Algorithm.findAssignment I` expressed in terms of `faCap I`. -/
private theorem findAssignment_eq (I : Instance) :
    Algorithm.findAssignment I =
      (List.range I.n).map fun v =>
        (I.terminals.find? fun t =>
          0 < flowOn (faCap I) (maxFlowResidual (faCap I) I.n (I.n + 1)) v t).getD 0 := by
  unfold Algorithm.findAssignment
  dsimp only
  rw [findAssignment_cap_eq]

/-- A valid instance yields a valid assignment network. -/
private theorem isValidAssignNetwork_of_instance {I : Instance} (hval : I.IsValid) :
    IsValidAssignNetwork I.n (faNonterm I) I.terminals I.capacities where
  nt_nodup := List.nodup_range.filter _
  ts_nodup := hval.terminals_nodup
  disj _ hx hxt := (decide_eq_true_iff.mp (List.mem_filter.mp hx).right) hxt
  nt_lt _ hx := List.mem_range.mp (List.mem_filter.mp hx).left
  ts_lt := hval.terminals_lt
  cs_length := hval.capacities_length

/-- Embed a vertex `v : Fin I.n` into the node set `Fin (faCap I).length`. -/
private def embedFin {I : Instance} (v : Fin I.n) : Fin (faCap I).length :=
  ⟨v.1, by rw [faCap, length_assignCap]; omega⟩

/-- Sum over non-terminals in `Fin I.n` equals sum over the `faNonterm I` filter in
`Fin (faCap I).length`. -/
private theorem sum_nonterm_eq {I : Instance} (g : Fin (faCap I).length → ℕ) :
    ∑ v ∈ Finset.univ.filter (· ∉ I.terminalSet), g (embedFin v) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin (faCap I).length => u.1 ∈ faNonterm I), g u := by
  refine Finset.sum_bij (fun v _ => embedFin v) ?_ ?_ ?_ ?_
  · intro v hv
    have hvnot : (v : ℕ) ∉ I.terminals := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Instance.terminalSet,
        mem_terminalSetOf] using hv
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, List.mem_filter.mpr ⟨List.mem_range.mpr v.2, decide_eq_true hvnot⟩⟩
  · intro a _ b _ hab
    exact Fin.ext (by simpa only [embedFin] using congrArg Fin.val hab)
  · intro u hu
    obtain ⟨hmem_r, hmem_p⟩ := List.mem_filter.mp (Finset.mem_filter.mp hu).right
    refine ⟨⟨u.1, List.mem_range.mp hmem_r⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Instance.terminalSet,
      mem_terminalSetOf]
    exact decide_eq_true_iff.mp hmem_p
  · intro _ _
    rfl

/-- Sum over terminals in `I.terminalSet` equals sum over the `I.terminals` filter in
`Fin (faCap I).length`. -/
private theorem sum_term_eq {I : Instance} (hval : I.IsValid) (g : Fin (faCap I).length → ℕ) :
    ∑ t ∈ I.terminalSet, g (embedFin t) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin (faCap I).length => u.1 ∈ I.terminals), g u := by
  refine Finset.sum_bij (fun t _ => embedFin t) ?_ ?_ ?_ ?_
  · intro t ht
    have ht_mem : (t : ℕ) ∈ I.terminals := mem_terminalSetOf.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_mem⟩
  · intro a _ b _ hab
    exact Fin.ext (by simpa only [embedFin] using congrArg Fin.val hab)
  · intro u hu
    have huts : u.1 ∈ I.terminals := (Finset.mem_filter.mp hu).right
    exact ⟨⟨u.1, hval.terminals_lt u.1 huts⟩, mem_terminalSetOf.mpr huts, Fin.ext rfl⟩
  · intro _ _
    rfl

/-- Equivalence between `faPred I v t = true` and `IsEssential I.graph I.terminalSet t v`. -/
private theorem faPred_iff_isEssential {I : Instance} (hval : I.IsValid) {v t : Fin I.n} :
    faPred I v.1 t.1 = true ↔ IsEssential I.graph I.terminalSet t v := by
  have hnorm := isNormalized_normalize I.adj I.terminals
  have hlen : (Algorithm.normalize I.adj I.terminals).length = I.n :=
    normalize_length I.adj I.terminals
  have hts_lt : ∀ u ∈ I.terminals, u < (Algorithm.normalize I.adj I.terminals).length :=
    fun u hu => hlen.symm ▸ hval.terminals_lt u hu
  let t' : Fin (Algorithm.normalize I.adj I.terminals).length := t.cast hlen.symm
  let v' : Fin (Algorithm.normalize I.adj I.terminals).length := v.cast hlen.symm
  have h1 := Algorithm.isEssential_iff hnorm.adj_lt hnorm.terminals_empty hts_lt t' v'
  have h2 := isEssential_graphOf_normalize_iff I.adj I.terminals t' v'
  exact h1.trans h2

/-- If a sum of natural numbers over a finset equals `1`, then a unique element takes value `1` and
all other elements take value `0`. -/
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
  have hxmem : x ∈ S.erase a := Finset.mem_erase.mpr ⟨hne, hx⟩
  have hle : g x ≤ ∑ y ∈ S.erase a, g y :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hxmem
  omega

end Setup

section FlowFromAssignment

/-- Any witnessing flow-essential assignment forces `I.capacities.sum = (faNonterm I).length`. -/
private theorem sum_capacities_eq_nonterminals_length {I : Instance} (hval : I.IsValid)
    {σ : Fin I.n → Fin I.n} (hσ : IsFlowEssentialAssignment I.graph I.terminalSet I.capacity σ) :
    I.capacities.sum = (faNonterm I).length := by
  have hcap : ∑ t ∈ I.terminalSet, I.capacity t = I.capacities.sum :=
    sum_capacityOf hval.terminals_nodup hval.terminals_lt hval.capacities_length
  have hdisj : Set.PairwiseDisjoint (I.terminalSet : Set (Fin I.n))
      (assignedTo I.terminalSet σ) := by
    intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨_, _, h1⟩ := Finset.mem_filter.mp hv₁
    obtain ⟨_, _, h2⟩ := Finset.mem_filter.mp hv₂
    exact hne (h1.symm.trans h2)
  have hunion : I.terminalSet.biUnion (assignedTo I.terminalSet σ) =
      Finset.univ.filter (· ∉ I.terminalSet) := by
    ext v
    simp only [Finset.mem_biUnion, assignedTo, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, _, hvnot, _⟩; exact hvnot
    · intro hvnot
      exact ⟨σ v, (hσ.left v hvnot).mem, hvnot, rfl⟩
  have hcard : (Finset.univ.filter (· ∉ I.terminalSet)).card = (faNonterm I).length := by
    have hvNet := isValidAssignNetwork_of_instance hval
    have h1 : (Finset.univ.filter (· ∉ I.terminalSet)).card =
        ∑ _v ∈ Finset.univ.filter (· ∉ I.terminalSet), 1 := by
      simp only [Finset.sum_const, smul_eq_mul, Nat.mul_one]
    rw [h1, sum_nonterm_eq (fun _ => 1),
      sum_filter_fin_eq_list_map_sum (m := (faCap I).length) hvNet.nt_nodup
        (fun x hx => by rw [faCap, length_assignCap]; have := hvNet.nt_lt x hx; omega) (fun _ => 1),
      List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_one]
  rw [← hcap, ← hcard, ← hunion, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun t ht => (hσ.right t ht).symm

/-- Arc flow function induced by a flow-essential assignment `σ`. -/
private def assignFlowFun (I : Instance) (σ : Fin I.n → Fin I.n) (u v : ℕ) : ℕ :=
  if u = I.n ∧ v ∈ faNonterm I then 1
  else if h : u ∈ faNonterm I ∧ v ∈ I.terminals then
    if (σ ⟨u, List.mem_range.mp (List.mem_filter.mp h.left).left⟩ : ℕ) = v then 1 else 0
  else if u ∈ I.terminals ∧ v = I.n + 1 then
    I.capacities.getD (I.terminals.idxOf u) 0
  else 0

/-- Flow conservation for `assignFlowFun` at a non-terminal `v ∈ faNonterm I`. -/
private theorem assignFlowFun_conserve_nt {I : Instance} (hval : I.IsValid)
    {σ : Fin I.n → Fin I.n} (hσ : IsFlowEssentialAssignment I.graph I.terminalSet I.capacity σ)
    {v : Fin (faCap I).length} (hvnt : v.1 ∈ faNonterm I) :
    ∑ u : Fin (faCap I).length, assignFlowFun I σ u.1 v.1 =
      ∑ w : Fin (faCap I).length, assignFlowFun I σ v.1 w.1 := by
  have hvNet := isValidAssignNetwork_of_instance hval
  have hvlt : v.1 < I.n := hvNet.nt_lt v.1 hvnt
  have hvnot : v.1 ∉ I.terminals := hvNet.disj hvnt
  have hin : ∑ u : Fin (faCap I).length, assignFlowFun I σ u.1 v.1 = 1 := by
    rw [Finset.sum_eq_single srcNode]
    · unfold assignFlowFun
      exact ite_eq_left ⟨rfl, hvnt⟩
    · intro u _ hus
      have hune : u.1 ≠ I.n := fun h => hus (Fin.ext h)
      unfold assignFlowFun
      split_ifs with h1 h2 h3 h4
      · exact absurd h1.left hune
      · exact absurd h2.right hvnot
      · exact absurd h2.right hvnot
      · omega
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  let vFin : Fin I.n := ⟨v.1, hvlt⟩
  have hvFin_not : vFin ∉ I.terminalSet := by
    simpa only [Instance.terminalSet, mem_terminalSetOf, vFin] using hvnot
  have hσ_mem : σ vFin ∈ I.terminalSet := (hσ.left vFin hvFin_not).mem
  have hσ_ts : (σ vFin : ℕ) ∈ I.terminals := mem_terminalSetOf.mp hσ_mem
  have hout : ∑ w : Fin (faCap I).length, assignFlowFun I σ v.1 w.1 = 1 := by
    rw [Finset.sum_eq_single (embedFin (σ vFin))]
    · unfold assignFlowFun
      split_ifs with h1 h2 h3 h4
      · omega
      · rfl
      · exact absurd rfl h3
      · exact absurd ⟨hvnt, hσ_ts⟩ h2
      · exact absurd ⟨hvnt, hσ_ts⟩ h2
    · intro w _ hwne
      have hvalne : (σ vFin : ℕ) ≠ w.1 := fun h => hwne (Fin.ext h.symm)
      unfold assignFlowFun
      rw [ite_eq_right (fun h => by omega)]
      by_cases h2 : v.1 ∈ faNonterm I ∧ w.1 ∈ I.terminals
      · rw [dite_eq_left h2, ite_eq_right hvalne]
      · rw [dite_eq_right h2, ite_eq_right (fun h => hvnot h.left)]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hin, hout]

/-- Inflow into a terminal `t ∈ I.terminals` under `assignFlowFun` equals the number of vertices
assigned to `t` by `σ`. -/
private theorem assignFlowFun_in_ts {I : Instance} (hval : I.IsValid) (σ : Fin I.n → Fin I.n)
    {t : Fin (faCap I).length} (htts : t.1 ∈ I.terminals) :
    ∑ u : Fin (faCap I).length, assignFlowFun I σ u.1 t.1 =
      (assignedTo I.terminalSet σ ⟨t.1, hval.terminals_lt t.1 htts⟩).card := by
  have hvNet := isValidAssignNetwork_of_instance hval
  have htlt : t.1 < I.n := hvNet.ts_lt t.1 htts
  have htnot : t.1 ∉ faNonterm I := fun h => hvNet.disj h htts
  let tFin : Fin I.n := ⟨t.1, htlt⟩
  have hsub : ∑ u : Fin (faCap I).length, assignFlowFun I σ u.1 t.1 =
      ∑ u ∈ Finset.univ.filter (fun u : Fin (faCap I).length => u.1 ∈ faNonterm I),
        assignFlowFun I σ u.1 t.1 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
    have hunot : u.1 ∉ faNonterm I := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hu
    unfold assignFlowFun
    split_ifs with h1 h2 h3 h4
    · exact absurd h1.right htnot
    · exact absurd h2.left hunot
    · exact absurd h2.left hunot
    · omega
    · rfl
  rw [hsub, ← sum_nonterm_eq]
  have hcongr : ∑ v ∈ Finset.univ.filter (· ∉ I.terminalSet),
      assignFlowFun I σ (embedFin v).1 t.1 =
      ∑ v ∈ Finset.univ.filter (· ∉ I.terminalSet), if σ v = tFin then 1 else 0 := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvnt : (embedFin v).1 ∈ faNonterm I :=
      List.mem_filter.mpr ⟨List.mem_range.mpr v.2, decide_eq_true (by
        simpa only [embedFin, Finset.mem_filter, Finset.mem_univ, true_and, Instance.terminalSet,
          mem_terminalSetOf] using hv)⟩
    unfold assignFlowFun
    rw [ite_eq_right (fun h => htnot h.right), dite_eq_left ⟨hvnt, htts⟩]
    by_cases hEq : σ v = tFin
    · have hvalEq : (σ ⟨(embedFin v).1, List.mem_range.mp (List.mem_filter.mp hvnt).left⟩ : ℕ) =
          t.1 := congrArg Fin.val hEq
      rw [ite_eq_left hvalEq, ite_eq_left hEq]
    · have hvalNe : (σ ⟨(embedFin v).1, List.mem_range.mp (List.mem_filter.mp hvnt).left⟩ : ℕ) ≠
          t.1 := fun h => hEq (Fin.ext h)
      rw [ite_eq_right hvalNe, ite_eq_right hEq]
  rw [hcongr, Finset.sum_boole, Nat.cast_id]
  congr 1
  ext v
  simp only [assignedTo, Finset.mem_filter, Finset.mem_univ, true_and, tFin]

/-- Flow conservation for `assignFlowFun` at a terminal `t ∈ I.terminals`. -/
private theorem assignFlowFun_conserve_ts {I : Instance} (hval : I.IsValid)
    {σ : Fin I.n → Fin I.n} (hσ : IsFlowEssentialAssignment I.graph I.terminalSet I.capacity σ)
    {t : Fin (faCap I).length} (htts : t.1 ∈ I.terminals) :
    ∑ u : Fin (faCap I).length, assignFlowFun I σ u.1 t.1 =
      ∑ w : Fin (faCap I).length, assignFlowFun I σ t.1 w.1 := by
  have hvNet := isValidAssignNetwork_of_instance hval
  have htlt : t.1 < I.n := hvNet.ts_lt t.1 htts
  have htnot : t.1 ∉ faNonterm I := fun h => hvNet.disj h htts
  let tFin : Fin I.n := ⟨t.1, htlt⟩
  have htFin_mem : tFin ∈ I.terminalSet := mem_terminalSetOf.mpr htts
  have hout : ∑ w : Fin (faCap I).length, assignFlowFun I σ t.1 w.1 = I.capacity tFin := by
    rw [Finset.sum_eq_single sinkNode]
    · unfold assignFlowFun
      rw [ite_eq_right (fun h => by omega), dite_eq_right (fun h => htnot h.left),
        ite_eq_left ⟨htts, rfl⟩]
      rfl
    · intro w _ hwt
      have hwne : w.1 ≠ I.n + 1 := fun h => hwt (Fin.ext h)
      unfold assignFlowFun
      rw [ite_eq_right (fun h => by omega), dite_eq_right (fun h => htnot h.left),
        ite_eq_right (fun h => hwne h.right)]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [assignFlowFun_in_ts hval σ htts, hout, hσ.right tFin htFin_mem]

/-- A flow-essential assignment `σ` induces a feasible flow of value `(faNonterm I).length` on
`faCap I`. -/
private def flowOfAssignment {I : Instance} (hval : I.IsValid)
    {σ : Fin I.n → Fin I.n} (hσ : IsFlowEssentialAssignment I.graph I.terminalSet I.capacity σ) :
    (network (faCap I) srcNode sinkNode).Flow where
  toFun u v := assignFlowFun I σ u.1 v.1
  le_cap u v := by
    have hvNet := isValidAssignNetwork_of_instance hval
    have hlen : (faCap I).length = I.n + 2 := length_assignCap
    dsimp only [network]
    unfold assignFlowFun
    split_ifs with h1 h2 h3 h4
    · rw [h1.left, entry_assignCap_source hvNet (hlen ▸ v.2), ite_eq_left h1.right]
    · rw [entry_assignCap_mid hvNet h2.left h2.right]
      let uFin : Fin I.n := ⟨u.1, List.mem_range.mp (List.mem_filter.mp h2.left).left⟩
      let vFin : Fin I.n := ⟨v.1, hval.terminals_lt v.1 h2.right⟩
      have hu_not : uFin ∉ I.terminalSet := by
        simpa only [Instance.terminalSet, mem_terminalSetOf, uFin] using
          (decide_eq_true_iff.mp (List.mem_filter.mp h2.left).right)
      have hσ_eq : σ uFin = vFin := Fin.ext h3
      have hess := (faPred_iff_isEssential hval (v := uFin) (t := vFin)).mpr
        (hσ_eq ▸ hσ.left uFin hu_not)
      dsimp only [uFin, vFin] at hess
      rw [ite_eq_left hess]
    · exact Nat.zero_le _
    · rw [h4.right, entry_assignCap_sink hvNet (hlen ▸ u.2), ite_eq_left h4.left]
    · exact Nat.zero_le _
  conserve v hvs hvt := by
    have hlen : (faCap I).length = I.n + 2 := length_assignCap
    have hvlt : v.1 < I.n := by
      have h1 : v.1 ≠ I.n := fun h => hvs (Fin.ext h)
      have h2 : v.1 ≠ I.n + 1 := fun h => hvt (Fin.ext h)
      omega
    by_cases hvts : v.1 ∈ I.terminals
    · exact assignFlowFun_conserve_ts hval hσ hvts
    · have hvnt : v.1 ∈ faNonterm I :=
        List.mem_filter.mpr ⟨List.mem_range.mpr hvlt, decide_eq_true hvts⟩
      exact assignFlowFun_conserve_nt hval hσ hvnt

/-- The flow induced by `σ` has value `(faNonterm I).length`. -/
private theorem value_flowOfAssignment {I : Instance} (hval : I.IsValid)
    {σ : Fin I.n → Fin I.n} (hσ : IsFlowEssentialAssignment I.graph I.terminalSet I.capacity σ) :
    (flowOfAssignment hval hσ).value = ((faNonterm I).length : ℤ) := by
  have hvNet := isValidAssignNetwork_of_instance hval
  have hlen : (faCap I).length = I.n + 2 := length_assignCap
  rw [flow_value_eq_sum_nt hvNet]
  congr 1
  have h1 : ∑ v ∈ Finset.univ.filter (fun u : Fin (faCap I).length => u.1 ∈ faNonterm I),
      flowOfAssignment hval hσ srcNode v =
      ∑ _v ∈ Finset.univ.filter (fun u : Fin (faCap I).length => u.1 ∈ faNonterm I), 1 := by
    refine Finset.sum_congr rfl fun v hv => ?_
    dsimp only [flowOfAssignment, assignFlowFun]
    exact ite_eq_left ⟨rfl, (Finset.mem_filter.mp hv).right⟩
  rw [h1, sum_filter_fin_eq_list_map_sum (m := (faCap I).length) hvNet.nt_nodup
    (fun x hx => by have := hvNet.nt_lt x hx; omega) (fun _ => 1),
    List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_one]

end FlowFromAssignment

section MainTheorems

/-- Pairing any valid `I : Instance` with `Algorithm.findAssignment I` gives a valid
`AssignedInstance`. -/
theorem assignedInstance_findAssignment_isValid {I : Instance} (hval : I.IsValid) :
    (⟨I.adj, I.terminals, I.capacities,
      Algorithm.findAssignment I⟩ : AssignedInstance).IsValid := by
  refine ⟨hval, ?_, ?_⟩
  · simp only [Algorithm.findAssignment, List.length_map, List.length_range]
  · intro a ha
    rw [findAssignment_eq, List.mem_map] at ha
    obtain ⟨v, hv, rfl⟩ := ha
    have hn : 0 < I.n := Nat.pos_of_ne_zero fun h0 => by
      have := List.mem_range.mp hv; omega
    cases hfind : I.terminals.find? (fun t =>
        0 < flowOn (faCap I) (maxFlowResidual (faCap I) I.n (I.n + 1)) v t) with
    | none => simpa only [Option.getD_none] using hn
    | some t =>
      simp only [Option.getD_some]
      exact hval.terminals_lt t (List.mem_of_find?_eq_some hfind)

/-- If `t₀ ∈ I.terminalSet` is the unique terminal receiving positive flow from `v`, then
`I.terminals.find?` on `0 < flowOn ... v` returns `some t₀.1`. -/
private theorem find_terminal_eq_some_of_unique {I : Instance} (hval : I.IsValid)
    (f : (network (faCap I) srcNode sinkNode).Flow)
    (hres : ∀ u w : Fin (faCap I).length,
      entry (maxFlowResidual (faCap I) I.n (I.n + 1)) u w + f u w = entry (faCap I) u w + f w u)
    {v t₀ : Fin I.n} (ht₀_mem : t₀ ∈ I.terminalSet) (ht₀_eq : f (embedFin v) (embedFin t₀) = 1)
    (ht₀_uniq : ∀ x ∈ I.terminalSet, 0 < f (embedFin v) (embedFin x) → x = t₀) :
    I.terminals.find? (fun t =>
      0 < flowOn (faCap I) (maxFlowResidual (faCap I) I.n (I.n + 1)) v.1 t) = some t₀.1 := by
  have hvNet := isValidAssignNetwork_of_instance hval
  have hflow_eq : ∀ t, ∀ ht : t ∈ I.terminals,
      flowOn (faCap I) (maxFlowResidual (faCap I) I.n (I.n + 1)) v.1 t =
        f (embedFin v) (embedFin ⟨t, hval.terminals_lt t ht⟩) := fun t ht => by
    have h0 := entry_assignCap_out_ts_eq_zero (w := fun _ => 1) (pred := faPred I) hvNet
      (u := v.1) (by omega) ht (by omega)
    exact flowOn_eq_of_residual f (hres (embedFin v) (embedFin ⟨t, hval.terminals_lt t ht⟩)) h0
  cases hf : I.terminals.find? (fun t =>
      0 < flowOn (faCap I) (maxFlowResidual (faCap I) I.n (I.n + 1)) v.1 t) with
  | none =>
    have hfalse := List.find?_eq_none.mp hf t₀.1 (mem_terminalSetOf.mp ht₀_mem)
    rw [hflow_eq t₀.1 (mem_terminalSetOf.mp ht₀_mem), ht₀_eq] at hfalse
    simp only [Nat.zero_lt_one, decide_true] at hfalse
    exact absurd trivial hfalse
  | some t₁ =>
    have ht₁_mem : t₁ ∈ I.terminals := List.mem_of_find?_eq_some hf
    have hdec := List.find?_some (p := fun t =>
      decide (0 < flowOn (faCap I) (maxFlowResidual (faCap I) I.n (I.n + 1)) v.1 t)) hf
    have hpos : 0 < f (embedFin v) (embedFin ⟨t₁, hval.terminals_lt t₁ ht₁_mem⟩) := by
      rw [← hflow_eq t₁ ht₁_mem]
      exact of_decide_eq_true hdec
    have heq := ht₀_uniq ⟨t₁, hval.terminals_lt t₁ ht₁_mem⟩ (mem_terminalSetOf.mpr ht₁_mem) hpos
    exact congrArg some (congrArg Fin.val heq)

/-- Bundled per-nonterminal specification of `findAssignment` for a saturating flow `f`. -/
private structure NontermFlowSpec (I : Instance) (f : (network (faCap I) srcNode sinkNode).Flow)
    (v : Fin I.n) : Prop where
  mem : (⟨I.adj, I.terminals, I.capacities, Algorithm.findAssignment I⟩ :
    AssignedInstance).assignmentMap v ∈ I.terminalSet
  flow_eq_one : f (embedFin v) (embedFin
    ((⟨I.adj, I.terminals, I.capacities, Algorithm.findAssignment I⟩ :
      AssignedInstance).assignmentMap v)) = 1
  flow_eq_ite : ∀ t ∈ I.terminalSet,
    f (embedFin v) (embedFin t) =
      if (⟨I.adj, I.terminals, I.capacities, Algorithm.findAssignment I⟩ :
        AssignedInstance).assignmentMap v = t then 1 else 0

/-- Extracting the unique terminal assigned to a non-terminal `v` by a saturating flow `f` with
residual matrix `res = maxFlowResidual (faCap I) I.n (I.n + 1)`. -/
private theorem findAssignment_nonterm_spec {I : Instance} (hval : I.IsValid)
    (f : (network (faCap I) srcNode sinkNode).Flow)
    (hres : ∀ u w : Fin (faCap I).length,
      entry (maxFlowResidual (faCap I) I.n (I.n + 1)) u w + f u w = entry (faCap I) u w + f w u)
    (hf_ge : ((faNonterm I).length : ℤ) ≤ f.value)
    {v : Fin I.n} (hv : v ∉ I.terminalSet) : NontermFlowSpec I f v := by
  let x : AssignedInstance := ⟨I.adj, I.terminals, I.capacities, Algorithm.findAssignment I⟩
  have hvNet := isValidAssignNetwork_of_instance hval
  have hvnt : (embedFin v).1 ∈ faNonterm I :=
    List.mem_filter.mpr ⟨List.mem_range.mpr v.2, decide_eq_true (by
      simpa only [embedFin, Instance.terminalSet, mem_terminalSetOf] using hv)⟩
  have hW : ((faNonterm I).map fun _ => 1).sum = (faNonterm I).length := by
    rw [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_one]
  have hsrc : f srcNode (embedFin v) = 1 :=
    source_saturated_of_value_ge hvNet f (hW.symm ▸ hf_ge) hvnt
  have hsum_one : ∑ t ∈ I.terminalSet, f (embedFin v) (embedFin t) = 1 := by
    rw [sum_term_eq hval (fun u => f (embedFin v) u), sum_mid_out_eq_source hvNet f hvnt, hsrc]
  obtain ⟨t₀, ht₀_mem, ht₀_eq, ht₀_uniq⟩ := exists_unique_of_sum_eq_one hsum_one
  have hfind := find_terminal_eq_some_of_unique hval f hres ht₀_mem ht₀_eq ht₀_uniq
  have hmap_eq : x.assignmentMap v = t₀ := by
    have hget : (Algorithm.findAssignment I).getD v.1 0 = t₀.1 := by
      rw [findAssignment_eq, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact v.2),
        Option.getD_some, List.getElem_map, List.getElem_range, hfind, Option.getD_some]
    apply Fin.ext
    dsimp only [x, AssignedInstance.assignmentMap]
    rw [hget, dite_eq_left t₀.2]
  refine ⟨hmap_eq ▸ ht₀_mem, hmap_eq ▸ ht₀_eq, fun t ht => ?_⟩
  rw [show (⟨I.adj, I.terminals, I.capacities, Algorithm.findAssignment I⟩ :
    AssignedInstance).assignmentMap v = t₀ from hmap_eq]
  by_cases hEq : t₀ = t
  · subst hEq; rw [ite_eq_left rfl, ht₀_eq]
  · rw [ite_eq_right hEq]
    by_contra hnz
    exact hEq (ht₀_uniq t ht (Nat.pos_of_ne_zero hnz)).symm

/-- For a saturating flow `f`, `Algorithm.findAssignment I` assigns each non-terminal `v` to a
terminal that is flow-essential for `v`. -/
private theorem findAssignment_isEssential {I : Instance} (hval : I.IsValid)
    (f : (network (faCap I) srcNode sinkNode).Flow)
    (hres : ∀ u w : Fin (faCap I).length,
      entry (maxFlowResidual (faCap I) I.n (I.n + 1)) u w + f u w = entry (faCap I) u w + f w u)
    (hf_ge : ((faNonterm I).length : ℤ) ≤ f.value) {v : Fin I.n} (hv : v ∉ I.terminalSet) :
    IsEssential I.graph I.terminalSet
      ((⟨I.adj, I.terminals, I.capacities, Algorithm.findAssignment I⟩ :
        AssignedInstance).assignmentMap v) v := by
  let x : AssignedInstance := ⟨I.adj, I.terminals, I.capacities, Algorithm.findAssignment I⟩
  have hvNet := isValidAssignNetwork_of_instance hval
  have hsp := findAssignment_nonterm_spec hval f hres hf_ge hv
  have hvnt : (embedFin v).1 ∈ faNonterm I :=
    List.mem_filter.mpr ⟨List.mem_range.mpr v.2, decide_eq_true (by
      simpa only [embedFin, Instance.terminalSet, mem_terminalSetOf] using hv)⟩
  have htts : (embedFin (x.assignmentMap v)).1 ∈ I.terminals := by
    simpa only [embedFin, Instance.terminalSet, mem_terminalSetOf] using hsp.mem
  have hcap : f (embedFin v) (embedFin (x.assignmentMap v)) ≤
      entry (faCap I) (embedFin v).1 (embedFin (x.assignmentMap v)).1 := f.le_cap _ _
  rw [entry_assignCap_mid hvNet hvnt htts, hsp.flow_eq_one] at hcap
  have hpred : faPred I v.1 (x.assignmentMap v).1 = true := by
    by_contra hne
    have hne' : ¬ faPred I (embedFin v).1 (embedFin (x.assignmentMap v)).1 = true := hne
    rw [ite_eq_right hne'] at hcap
    omega
  exact (faPred_iff_isEssential hval).mp hpred

/-- For a saturating flow `f` with `I.capacities.sum = (faNonterm I).length`, each terminal `t`
receives exactly `I.capacity t` non-terminals from `Algorithm.findAssignment I`. -/
private theorem findAssignment_card_assignedTo {I : Instance} (hval : I.IsValid)
    (f : (network (faCap I) srcNode sinkNode).Flow)
    (hres : ∀ u w : Fin (faCap I).length,
      entry (maxFlowResidual (faCap I) I.n (I.n + 1)) u w + f u w = entry (faCap I) u w + f w u)
    (hf_ge : ((faNonterm I).length : ℤ) ≤ f.value)
    (hcs_sum : I.capacities.sum = (faNonterm I).length)
    {t : Fin I.n} (ht : t ∈ I.terminalSet) :
    (assignedTo I.terminalSet
      (⟨I.adj, I.terminals, I.capacities, Algorithm.findAssignment I⟩ :
        AssignedInstance).assignmentMap t).card = I.capacity t := by
  let x : AssignedInstance := ⟨I.adj, I.terminals, I.capacities, Algorithm.findAssignment I⟩
  have hvNet := isValidAssignNetwork_of_instance hval
  have htts : (embedFin t).1 ∈ I.terminals := by
    simpa only [embedFin, Instance.terminalSet, mem_terminalSetOf] using ht
  have hsink : f (embedFin t) sinkNode = I.capacity t :=
    sink_saturated_of_value_ge hvNet f (hcs_sum.symm ▸ hf_ge) htts
  have hcard : (assignedTo I.terminalSet x.assignmentMap t).card =
      ∑ v ∈ Finset.univ.filter (· ∉ I.terminalSet), f (embedFin v) (embedFin t) := by
    have hboole : ∑ v ∈ Finset.univ.filter (· ∉ I.terminalSet),
        f (embedFin v) (embedFin t) =
        ∑ v ∈ Finset.univ.filter (· ∉ I.terminalSet),
          if x.assignmentMap v = t then 1 else 0 :=
      Finset.sum_congr rfl fun v hv =>
        (findAssignment_nonterm_spec hval f hres hf_ge
          (Finset.mem_filter.mp hv).right).flow_eq_ite t ht
    rw [hboole, Finset.sum_boole, Nat.cast_id]
    congr 1
    ext v
    simp only [assignedTo, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hcard, sum_nonterm_eq (fun u => f u (embedFin t)), sum_mid_in_eq_sink hvNet f htts, hsink]

/-- **Correctness of `Algorithm.findAssignment`** (proof of Theorem 2): if `I` is valid and
`I.graph` satisfies the Flow-Essential Assignment Condition, then `Algorithm.findAssignment I`
produces a valid `AssignedInstance` witnessing `IsFlowEssentialAssignment` for `I.graph`. -/
theorem findAssignment_spec {I : Instance} (hval : I.IsValid)
    (hcond : SatisfiesFlowEssentialAssignmentCondition I.graph I.terminalSet I.capacity) :
    let x : AssignedInstance := ⟨I.adj, I.terminals, I.capacities, Algorithm.findAssignment I⟩
    x.IsValid ∧ IsFlowEssentialAssignment I.graph I.terminalSet I.capacity x.assignmentMap := by
  intro x
  refine ⟨assignedInstance_findAssignment_isValid hval, ?_⟩
  obtain ⟨σ, hσ⟩ := hcond
  obtain ⟨f, hf_max, hf_res⟩ :=
    exists_isMaxFlow_maxFlowResidual (s := srcNode) (t := sinkNode)
      (cap := faCap I) isSquare_assignCap srcNode_ne_sinkNode
  have hf_ge : ((faNonterm I).length : ℤ) ≤ f.value := by
    have hle := hf_max (flowOfAssignment hval hσ)
    rwa [value_flowOfAssignment hval hσ] at hle
  have hcs_sum : I.capacities.sum = (faNonterm I).length :=
    sum_capacities_eq_nonterminals_length hval hσ
  exact ⟨fun _ hv => findAssignment_isEssential hval f hf_res hf_ge hv,
    fun _ ht => findAssignment_card_assignedTo hval f hf_res hf_ge hcs_sum ht⟩

/-- Normalized-graph form of `findAssignment_spec`: if `normalizedGraph I.adj I.terminals`
satisfies the Flow-Essential Assignment Condition, then `Algorithm.findAssignment I` witnesses
`IsFlowEssentialAssignment` for `normalizedGraph I.adj I.terminals`. -/
theorem findAssignment_spec_normalized {I : Instance} (hval : I.IsValid)
    (hcond : SatisfiesFlowEssentialAssignmentCondition
      (normalizedGraph I.adj I.terminals) I.terminalSet I.capacity) :
    let x : AssignedInstance := ⟨I.adj, I.terminals, I.capacities, Algorithm.findAssignment I⟩
    x.IsValid ∧ IsFlowEssentialAssignment
      (normalizedGraph I.adj I.terminals) I.terminalSet I.capacity x.assignmentMap := by
  have hadj : ∀ u v : Fin I.n, u ∉ I.terminalSet → u ≠ v →
      ((normalizedGraph I.adj I.terminals).Adj u v ↔ I.graph.Adj u v) := fun u v hu hne => by
    rw [normalizedGraph_adj_iff]
    exact ⟨fun ⟨_, _, hadj⟩ => hadj, fun hadj => ⟨hu, hne, hadj⟩⟩
  have hcond' : SatisfiesFlowEssentialAssignmentCondition I.graph I.terminalSet I.capacity :=
    (satisfiesFlowEssentialAssignmentCondition_iff_of_adj_nonterm_ne hadj I.capacity).mp hcond
  obtain ⟨hxval, hfea⟩ := findAssignment_spec hval hcond'
  exact ⟨hxval, (isFlowEssentialAssignment_iff_of_adj_nonterm_ne hadj I.capacity _).mpr hfea⟩

end MainTheorems

section NonVacuity

/-- Concrete 3-vertex instance (`0 → 1`, `0 → 2`, terminals `1, 2`, capacities `[1, 0]`) used for
non-vacuity of `findAssignment_spec`. -/
private abbrev witnessInstance : Instance :=
  { adj := [[1, 2], [], []], terminals := [1, 2], capacities := [1, 0] }

/-- Both terminals are essential for vertex `0` in `witnessInstance`. -/
private theorem witnessInstance_isEssential_zero (t : Fin witnessInstance.n)
    (ht : (t : ℕ) ∈ witnessInstance.terminals) :
    IsEssential witnessInstance.graph witnessInstance.terminalSet t ⟨0, by decide⟩ := by
  let P : Fin 2 → List (Fin witnessInstance.n) := fun i =>
    if i = 0 then [⟨0, by decide⟩, ⟨1, by decide⟩] else [⟨0, by decide⟩, ⟨2, by decide⟩]
  have hP : IsDisjointTerminalPaths witnessInstance.graph witnessInstance.terminalSet
      ⟨0, by decide⟩ P := by
    refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij x hxi hxj => ?_⟩
    · fin_cases i
      · exact ⟨⟨1, by decide⟩, by decide,
          ⟨by decide, rfl, rfl, List.isChain_cons_cons.mpr
            ⟨by dsimp only [Instance.graph, graphOf, witnessInstance]; decide,
              List.isChain_singleton _⟩⟩, by decide⟩
      · exact ⟨⟨2, by decide⟩, by decide,
          ⟨by decide, rfl, rfl, List.isChain_cons_cons.mpr
            ⟨by dsimp only [Instance.graph, graphOf, witnessInstance]; decide,
              List.isChain_singleton _⟩⟩, by decide⟩
    · revert hij; fin_cases i <;> fin_cases j <;> decide
    · revert hij hxi hxj; fin_cases i <;> fin_cases j <;> fin_cases x <;> decide
  have hκ : terminalConnectivity witnessInstance.graph witnessInstance.terminalSet
      ⟨0, by decide⟩ = 2 := by
    have hge := hP.le_terminalConnectivity
    have hle := terminalConnectivity_le_card_terminals witnessInstance.graph
      witnessInstance.terminalSet ⟨0, by decide⟩
    have hcard : witnessInstance.terminalSet.card = 2 := by decide
    omega
  have ht_mem : t ∈ witnessInstance.terminalSet := mem_terminalSetOf.mpr ht
  have hle1 := terminalConnectivity_le_card_terminals (removeVertex witnessInstance.graph t)
    (witnessInstance.terminalSet.erase t) ⟨0, by decide⟩
  have hcard1 : (witnessInstance.terminalSet.erase t).card = 1 := by
    have h1 := Finset.card_erase_add_one ht_mem
    have h2 : witnessInstance.terminalSet.card = 2 := by decide
    omega
  have hge1 := terminalConnectivity_le_removeVertex_add_one witnessInstance.graph
    witnessInstance.terminalSet (v := ⟨0, by decide⟩) (by decide) ht_mem
  exact ⟨by decide, ht_mem, by omega⟩

/-- Non-vacuity witness showing that `I.IsValid` and `SatisfiesFlowEssentialAssignmentCondition`
hold simultaneously on a non-degenerate 3-vertex instance (`0 → 1`, `0 → 2`, terminals `1, 2`,
capacities `[1, 0]`). -/
example :
    let I : Instance := witnessInstance
    I.IsValid ∧ SatisfiesFlowEssentialAssignmentCondition I.graph I.terminalSet I.capacity := by
  refine ⟨⟨by decide, by decide, by decide, rfl⟩, ⟨fun _ => ⟨1, by decide⟩, ?_, ?_⟩⟩
  · intro v hv
    have hv0 : v = ⟨0, by decide⟩ := by
      fin_cases v
      · rfl
      · exact absurd (by decide : ⟨1, by decide⟩ ∈ witnessInstance.terminalSet) hv
      · exact absurd (by decide : ⟨2, by decide⟩ ∈ witnessInstance.terminalSet) hv
    exact hv0 ▸ witnessInstance_isEssential_zero ⟨1, by decide⟩ (by decide)
  · intro t ht
    fin_cases t
    · exact absurd ht (by decide)
    · decide
    · decide

end NonVacuity

end Papers.arxiv_2608_30945

end
