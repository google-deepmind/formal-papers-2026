/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Assign.MinCostSplit
public import Papers.arxiv_2608_30945.RAM.Bridge.Instances
public import Papers.arxiv_2608_30945.RAM.Bridge.ReturnArc
public import Papers.arxiv_2608_30945.RAM.Bridge.SplitCostCore
public import Papers.arxiv_2608_30945.RAM.Call.Oracle
public import Papers.arxiv_2608_30945.Statement.RunningTime
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Papers.arxiv_2608_30945.Bridge.LiveGraph
import Papers.arxiv_2608_30945.RAM.Bridge.Essential

/-!
# Bridging minimum-cost flow answers for Proposition 3.6 (`splitCostFlowInstance`)

Instantiates the abstract bipartite correspondence of `RAM/Bridge/SplitCostCore.lean` for:

* `SplitCostInput` (`Statement/RunningTime.lean`): validity of `splitCostInputInstance`,
  infeasibility iff no split-assignment exists, and `splitCostInput_isCorrectAnswer_of_flowAnswer`.
* `GLWState` (`Assign/MinCostSplit.lean`): validity of `splitCostLiveInstance`,
  `splitCostLive_resultSpec`, and the decoded oracle `flowSplitAssignmentOracle F ess`
  (parameterized by any essential-terminals oracle `ess` meeting `IsEssentialListOracle`, such as
  `flowEssentialOracle F`) satisfying `IsSplitAssignmentOracle`.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM

open MinCostFlow MaxFlow Finset

section OracleDefs

/-- Specification of an essential-terminals oracle `ess adj ts v`: on every valid graph where
terminals have no outgoing edges, `ess adj ts v` lists the terminals essential for `v` in
`graphOf adj`, without duplicates, in any order. -/
structure IsEssentialListOracle (ess : List (List ℕ) → List ℕ → ℕ → List ℕ) : Prop where
  /-- Each essential terminal is listed at most once. -/
  nodup : ∀ {adj : List (List ℕ)} {ts : List ℕ} {v : ℕ},
    (∀ row ∈ adj, ∀ u ∈ row, u < adj.length) →
    (∀ u ∈ ts, adj.getD u [] = []) →
    (∀ u ∈ ts, u < adj.length) →
    ts.Nodup → v < adj.length → v ∉ ts →
    (ess adj ts v).Nodup
  /-- Every listed vertex is a terminal in `ts`. -/
  subset : ∀ {adj : List (List ℕ)} {ts : List ℕ} {v : ℕ},
    (∀ row ∈ adj, ∀ u ∈ row, u < adj.length) →
    (∀ u ∈ ts, adj.getD u [] = []) →
    (∀ u ∈ ts, u < adj.length) →
    ts.Nodup → v < adj.length → v ∉ ts →
    ∀ t ∈ ess adj ts v, t ∈ ts
  /-- A vertex is listed iff it is essential for `v` in `graphOf adj`. -/
  mem_iff : ∀ {adj : List (List ℕ)} {ts : List ℕ} {v t : Fin adj.length},
    (∀ row ∈ adj, ∀ u ∈ row, u < adj.length) →
    (∀ u ∈ ts, adj.getD u [] = []) →
    (∀ u ∈ ts, u < adj.length) →
    ts.Nodup → (v : ℕ) ∉ ts →
    ((t : ℕ) ∈ ess adj ts v.1 ↔
      IsEssential (graphOf adj) (terminalSetOf adj.length ts) t v)

/-- The essential-terminals oracle obtained by decoding `F.answer` on `essentialFlowInstance`. -/
noncomputable def flowEssentialOracle (F : FlowOracle) (adj : List (List ℕ)) (ts : List ℕ)
    (v : ℕ) : List ℕ :=
  let I := essentialFlowInstance adj ts v
  match decodeFlowAnswer I (F.answer I) with
  | some vals => essentialTerminalsOfFlow adj ts v vals
  | none => []

/-- `flowEssentialOracle F adj ts v` is a sublist of `ts` (preserving the order of `ts`). -/
theorem flowEssentialOracle_sublist (F : FlowOracle) (adj : List (List ℕ)) (ts : List ℕ)
    (v : ℕ) : (flowEssentialOracle F adj ts v).Sublist ts := by
  unfold flowEssentialOracle
  dsimp only
  cases decodeFlowAnswer (essentialFlowInstance adj ts v) (F.answer _) with
  | none => exact List.nil_sublist ts
  | some vals => exact List.filter_sublist

/-- The list of all non-terminal vertices of a `SplitCostInput`. -/
@[expose] def splitCostInputNonterminals (x : SplitCostInput) : List ℕ :=
  (List.range x.n).filter (· ∉ x.terminals)

/-- `splitCostFlowInstance` built from a `SplitCostInput` and essential-terminal lists `ess`. -/
@[expose] def splitCostInputInstance (x : SplitCostInput) (ess : ℕ → List ℕ) :
    MinCostFlow.Instance :=
  splitCostFlowInstance x.n (splitCostInputNonterminals x) x.terminals x.capacities
    (fun v => x.weights.getD v 0)
    (fun v t => (x.costs.getD v []).getD (x.terminals.idxOf t) 0) ess

/-- Output words of Proposition 3.6 decoded from a flow-program answer `out` on
`splitCostInputInstance x ess`. -/
@[expose] def decodedSplitCostOutput (x : SplitCostInput) (ess : ℕ → List ℕ)
    (out : List ℕ) : List ℕ :=
  let I := splitCostInputInstance x ess
  match decodeFlowAnswer I out with
  | none => [0]
  | some vals =>
    1 :: (List.finRange x.n).flatMap fun v =>
      x.terminals.flatMap fun t =>
        encodeNum x.limbWidth (edgeFlowOn I.edges vals v.1 t)

/-- `splitCostFlowInstance` built from the live graph of a `GLWState` `S`. -/
@[expose] def splitCostLiveInstance (S : Algorithm.GLWState) (crt : ℕ → ℕ → ℕ)
    (ess : ℕ → List ℕ) : MinCostFlow.Instance :=
  splitCostFlowInstance S.adj.length S.nonterminals S.terminals S.capacities
    (fun v => S.weights.getD v 0) crt ess

/-- The minimum-cost split-assignment oracle obtained by decoding `F.answer` on
`splitCostLiveInstance`, parameterized by an essential-terminals oracle `ess`. -/
noncomputable def flowSplitAssignmentOracle (F : FlowOracle)
    (ess : List (List ℕ) → List ℕ → ℕ → List ℕ) : Algorithm.SplitAssignmentOracle :=
  fun S crt =>
    let I := splitCostLiveInstance S crt (ess S.adj S.terminals)
    (decodeFlowAnswer I (F.answer I)).map fun vals =>
      splitMatrixOfFlow S.adj.length S.nonterminals S.terminals S.capacities
        (fun v => S.weights.getD v 0) crt (ess S.adj S.terminals) vals

/-- Defining equation for `flowSplitAssignmentOracle`. -/
theorem flowSplitAssignmentOracle_def (F : FlowOracle)
    (ess : List (List ℕ) → List ℕ → ℕ → List ℕ) (S : Algorithm.GLWState) (crt : ℕ → ℕ → ℕ) :
    flowSplitAssignmentOracle F ess S crt =
      let I := splitCostLiveInstance S crt (ess S.adj S.terminals)
      (decodeFlowAnswer I (F.answer I)).map fun vals =>
        splitMatrixOfFlow S.adj.length S.nonterminals S.terminals S.capacities
          (fun v => S.weights.getD v 0) crt (ess S.adj S.terminals) vals := by
  rfl

end OracleDefs

section SplitCostInputLink

private theorem splitCostInput_netValid {x : SplitCostInput} (hx : x.IsValid)
    {ess : ℕ → List ℕ}
    (hess_nd : ∀ v ∈ splitCostInputNonterminals x, (ess v).Nodup)
    (hess_sub : ∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v, t ∈ x.terminals) :
    SplitCostNetValid x.n (splitCostInputNonterminals x) x.terminals x.capacities ess where
  ps_nodup := List.nodup_range.filter _
  ts_nodup := hx.isValid.data.terminals_nodup
  disj _ hvp htt := (decide_eq_true_iff.mp (List.mem_filter.mp hvp).right) htt
  ps_lt _ hvp := List.mem_range.mp (List.mem_filter.mp hvp).left
  ts_lt := hx.isValid.data.terminals_lt
  caps_length := hx.isValid.data.capacities_length
  ess_nodup := hess_nd
  ess_subset := hess_sub

private theorem mem_weighted_terminalSet_iff {x : SplitCostInput} {v : Fin x.weighted.n} :
    v ∈ x.weighted.terminalSet ↔ (v : ℕ) ∈ x.terminals := by
  simp only [WeightedInstance.terminalSet, terminalSetOf, Finset.mem_filter, Finset.mem_univ,
    true_and]
  rfl

/-- Summing a function over `splitCostInputNonterminals x` equals the `Finset` sum over
non-terminal vertices of `x.weighted`. -/
private theorem sum_splitCostInputNonterminals_eq {x : SplitCostInput} (g : ℕ → ℕ) :
    ((splitCostInputNonterminals x).map g).sum =
      ∑ v ∈ Finset.univ.filter (· ∉ x.weighted.terminalSet), g v.1 := by
  have hps_nd : (splitCostInputNonterminals x).Nodup := List.nodup_range.filter _
  have hps_lt : ∀ v ∈ splitCostInputNonterminals x, v < x.n := fun v hv =>
    List.mem_range.mp (List.mem_filter.mp hv).left
  rw [← sum_filter_fin_eq_list_map (N := x.weighted.n) hps_nd hps_lt g]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext v
  have hvlt : v.1 < x.n := v.isLt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, splitCostInputNonterminals,
    List.mem_filter, List.mem_range, hvlt, decide_eq_true_eq, mem_weighted_terminalSet_iff]

private theorem splitCostInput_witness_iff {x : SplitCostInput} (hx : x.IsValid)
    {ess : ℕ → List ℕ}
    (hess_iff : ∀ v t : Fin x.n, (v : ℕ) ∉ x.terminals →
      ((t : ℕ) ∈ ess v.1 ↔ IsEssential x.weighted.graph x.weighted.terminalSet t v))
    (α : ℕ → ℕ → ℕ) :
    AbstractSplitWitness (splitCostInputNonterminals x) x.terminals x.capacities
      (fun v => x.weights.getD v 0) ess α ↔
      IsSplitAssignmentWitness x.weighted.graph x.weighted.terminalSet
        x.weighted.capacity x.weighted.weight (fun v t => α v.1 t.1) := by
  have hps_lt : ∀ v ∈ splitCostInputNonterminals x, v < x.n := fun v hv =>
    List.mem_range.mp (List.mem_filter.mp hv).left
  have hts_lt : ∀ t ∈ x.terminals, t < x.n := hx.isValid.data.terminals_lt
  have hsum_ts : ∀ v : Fin x.n,
      (x.terminals.map (α v.1)).sum = ∑ t ∈ x.weighted.terminalSet, α v.1 t.1 := fun v =>
    (sum_filter_fin_eq_list_map hx.isValid.data.terminals_nodup hts_lt (α v.1)).symm
  constructor
  · intro h
    refine ⟨fun v hv => ?_, fun v hv t ht hpos => ?_, fun t ht => ?_⟩
    · have hv_nt : v.1 ∉ x.terminals := fun hm => hv (mem_weighted_terminalSet_iff.mpr hm)
      have hvp : v.1 ∈ splitCostInputNonterminals x :=
        List.mem_filter.mpr ⟨List.mem_range.mpr v.isLt, decide_eq_true hv_nt⟩
      rw [← hsum_ts v]; exact h.row_sum v.1 hvp
    · have hv_nt : v.1 ∉ x.terminals := fun hm => hv (mem_weighted_terminalSet_iff.mpr hm)
      have hvp : v.1 ∈ splitCostInputNonterminals x :=
        List.mem_filter.mpr ⟨List.mem_range.mpr v.isLt, decide_eq_true hv_nt⟩
      have htt : t.1 ∈ x.terminals := mem_weighted_terminalSet_iff.mp ht
      exact (hess_iff v t hv_nt).mp (h.mem_ess v.1 hvp t.1 htt hpos)
    · have htt : t.1 ∈ x.terminals := mem_weighted_terminalSet_iff.mp ht
      rw [← sum_splitCostInputNonterminals_eq (fun v => α v t.1)]; exact h.col_sum t.1 htt
  · intro h
    refine ⟨fun v hvp => ?_, fun v hvp t htt hpos => ?_, fun t htt => ?_⟩
    · have hvlt := hps_lt v hvp
      have hv_nt : (⟨v, hvlt⟩ : Fin x.weighted.n) ∉ x.weighted.terminalSet := by
        rw [mem_weighted_terminalSet_iff]
        exact decide_eq_true_iff.mp (List.mem_filter.mp hvp).right
      rw [hsum_ts ⟨v, hvlt⟩]; exact h.isSplitAssignment ⟨v, hvlt⟩ hv_nt
    · have hvlt := hps_lt v hvp
      have htlt := hts_lt t htt
      have hv_nt : v ∉ x.terminals := decide_eq_true_iff.mp (List.mem_filter.mp hvp).right
      have hv_notT : (⟨v, hvlt⟩ : Fin x.weighted.n) ∉ x.weighted.terminalSet := by
        rw [mem_weighted_terminalSet_iff]; exact hv_nt
      have htT : (⟨t, htlt⟩ : Fin x.weighted.n) ∈ x.weighted.terminalSet :=
        mem_weighted_terminalSet_iff.mpr htt
      exact (hess_iff ⟨v, hvlt⟩ ⟨t, htlt⟩ hv_nt).mpr
        (h.isEssential ⟨v, hvlt⟩ hv_notT ⟨t, htlt⟩ htT hpos)
    · have htlt := hts_lt t htt
      have htT : (⟨t, htlt⟩ : Fin x.weighted.n) ∈ x.weighted.terminalSet :=
        mem_weighted_terminalSet_iff.mpr htt
      rw [sum_splitCostInputNonterminals_eq (fun v => α v t)]; exact h.sum_le ⟨t, htlt⟩ htT

private theorem splitCostInput_cost_eq {x : SplitCostInput} (hx : x.IsValid) (α : ℕ → ℕ → ℕ) :
    abstractSplitCost (splitCostInputNonterminals x) x.terminals
      (fun v t => (x.costs.getD v []).getD (x.terminals.idxOf t) 0) α =
      x.cost (fun v t => α v.1 t.1) := by
  have hps_nd : (splitCostInputNonterminals x).Nodup := List.nodup_range.filter _
  have hts_nd : x.terminals.Nodup := hx.isValid.data.terminals_nodup
  have hps_lt : ∀ v ∈ splitCostInputNonterminals x, v < x.n := fun v hv =>
    List.mem_range.mp (List.mem_filter.mp hv).left
  have hts_lt : ∀ t ∈ x.terminals, t < x.n := hx.isValid.data.terminals_lt
  unfold abstractSplitCost SplitCostInput.cost
  rw [← sum_filter_fin_eq_list_map (N := x.weighted.n) hps_nd hps_lt]
  refine Finset.sum_congr ?_ fun v _ => ?_
  · ext v
    have hvlt : v.1 < x.n := v.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, splitCostInputNonterminals,
      List.mem_filter, List.mem_range, hvlt, decide_eq_true_eq, Finset.mem_sdiff,
      mem_weighted_terminalSet_iff]
  · rw [← sum_filter_fin_eq_list_map (N := x.weighted.n) hts_nd hts_lt]; rfl

/-- `splitCostInputInstance x ess` is a valid minimum-cost flow instance. -/
theorem splitCostInputInstance_isValid {x : SplitCostInput} (hx : x.IsValid)
    {ess : ℕ → List ℕ}
    (hess_nd : ∀ v ∈ splitCostInputNonterminals x, (ess v).Nodup)
    (hess_sub : ∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v, t ∈ x.terminals) :
    (splitCostInputInstance x ess).IsValid :=
  splitCostFlowInstance_isValid (splitCostInput_netValid hx hess_nd hess_sub)

/-- A correct flow answer for `splitCostInputInstance x ess` is `[0]` iff no flow-essential
split-assignment satisfies the Flow-Essential Split-Assignment Condition for `x`. -/
theorem splitCostInput_answer_eq_zero_iff {x : SplitCostInput} (hx : x.IsValid)
    {ess : ℕ → List ℕ}
    (hess_nd : ∀ v ∈ splitCostInputNonterminals x, (ess v).Nodup)
    (hess_sub : ∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v, t ∈ x.terminals)
    (hess_iff : ∀ v t : Fin x.n, (v : ℕ) ∉ x.terminals →
      ((t : ℕ) ∈ ess v.1 ↔ IsEssential x.weighted.graph x.weighted.terminalSet t v))
    {out : List ℕ} (hout : (splitCostInputInstance x ess).IsCorrectAnswer out) :
    out = [0] ↔
      ¬ SatisfiesSplitAssignmentCondition x.weighted.graph x.weighted.terminalSet
          x.weighted.capacity x.weighted.weight := by
  have hv := splitCostInput_netValid hx hess_nd hess_sub
  rw [splitCostFlowInstance_infeasible_iff hv hout]
  refine not_congr ⟨fun ⟨α, hα⟩ => ⟨fun v t => α v.1 t.1,
    (splitCostInput_witness_iff hx hess_iff α).mp hα⟩, fun ⟨β, hβ⟩ => ?_⟩
  let β' : ℕ → ℕ → ℕ := fun u w =>
    if hu : u < x.n then if hw : w < x.n then β ⟨u, hu⟩ ⟨w, hw⟩ else 0 else 0
  have hβ_eq : (fun v t : Fin x.n => β' v.1 t.1) = β := by
    funext v t; simp only [β', v.isLt, t.isLt, ↓reduceDIte]; rfl
  exact ⟨β', (splitCostInput_witness_iff hx hess_iff β').mpr (hβ_eq ▸ hβ)⟩

/-- **Proposition 3.6** (`SplitCostInput.IsCorrectAnswer`): decoding any correct flow-program
answer on `splitCostInputInstance x ess` produces a correct answer for `SplitCostInput`. -/
theorem splitCostInput_isCorrectAnswer_of_flowAnswer {x : SplitCostInput} (hx : x.IsValid)
    {ess : ℕ → List ℕ}
    (hess_nd : ∀ v ∈ splitCostInputNonterminals x, (ess v).Nodup)
    (hess_sub : ∀ v ∈ splitCostInputNonterminals x, ∀ t ∈ ess v, t ∈ x.terminals)
    (hess_iff : ∀ v t : Fin x.n, (v : ℕ) ∉ x.terminals →
      ((t : ℕ) ∈ ess v.1 ↔ IsEssential x.weighted.graph x.weighted.terminalSet t v))
    {out : List ℕ} (hout : (splitCostInputInstance x ess).IsCorrectAnswer out) :
    x.IsCorrectAnswer (decodedSplitCostOutput x ess out) := by
  have hv := splitCostInput_netValid hx hess_nd hess_sub
  rcases decodeFlowAnswer_of_isCorrectAnswer hout with hinf | ⟨f, hoptf⟩
  · left
    refine ⟨by simp only [decodedSplitCostOutput, hinf.decoded_eq_none], fun ⟨β, hβ⟩ => ?_⟩
    let β' : ℕ → ℕ → ℕ := fun u w =>
      if hu : u < x.n then if hw : w < x.n then β ⟨u, hu⟩ ⟨w, hw⟩ else 0 else 0
    have hβ_eq : (fun v t : Fin x.n => β' v.1 t.1) = β := by
      funext v t; simp only [β', v.isLt, t.isLt, ↓reduceDIte]; rfl
    have habs := (splitCostInput_witness_iff hx hess_iff β').mpr (hβ_eq ▸ hβ)
    obtain ⟨g, hg, _⟩ := exists_feasible_of_abstractSplitWitness hv habs
    exact hinf.infeasible g hg
  · have hdec := hoptf.decoded_eq_some
    right
    obtain ⟨hwit, hopt⟩ := abstractSplitWitness_minCost hv hoptf.isMinCost
    let α : ℕ → ℕ → ℕ :=
      edgeFlowOn (splitCostInputInstance x ess).edges ((List.finRange _).map f)
    refine ⟨fun v t => α v.1 t.1, (splitCostInput_witness_iff hx hess_iff α).mp hwit,
      fun β hβ => ?_, ?_⟩
    · let β' : ℕ → ℕ → ℕ := fun u w =>
        if hu : u < x.n then if hw : w < x.n then β ⟨u, hu⟩ ⟨w, hw⟩ else 0 else 0
      have hβ_eq : (fun v t : Fin x.n => β' v.1 t.1) = β := by
        funext v t; simp only [β', v.isLt, t.isLt, ↓reduceDIte]; rfl
      have habs := (splitCostInput_witness_iff hx hess_iff β').mpr (hβ_eq ▸ hβ)
      rw [← splitCostInput_cost_eq hx α, ← hβ_eq, ← splitCostInput_cost_eq hx β']
      exact hopt β' habs
    · simp only [decodedSplitCostOutput, hdec]
      congr 1
      refine List.flatMap_congr fun v _ => List.flatMap_congr fun t ht => ?_
      have htlt : t < x.n := hx.isValid.data.terminals_lt t ht
      simp only [htlt, ↓reduceDIte, α]

end SplitCostInputLink

section GLWStateLink

private theorem liveState_netValid {S : Algorithm.GLWState} (hS : IsValidWState S)
    {ess : ℕ → List ℕ}
    (hess_nd : ∀ v ∈ S.nonterminals, (ess v).Nodup)
    (hess_sub : ∀ v ∈ S.nonterminals, ∀ t ∈ ess v, t ∈ S.terminals) :
    SplitCostNetValid S.adj.length S.nonterminals S.terminals S.capacities ess where
  ps_nodup := hS.alive_nodup.filter _
  ts_nodup := hS.terminals_nodup
  disj _ hvp htt := (decide_eq_true_iff.mp (List.mem_filter.mp hvp).right) htt
  ps_lt v hvp := hS.alive_lt v (List.mem_filter.mp hvp).left
  ts_lt t htt := hS.alive_lt t (hS.terminals_subset t htt)
  caps_length := hS.capacities_length
  ess_nodup := hess_nd
  ess_subset := hess_sub

private theorem sum_live_nonterm_eq_list {S : Algorithm.GLWState} (hS : IsValidWState S)
    (g : ℕ → ℕ) :
    (∑ v ∈ Finset.univ.filter (· ∉ liveTerminalSet S.adj S.alive S.terminals), g (v.val : ℕ)) =
      (S.nonterminals.map g).sum := by
  have hnd : S.nonterminals.Nodup := hS.alive_nodup.filter _
  rw [← List.sum_toFinset _ hnd]
  refine Finset.sum_bij (fun v _ => (v.val : ℕ)) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, liveTerminalSet] at hv
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨v.property, decide_eq_true hv⟩)
  · intro a _ b _ hab; exact Subtype.ext (Fin.ext hab)
  · intro u hu
    obtain ⟨halive, hnot⟩ := List.mem_filter.mp (List.mem_toFinset.mp hu)
    refine ⟨⟨⟨u, hS.alive_lt u halive⟩, halive⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, liveTerminalSet]
    exact decide_eq_true_iff.mp hnot
  · intro _ _; rfl

private theorem sum_live_term_eq_list {S : Algorithm.GLWState} (hS : IsValidWState S)
    (g : ℕ → ℕ) :
    (∑ t ∈ liveTerminalSet S.adj S.alive S.terminals, g (t.val : ℕ)) = (S.terminals.map g).sum := by
  rw [← List.sum_toFinset _ hS.terminals_nodup]
  refine Finset.sum_bij (fun t _ => (t.val : ℕ)) ?_ ?_ ?_ ?_
  · intro t ht; exact List.mem_toFinset.mpr (Finset.mem_filter.mp ht).right
  · intro a _ b _ hab; exact Subtype.ext (Fin.ext hab)
  · intro u hu
    have huts := List.mem_toFinset.mp hu
    have hlive := hS.terminals_subset u huts
    refine ⟨⟨⟨u, hS.alive_lt u hlive⟩, hlive⟩, ?_, rfl⟩
    simp only [liveTerminalSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact huts
  · intro _ _; rfl

private theorem liveState_witness_iff {S : Algorithm.GLWState} (hS : IsValidWState S)
    {ess : ℕ → List ℕ}
    (hess_iff : ∀ v t : {x : Fin S.adj.length // (x : ℕ) ∈ S.alive},
      (v.val : ℕ) ∉ S.terminals →
      ((t.val : ℕ) ∈ ess (v.val : ℕ) ↔
        IsEssential (liveGraph S.adj S.alive) (liveTerminalSet S.adj S.alive S.terminals) t v))
    (α : ℕ → ℕ → ℕ) :
    AbstractSplitWitness S.nonterminals S.terminals S.capacities
      (fun v => S.weights.getD v 0) ess α ↔
      IsSplitAssignmentWitness (liveGraph S.adj S.alive)
        (liveTerminalSet S.adj S.alive S.terminals)
        (fun v => capacityOf S.terminals S.capacities v.val)
        (fun v => S.weights.getD v.val 0) (fun v t => α (v.val : ℕ) (t.val : ℕ)) := by
  constructor
  · intro h
    refine ⟨fun v hv => ?_, fun v hv t ht hpos => ?_, fun t ht => ?_⟩
    · have hv_nt : (v.val : ℕ) ∉ S.terminals := by
        simpa only [liveTerminalSet, Finset.mem_filter, Finset.mem_univ, true_and] using hv
      rw [sum_live_term_eq_list hS (α (v.val : ℕ))]
      exact h.row_sum (v.val : ℕ) (List.mem_filter.mpr ⟨v.property, decide_eq_true hv_nt⟩)
    · have hv_nt : (v.val : ℕ) ∉ S.terminals := by
        simpa only [liveTerminalSet, Finset.mem_filter, Finset.mem_univ, true_and] using hv
      have htt : (t.val : ℕ) ∈ S.terminals := (Finset.mem_filter.mp ht).right
      exact (hess_iff v t hv_nt).mp
        (h.mem_ess (v.val : ℕ) (List.mem_filter.mpr ⟨v.property, decide_eq_true hv_nt⟩)
          (t.val : ℕ) htt hpos)
    · have htt : (t.val : ℕ) ∈ S.terminals := (Finset.mem_filter.mp ht).right
      rw [sum_live_nonterm_eq_list hS (fun v => α v (t.val : ℕ))]
      exact h.col_sum (t.val : ℕ) htt
  · intro h
    refine ⟨fun v hvp => ?_, fun v hvp t htt hpos => ?_, fun t htt => ?_⟩
    · obtain ⟨halive, hnt⟩ := List.mem_filter.mp hvp
      let vL : {x : Fin S.adj.length // (x : ℕ) ∈ S.alive} := ⟨⟨v, hS.alive_lt v halive⟩, halive⟩
      have hv_not : vL ∉ liveTerminalSet S.adj S.alive S.terminals := by
        simpa only [liveTerminalSet, Finset.mem_filter, Finset.mem_univ, true_and, vL] using
          decide_eq_true_iff.mp hnt
      rw [← sum_live_term_eq_list hS (α v)]
      exact h.isSplitAssignment vL hv_not
    · obtain ⟨halive, hnt⟩ := List.mem_filter.mp hvp
      have htlive := hS.terminals_subset t htt
      let vL : {x : Fin S.adj.length // (x : ℕ) ∈ S.alive} := ⟨⟨v, hS.alive_lt v halive⟩, halive⟩
      let tL : {x : Fin S.adj.length // (x : ℕ) ∈ S.alive} := ⟨⟨t, hS.alive_lt t htlive⟩, htlive⟩
      have hv_nt : v ∉ S.terminals := decide_eq_true_iff.mp hnt
      have hv_not : vL ∉ liveTerminalSet S.adj S.alive S.terminals := by
        simpa only [liveTerminalSet, Finset.mem_filter, Finset.mem_univ, true_and, vL] using hv_nt
      have ht_mem : tL ∈ liveTerminalSet S.adj S.alive S.terminals :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, htt⟩
      exact (hess_iff vL tL hv_nt).mpr (h.isEssential vL hv_not tL ht_mem hpos)
    · have htlive := hS.terminals_subset t htt
      let tL : {x : Fin S.adj.length // (x : ℕ) ∈ S.alive} := ⟨⟨t, hS.alive_lt t htlive⟩, htlive⟩
      have ht_mem : tL ∈ liveTerminalSet S.adj S.alive S.terminals :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, htt⟩
      rw [← sum_live_nonterm_eq_list hS (fun v => α v t)]
      exact h.sum_le tL ht_mem

private theorem liveState_cost_eq {S : Algorithm.GLWState} (hS : IsValidWState S)
    (crt α : ℕ → ℕ → ℕ) :
    abstractSplitCost S.nonterminals S.terminals crt α =
      splitAssignmentCost (liveTerminalSet S.adj S.alive S.terminals)
        (fun v t => crt (v.val : ℕ) (t.val : ℕ)) (fun v t => α (v.val : ℕ) (t.val : ℕ)) := by
  unfold abstractSplitCost splitAssignmentCost
  rw [← sum_live_nonterm_eq_list hS]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← sum_live_term_eq_list hS]

/-- `splitCostLiveInstance S crt ess` is a valid minimum-cost flow instance. -/
theorem splitCostLiveInstance_isValid {S : Algorithm.GLWState} (hS : IsValidWState S)
    (crt : ℕ → ℕ → ℕ) {ess : ℕ → List ℕ}
    (hess_nd : ∀ v ∈ S.nonterminals, (ess v).Nodup)
    (hess_sub : ∀ v ∈ S.nonterminals, ∀ t ∈ ess v, t ∈ S.terminals) :
    (splitCostLiveInstance S crt ess).IsValid :=
  splitCostFlowInstance_isValid (liveState_netValid hS hess_nd hess_sub)

/-- Decoding any correct flow-program answer on `splitCostLiveInstance S crt ess` satisfies
`MinCostSplitAssignmentResultSpec S crt`. -/
theorem splitCostLive_resultSpec {S : Algorithm.GLWState} (hS : IsValidWState S)
    (crt : ℕ → ℕ → ℕ) {ess : ℕ → List ℕ}
    (hess_nd : ∀ v ∈ S.nonterminals, (ess v).Nodup)
    (hess_sub : ∀ v ∈ S.nonterminals, ∀ t ∈ ess v, t ∈ S.terminals)
    (hess_iff : ∀ v t : {x : Fin S.adj.length // (x : ℕ) ∈ S.alive},
      (v.val : ℕ) ∉ S.terminals →
      ((t.val : ℕ) ∈ ess (v.val : ℕ) ↔
        IsEssential (liveGraph S.adj S.alive) (liveTerminalSet S.adj S.alive S.terminals) t v))
    {out : List ℕ} (hout : (splitCostLiveInstance S crt ess).IsCorrectAnswer out) :
    MinCostSplitAssignmentResultSpec S crt
      ((decodeFlowAnswer (splitCostLiveInstance S crt ess) out).map fun vals =>
        splitMatrixOfFlow S.adj.length S.nonterminals S.terminals S.capacities
          (fun v => S.weights.getD v 0) crt ess vals) := by
  have hv := liveState_netValid hS hess_nd hess_sub
  rcases decodeFlowAnswer_of_isCorrectAnswer hout with hinf | ⟨f, hoptf⟩
  · rw [hinf.decoded_eq_none, Option.map_none]
    refine ⟨(fun _ h => by cases h), (fun _ h => by cases h), ?_⟩
    refine ⟨fun _ ⟨β, hβ⟩ => ?_, fun _ => rfl⟩
    let β' : ℕ → ℕ → ℕ := fun u w =>
      if hu : u < S.adj.length then
        if hua : u ∈ S.alive then
          if hw : w < S.adj.length then
            if hwa : w ∈ S.alive then β ⟨⟨u, hu⟩, hua⟩ ⟨⟨w, hw⟩, hwa⟩ else 0
          else 0
        else 0
      else 0
    have hβ_eq : (fun v t : {x : Fin S.adj.length // (x : ℕ) ∈ S.alive} =>
        β' (v.val : ℕ) (t.val : ℕ)) = β := by
      funext v t; simp only [β', v.val.isLt, v.property, t.val.isLt, t.property, ↓reduceDIte]
    have habs := (liveState_witness_iff hS hess_iff β').mpr (hβ_eq ▸ hβ)
    obtain ⟨g, hg, _⟩ := exists_feasible_of_abstractSplitWitness hv habs
    exact hinf.infeasible g hg
  · rw [hoptf.decoded_eq_some, Option.map_some]
    obtain ⟨hwit, hopt⟩ := abstractSplitWitness_minCost hv hoptf.isMinCost
    let α : ℕ → ℕ → ℕ :=
      edgeFlowOn (splitCostLiveInstance S crt ess).edges ((List.finRange _).map f)
    have hmat_eq : (fun v t : {x : Fin S.adj.length // (x : ℕ) ∈ S.alive} =>
        entry (splitMatrixOfFlow S.adj.length S.nonterminals S.terminals S.capacities
          (fun v => S.weights.getD v 0) crt ess ((List.finRange _).map f))
          (v.val : ℕ) (t.val : ℕ)) =
        fun v t => α (v.val : ℕ) (t.val : ℕ) := by
      funext v t; exact entry_splitMatrixOfFlow _ v.val.isLt t.val.isLt
    refine ⟨fun M hM => ?_, fun M hM => ?_, ?_⟩
    · cases hM; exact splitMatrixOfFlow_shape _
    · cases hM
      rw [hmat_eq]
      refine ⟨(liveState_witness_iff hS hess_iff α).mp hwit, fun β hβ => ?_⟩
      let β' : ℕ → ℕ → ℕ := fun u w =>
        if hu : u < S.adj.length then
          if hua : u ∈ S.alive then
            if hw : w < S.adj.length then
              if hwa : w ∈ S.alive then β ⟨⟨u, hu⟩, hua⟩ ⟨⟨w, hw⟩, hwa⟩ else 0
            else 0
          else 0
        else 0
      have hβ_eq : (fun v t : {x : Fin S.adj.length // (x : ℕ) ∈ S.alive} =>
          β' (v.val : ℕ) (t.val : ℕ)) = β := by
        funext v t; simp only [β', v.val.isLt, v.property, t.val.isLt, t.property, ↓reduceDIte]
      have habs := (liveState_witness_iff hS hess_iff β').mpr (hβ_eq ▸ hβ)
      rw [← liveState_cost_eq hS crt α, ← hβ_eq, ← liveState_cost_eq hS crt β']
      exact hopt β' habs
    · exact ⟨(fun h => by cases h),
        fun hno => absurd ⟨_, (liveState_witness_iff hS hess_iff α).mp hwit⟩ hno⟩

/-- `flowEssentialOracle F` satisfies `IsEssentialListOracle`. -/
theorem flowEssentialOracle_isEssentialListOracle (F : FlowOracle) :
    IsEssentialListOracle (flowEssentialOracle F) := by
  have hdec_eq : ∀ {adj : List (List ℕ)} {ts : List ℕ} {v : ℕ},
      (∀ row ∈ adj, ∀ u ∈ row, u < adj.length) →
      (∀ u ∈ ts, u < adj.length) → v < adj.length →
      ∃ f : Fin (essentialFlowInstance adj ts v).m → ℤ,
        (essentialFlowInstance adj ts v).IsMinCostFlow (fun j => (f j : ℝ)) ∧
        flowEssentialOracle F adj ts v =
          essentialTerminalsOfFlow adj ts v ((List.finRange _).map f) := by
    intro adj ts v hadj hts_lt hv
    have hval := essentialFlowInstance_isValid hadj hts_lt hv
    obtain ⟨f, hmin, hout⟩ :=
      essentialFlowInstance_answer_exists_minCostFlow (F.answer_isCorrect hval)
    refine ⟨f, hmin, ?_⟩
    unfold flowEssentialOracle
    dsimp only
    rw [hout, decodeFlowAnswer_encoded]
  refine ⟨fun hadj _ hts_lt hts_nd hv _ => ?_, fun hadj _ hts_lt _ hv _ t ht => ?_,
    fun {adj ts v t} hadj hterm hts_lt _ hv => ?_⟩
  · obtain ⟨f, _, heq⟩ := hdec_eq hadj hts_lt hv
    rw [heq]; exact hts_nd.filter _
  · obtain ⟨f, _, heq⟩ := hdec_eq hadj hts_lt hv
    rw [heq] at ht; exact (List.mem_filter.mp ht).left
  · obtain ⟨f, hmin, heq⟩ := hdec_eq hadj hts_lt v.isLt
    rw [heq]
    exact mem_essentialTerminalsOfFlow_iff hadj hterm hts_lt hv f hmin

/-- The decoded split-assignment oracle `flowSplitAssignmentOracle F ess` satisfies
`IsSplitAssignmentOracle` for any essential-terminals oracle `ess` meeting `IsEssentialListOracle`.
-/
theorem flowSplitAssignmentOracle_isSplitAssignmentOracle (F : FlowOracle)
    {ess : List (List ℕ) → List ℕ → ℕ → List ℕ} (hess : IsEssentialListOracle ess) :
    IsSplitAssignmentOracle (flowSplitAssignmentOracle F ess) := by
  intro S hS crt _
  have hadj : ∀ row ∈ S.adj, ∀ u ∈ row, u < S.adj.length := fun row hrow u hu =>
    hS.alive_lt u (hS.isLiveAdj.mem_live row hrow u hu)
  have hts_lt : ∀ u ∈ S.terminals, u < S.adj.length := fun u hu =>
    hS.alive_lt u (hS.terminals_subset u hu)
  have hess_nd : ∀ v ∈ S.nonterminals, (ess S.adj S.terminals v).Nodup := fun v hv => by
    obtain ⟨halive, hnt⟩ := List.mem_filter.mp hv
    exact hess.nodup hadj hS.terminals_empty hts_lt hS.terminals_nodup (hS.alive_lt v halive)
      (decide_eq_true_iff.mp hnt)
  have hess_sub : ∀ v ∈ S.nonterminals, ∀ t ∈ ess S.adj S.terminals v, t ∈ S.terminals :=
    fun v hv t ht => by
      obtain ⟨halive, hnt⟩ := List.mem_filter.mp hv
      exact hess.subset hadj hS.terminals_empty hts_lt hS.terminals_nodup (hS.alive_lt v halive)
        (decide_eq_true_iff.mp hnt) t ht
  have hess_iff : ∀ v t : {x : Fin S.adj.length // (x : ℕ) ∈ S.alive},
      (v.val : ℕ) ∉ S.terminals →
      ((t.val : ℕ) ∈ ess S.adj S.terminals (v.val : ℕ) ↔
        IsEssential (liveGraph S.adj S.alive) (liveTerminalSet S.adj S.alive S.terminals) t v) :=
    fun v t hv_nt => by
      rw [hess.mem_iff hadj hS.terminals_empty hts_lt hS.terminals_nodup hv_nt,
        isEssential_liveGraph_iff hS.isLiveAdj hS.terminals_subset t v]
  have hvalid := splitCostLiveInstance_isValid hS crt hess_nd hess_sub
  exact splitCostLive_resultSpec hS crt hess_nd hess_sub hess_iff (F.answer_isCorrect hvalid)

end GLWStateLink

end Papers.arxiv_2608_30945.RAM

end
