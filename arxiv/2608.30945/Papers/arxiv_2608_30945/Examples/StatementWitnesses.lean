/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Statement.RunningTime

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Papers.arxiv_2608_30945.Cuts.Basic
import Papers.arxiv_2608_30945.Cuts.Essential
import Papers.arxiv_2608_30945.DAG.Structure
import Papers.arxiv_2608_30945.Unweighted.PathFamily

/-!
# Non-vacuity examples for running-time and flow statements

Small, non-degenerate instances witnessing that the hypotheses and answer predicates of
`Statement/RunningTime.lean`, `Statement/MinCostFlow.lean`, and multi-terminal `Corollary 6.1`
(`Statement/Main.lean`) are simultaneously satisfiable:

* `essentialInput_nonvacuous`: a 4-vertex, 2-terminal `EssentialInput` with vertex `1` having
  strictly one essential terminal (`[3]`) out of `[2, 3]`.
* `splitCostInput_nonvacuous`: a 4-vertex, 2-terminal `SplitCostInput` with unequal weights
  `[3, 1]` and non-trivial costs `crt ≤ 4`, together with a certified optimal answer.
* `minCostFlow_feasible_nonvacuous` and `minCostFlow_infeasible_nonvacuous`: feasible and
  infeasible `MinCostFlow.Instance` witnesses for `Statement/MinCostFlow.lean`.
* `corollary61_multiTerminal_nonvacuous`: a 4-vertex, 2-terminal `2`-`T`-connected DAG witnessing
  `Corollary61Hypotheses`.

## References

* [BCKLPPSS23] J. van den Brand, L. Chen, R. Kyng, Y. P. Liu, R. Peng, M. Probst Gutenberg,
  S. Sachdeva, A. Sidford, *A Deterministic Almost-Linear Time Algorithm for Minimum-Cost Flow*,
  FOCS 2023; arXiv:2309.16629v1.
* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

/-! ### Shared 4-vertex digraph for Propositions 3.2 and 3.6 -/

/-- Four-vertex digraph `0 → 1, 2`, `1 → 3` with sink terminals `2, 3`. -/
private abbrev exAdj : List (List ℕ) := [[1, 2], [3], [], []]

/-- Terminal list `[2, 3]` for `exAdj`. -/
private abbrev exTerms : List ℕ := [2, 3]

/-- Cut `({0, 2}, {3}, {1})` separating vertex `1` from `{2, 3}` in `graphOf exAdj`. -/
private abbrev exCut1 : Cut (Fin 4) := ⟨{0, 2}, {3}, {1}⟩

/-- `exCut1` separates vertex `1` from `{2, 3}` in `graphOf exAdj`. -/
private theorem exCut1_separates :
    exCut1.Separates (graphOf exAdj) (terminalSetOf 4 exTerms) 1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by dsimp only [graphOf]; decide⟩

/-- The two-edge path `[0, 1, 3]` is a terminal path from `0` to `3` in `graphOf exAdj`. -/
private theorem exPath_013 :
    IsTerminalPath (graphOf exAdj) (terminalSetOf 4 exTerms) 0 3 [0, 1, 3] := by
  refine ⟨by decide, ⟨by decide, rfl, rfl, ?_⟩, ?_⟩
  · exact List.isChain_cons_cons.mpr ⟨by dsimp only [graphOf]; decide,
      List.isChain_cons_cons.mpr ⟨by dsimp only [graphOf]; decide, List.isChain_singleton 3⟩⟩
  · intro x hx
    have hdrop : ([0, 1, 3] : List (Fin 4)).dropLast = [0, 1] := rfl
    rw [hdrop] at hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · decide
    · rcases List.mem_cons.mp hx' with rfl | hnil
      · decide
      · exact absurd hnil List.not_mem_nil

/-- Vertex `0` has terminal connectivity `2` in `graphOf exAdj`. -/
private theorem ex_conn_zero :
    terminalConnectivity (graphOf exAdj) (terminalSetOf 4 exTerms) 0 = 2 := by
  have hp0 : IsTerminalPath (graphOf exAdj) (terminalSetOf 4 exTerms) 0 2 [0, 2] :=
    isTerminalPath_pair (by decide) (by decide) (by dsimp only [graphOf]; decide)
  let P : Fin 2 → List (Fin 4) := fun i => match i with | ⟨0, _⟩ => [0, 2] | ⟨1, _⟩ => [0, 1, 3]
  have hP : IsDisjointTerminalPaths (graphOf exAdj) (terminalSetOf 4 exTerms) 0 P := by
    refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij x hxi hxj => ?_⟩
    · fin_cases i
      · exact ⟨2, hp0⟩
      · exact ⟨3, exPath_013⟩
    · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · revert x hxi hxj; decide
      · revert x hxi hxj; decide
      · exact absurd rfl hij
  have hcard : (terminalSetOf 4 exTerms).card = 2 := by decide
  exact le_antisymm (hcard ▸ terminalConnectivity_le_card_terminals _ _ _)
    hP.le_terminalConnectivity

/-- Both terminals `2` and `3` are essential for vertex `0` in `graphOf exAdj`. -/
private theorem ex_essential_zero {t : Fin 4} (ht : t ∈ terminalSetOf 4 exTerms) :
    IsEssential (graphOf exAdj) (terminalSetOf 4 exTerms) t 0 := by
  have hle := terminalConnectivity_le_card_terminals
    (removeVertex (graphOf exAdj) t) ((terminalSetOf 4 exTerms).erase t) 0
  have hge := terminalConnectivity_le_removeVertex_add_one
    (graphOf exAdj) (terminalSetOf 4 exTerms) (by decide : (0 : Fin 4) ∉ terminalSetOf 4 exTerms) ht
  have hcard := Finset.card_erase_add_one ht
  have hcard2 : (terminalSetOf 4 exTerms).card = 2 := by decide
  have hconn := ex_conn_zero
  exact ⟨by decide, ht, by omega⟩

/-- Terminal `3` is essential for vertex `1` in `graphOf exAdj`. -/
private theorem ex_essential_one_three :
    IsEssential (graphOf exAdj) (terminalSetOf 4 exTerms) 3 1 := by
  have hp : IsTerminalPath (graphOf exAdj) (terminalSetOf 4 exTerms) 1 3 [1, 3] :=
    isTerminalPath_pair (by decide) (by decide) (by dsimp only [graphOf]; decide)
  have hP : IsDisjointTerminalPaths (graphOf exAdj) (terminalSetOf 4 exTerms) 1
      (fun _ : Fin 1 => [1, 3]) :=
    ⟨fun _ => ⟨3, hp⟩, fun i j hij => absurd (Subsingleton.elim i j) hij,
      fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  have hge : 1 ≤ terminalConnectivity (graphOf exAdj) (terminalSetOf 4 exTerms) 1 :=
    hP.le_terminalConnectivity
  have hle := terminalConnectivity_le_cut_size exCut1_separates
  have hsize : exCut1.size = 1 := by decide
  have hmin : exCut1.IsMinCut (graphOf exAdj) (terminalSetOf 4 exTerms) 1 :=
    ⟨exCut1_separates, by omega⟩
  exact isEssential_of_mem_minCut_S hp.mem_terminals hmin (by decide)

/-- Terminal `2` is not essential for vertex `1` in `graphOf exAdj` (removing `2` leaves the path
`[1, 3]` intact, keeping connectivity `1`). -/
private theorem ex_not_essential_one_two :
    ¬ IsEssential (graphOf exAdj) (terminalSetOf 4 exTerms) 2 1 := by
  intro hess
  have hle := terminalConnectivity_le_cut_size exCut1_separates
  have hsize : exCut1.size = 1 := by decide
  have hp : IsTerminalPath (removeVertex (graphOf exAdj) 2)
      ((terminalSetOf 4 exTerms).erase 2) 1 3 [1, 3] :=
    isTerminalPath_pair (by decide) (by decide)
      ⟨by dsimp only [graphOf]; decide, by decide, by decide⟩
  have hP : IsDisjointTerminalPaths (removeVertex (graphOf exAdj) 2)
      ((terminalSetOf 4 exTerms).erase 2) 1 (fun _ : Fin 1 => [1, 3]) :=
    ⟨fun _ => ⟨3, hp⟩, fun i j hij => absurd (Subsingleton.elim i j) hij,
      fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  have hge := hP.le_terminalConnectivity
  have hconn := hess.connectivity_eq
  omega

/-! ### Proposition 3.2 (`EssentialInput`) non-vacuity -/

/-- Four-vertex, 2-terminal `EssentialInput` querying vertex `1` in `exAdj`. -/
private abbrev exEssentialInput : EssentialInput where
  adj := exAdj
  terminals := exTerms
  vertex := 1

/-- Non-vacuity witness for Proposition 3.2 (`EssentialInput.IsValid` and
`EssentialInput.IsEssentialList`): in a 4-vertex, 2-terminal graph, vertex `1` has `[3]` as its
exact list of essential terminals. -/
theorem essentialInput_nonvacuous :
    ∃ x : EssentialInput, x.IsValid ∧ x.IsEssentialList [3] := by
  refine ⟨exEssentialInput, ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, ?_⟩⟩
  intro t v hv
  have hv1 : v = 1 := Fin.ext hv
  subst hv1
  fin_cases t
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h.mem (by decide)⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h.mem (by decide)⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h ex_not_essential_one_two⟩
  · exact ⟨fun _ => ex_essential_one_three, fun _ => by decide⟩

/-! ### Proposition 3.6 (`SplitCostInput`) non-vacuity -/

/-- Four-vertex, 2-terminal `SplitCostInput` with weights `[3, 1]` and capacities `[2, 2]`,
forcing vertex `0` to send `2` units to terminal `2` and `1` unit to terminal `3`. -/
private abbrev exSplitCostInput : SplitCostInput where
  adj := exAdj
  terminals := exTerms
  capacities := [2, 2]
  weights := [3, 1, 0, 0]
  costs := [[1, 2], [0, 1], [0, 0], [0, 0]]

/-- The unique feasible split-assignment for `exSplitCostInput`. -/
private abbrev exSplitAlpha (v t : Fin 4) : ℕ :=
  if v = 0 ∧ t = 2 then 2
  else if v = 0 ∧ t = 3 then 1
  else if v = 1 ∧ t = 3 then 1
  else 0

/-- `exSplitAlpha` is a valid flow-essential split-assignment for `exSplitCostInput`. -/
private theorem exSplitAlpha_witness :
    IsSplitAssignmentWitness exSplitCostInput.weighted.graph
      exSplitCostInput.weighted.terminalSet exSplitCostInput.weighted.capacity
      exSplitCostInput.weighted.weight exSplitAlpha := by
  refine ⟨fun v hv => ?_, fun v hv t ht hpos => ?_, fun t ht => ?_⟩
  · fin_cases v <;> revert hv <;> decide
  · fin_cases v <;> fin_cases t
    · exact absurd hpos (by decide)
    · exact absurd hpos (by decide)
    · exact ex_essential_zero ht
    · exact ex_essential_zero ht
    · exact absurd hpos (by decide)
    · exact absurd hpos (by decide)
    · exact absurd hpos (by decide)
    · exact ex_essential_one_three
    · exact absurd (by decide) hv
    · exact absurd (by decide) hv
    · exact absurd (by decide) hv
    · exact absurd (by decide) hv
    · exact absurd (by decide) hv
    · exact absurd (by decide) hv
    · exact absurd (by decide) hv
    · exact absurd (by decide) hv
  · fin_cases t <;> revert ht <;> decide

/-- The underlying weighted instance of `exSplitCostInput`, as an `abbrev` so `n = 4` reduces. -/
private abbrev exSplitWeighted : WeightedInstance where
  adj := exAdj
  terminals := exTerms
  capacities := [2, 2]
  weights := [3, 1, 0, 0]

/-- Every feasible split-assignment `β` for `exSplitCostInput` has cost at least
`exSplitCostInput.cost exSplitAlpha = 5`. -/
private theorem exSplitAlpha_optimal (β : Fin 4 → Fin 4 → ℕ)
    (hβ : IsSplitAssignmentWitness exSplitWeighted.graph exSplitWeighted.terminalSet
      exSplitWeighted.capacity exSplitWeighted.weight β) :
    exSplitCostInput.cost exSplitAlpha ≤ exSplitCostInput.cost β := by
  have h12 : β 1 2 = 0 := by
    by_contra hne
    exact ex_not_essential_one_two (hβ.isEssential 1 (by decide) 2 (by decide)
      (Nat.pos_of_ne_zero hne))
  have hT : exSplitWeighted.terminalSet = ({2, 3} : Finset (Fin 4)) := by decide
  have hNT : Finset.univ.filter (· ∉ exSplitWeighted.terminalSet) = ({0, 1} : Finset (Fin 4)) := by
    decide
  have hNT' : Finset.univ \ exSplitWeighted.terminalSet = ({0, 1} : Finset (Fin 4)) := by decide
  have hw0 : β 0 2 + β 0 3 = 3 := by
    have h := hβ.isSplitAssignment 0 (by decide)
    rw [hT, Finset.sum_pair (by decide)] at h
    exact h
  have hw1 : β 1 2 + β 1 3 = 1 := by
    have h := hβ.isSplitAssignment 1 (by decide)
    rw [hT, Finset.sum_pair (by decide)] at h
    exact h
  have hc2 : β 0 2 + β 1 2 ≤ 2 := by
    have h := hβ.sum_le 2 (by decide)
    rw [hNT, Finset.sum_pair (by decide)] at h
    exact h
  have hcost_α : exSplitCostInput.cost exSplitAlpha = 5 := by decide
  have hcost_β : exSplitCostInput.cost β = β 0 2 * 1 + β 0 3 * 2 + (β 1 2 * 0 + β 1 3 * 1) := by
    have heq : exSplitCostInput.cost β =
        ∑ v ∈ Finset.univ \ exSplitWeighted.terminalSet,
          ∑ t ∈ exSplitWeighted.terminalSet, β v t * exSplitCostInput.crt v t := rfl
    rw [heq, hNT', hT, Finset.sum_pair (by decide),
      Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    rfl
  omega

/-- Non-vacuity witness for Proposition 3.6 (`SplitCostInput.IsValid` and
`SplitCostInput.IsCorrectAnswer`): a 4-vertex, 2-terminal weighted instance with valid costs
`crt ≤ 4` and an explicitly certified minimum-cost split-assignment answer. -/
theorem splitCostInput_nonvacuous :
    ∃ x : SplitCostInput, x.IsValid ∧ ∃ out, x.IsCorrectAnswer out := by
  have hpos : HasPositiveWeights exSplitCostInput.weighted := by
    intro v hv; fin_cases v <;> revert hv <;> decide
  have hfits : WeightFitsCapacity exSplitCostInput.weighted := by
    dsimp only [WeightFitsCapacity]; decide
  have hcrt : ∀ v t : Fin 4, IsEssential exSplitCostInput.weighted.graph
      exSplitCostInput.weighted.terminalSet t v → exSplitCostInput.crt v t ≤ 4 := by
    intro v t _; fin_cases v <;> fin_cases t <;> decide
  refine ⟨exSplitCostInput,
    ⟨⟨⟨by decide, by decide, by decide, rfl⟩, rfl⟩, by decide, hpos, hfits, rfl, by decide, hcrt⟩,
    _, Or.inr ⟨exSplitAlpha, exSplitAlpha_witness, exSplitAlpha_optimal, rfl⟩⟩

/-! ### `[BCKLPPSS23]` minimum-cost flow (`MinCostFlow.Instance`) non-vacuity -/

/-- A 2-vertex, 1-edge feasible minimum-cost flow instance routing `1` unit from `0` to `1`. -/
private abbrev exFlowFeasible : MinCostFlow.Instance where
  n := 2
  edges := [⟨0, 1, 0, 2, 3⟩]
  demand := [1, -1]

/-- The unique edge index `0` of `exFlowFeasible`. -/
private theorem exFlowFeasible_fin_eq (j : Fin exFlowFeasible.m) : j = ⟨0, by decide⟩ :=
  Fin.ext (by have := j.isLt; have hm : exFlowFeasible.m = 1 := rfl; omega)

/-- The unique edge of `exFlowFeasible`. -/
private theorem exFlowFeasible_edge0 :
    exFlowFeasible.edge ⟨0, by decide⟩ = ⟨0, 1, 0, 2, 3⟩ := rfl

/-- Non-vacuity witness for a feasible `MinCostFlow.Instance` and its exact optimal answer. -/
theorem minCostFlow_feasible_nonvacuous :
    ∃ I : MinCostFlow.Instance, I.IsValid ∧ ∃ out, I.IsCorrectAnswer out := by
  let f : Fin exFlowFeasible.m → ℤ := fun _ => 1
  have hsingle : ∀ (h : Fin exFlowFeasible.m → ℝ), ∑ j, h j = h ⟨0, by decide⟩ := fun h =>
    Finset.sum_eq_single ⟨0, by decide⟩ (fun b _ hb => absurd (exFlowFeasible_fin_eq b) hb)
      (fun hm => absurd (Finset.mem_univ _) hm)
  have hfeas : exFlowFeasible.IsFeasible (fun j => (f j : ℝ)) := by
    refine ⟨fun v => ?_, fun j => ?_⟩
    · rw [hsingle, exFlowFeasible_edge0]
      fin_cases v
      · dsimp only [MinCostFlow.Edge.b, MinCostFlow.Instance.d, exFlowFeasible, f]
        norm_num
      · dsimp only [MinCostFlow.Edge.b, MinCostFlow.Instance.d, exFlowFeasible, f]
        norm_num
    · rw [exFlowFeasible_fin_eq j, exFlowFeasible_edge0]
      dsimp only [f]
      norm_num
  have hmin : exFlowFeasible.IsMinCostFlow (fun j => (f j : ℝ)) := by
    refine ⟨hfeas, fun g hg => ?_⟩
    have hg0 := hg.left 0
    rw [hsingle, exFlowFeasible_edge0] at hg0
    dsimp only [MinCostFlow.Edge.b, MinCostFlow.Instance.d, exFlowFeasible] at hg0
    have hval : g ⟨0, by decide⟩ = 1 := by norm_num at hg0; linarith
    dsimp only [MinCostFlow.Instance.cost]
    rw [hsingle, hsingle, exFlowFeasible_edge0, hval]
    dsimp only [f]
    norm_num
  exact ⟨exFlowFeasible, ⟨by decide, rfl⟩, _, Or.inr ⟨f, hmin, rfl⟩⟩

/-- A 2-vertex, 1-edge infeasible minimum-cost flow instance demanding `2` units across
capacity `1`. -/
private abbrev exFlowInfeasible : MinCostFlow.Instance where
  n := 2
  edges := [⟨0, 1, 0, 1, 1⟩]
  demand := [2, -2]

/-- The unique edge index `0` of `exFlowInfeasible`. -/
private theorem exFlowInfeasible_fin_eq (j : Fin exFlowInfeasible.m) : j = ⟨0, by decide⟩ :=
  Fin.ext (by have := j.isLt; have hm : exFlowInfeasible.m = 1 := rfl; omega)

/-- The unique edge of `exFlowInfeasible`. -/
private theorem exFlowInfeasible_edge0 :
    exFlowInfeasible.edge ⟨0, by decide⟩ = ⟨0, 1, 0, 1, 1⟩ := rfl

/-- Non-vacuity witness for an infeasible `MinCostFlow.Instance` with correct answer `[0]`. -/
theorem minCostFlow_infeasible_nonvacuous :
    ∃ I : MinCostFlow.Instance, I.IsValid ∧ I.IsCorrectAnswer [0] := by
  refine ⟨exFlowInfeasible, ⟨by decide, rfl⟩, Or.inl ⟨rfl, fun g hg => ?_⟩⟩
  have hg0 := hg.left 0
  have hsum : ∑ j : Fin exFlowInfeasible.m, (exFlowInfeasible.edge j).b (0 : Fin 2) * g j =
      (exFlowInfeasible.edge ⟨0, by decide⟩).b (0 : Fin 2) * g ⟨0, by decide⟩ :=
    Finset.sum_eq_single ⟨0, by decide⟩ (fun b _ hb => absurd (exFlowInfeasible_fin_eq b) hb)
      (fun hm => absurd (Finset.mem_univ _) hm)
  rw [hsum, exFlowInfeasible_edge0] at hg0
  have hcap := (hg.right ⟨0, by decide⟩).right
  rw [exFlowInfeasible_edge0] at hcap
  dsimp only [MinCostFlow.Edge.b, MinCostFlow.Instance.d, exFlowInfeasible] at hg0 hcap
  norm_num at hg0 hcap
  linarith

/-! ### Multi-terminal DAG witness for Corollary 6.1 -/

/-- A 4-vertex, 2-terminal `2`-`T`-connected DAG: `0 → 1, 2`, `1 → 2, 3`, `T = {2, 3}`,
`c = [1, 1]`. -/
private abbrev exDAGInstance : Instance where
  adj := [[1, 2], [2, 3], [], []]
  terminals := [2, 3]
  capacities := [1, 1]

/-- Every edge of `exDAGInstance` strictly increases the vertex index, so it is acyclic. -/
private theorem exDAGInstance_acyclic : exDAGInstance.graph.IsAcyclic := by
  have hlt : ∀ u v : Fin 4, exDAGInstance.graph.Adj u v → u.val < v.val := by
    intro u v huv
    dsimp only [Instance.graph, graphOf] at huv
    fin_cases u <;> fin_cases v <;> revert huv <;> decide
  have htrans : ∀ u v : Fin 4, Relation.TransGen exDAGInstance.graph.Adj u v → u.val < v.val := by
    intro u v htr
    induction htr with
    | single h => exact hlt _ _ h
    | tail _ h ih => exact Nat.lt_trans ih (hlt _ _ h)
  intro v hvv
  exact Nat.lt_irrefl v.val (htrans v v hvv)

/-- Non-vacuity witness for Corollary 6.1 with `k = 2` terminals: a 4-vertex `2`-`T`-connected DAG
satisfying `Corollary61Hypotheses`. -/
theorem corollary61_multiTerminal_nonvacuous :
    ∃ I : Instance, Corollary61Hypotheses I ∧ 2 ≤ I.terminals.length := by
  have hcard : exDAGInstance.terminalSet.card = 2 := by decide
  have hkt : IsKTConnected exDAGInstance.graph exDAGInstance.terminalSet 2 := by
    rw [lemma_6_4 exDAGInstance.graph exDAGInstance.terminalSet 2 exDAGInstance_acyclic hcard]
    intro v hv
    have hdeg : ∀ u : Fin 4, u ∉ exDAGInstance.terminalSet →
        2 ≤ (Finset.univ.filter fun w : Fin 4 => (w : ℕ) ∈ exDAGInstance.adj.getD u.val []).card :=
      by intro u hu; fin_cases u <;> revert hu <;> decide
    have hncard : outDegree exDAGInstance.graph v =
        (Finset.univ.filter fun w : Fin 4 => (w : ℕ) ∈ exDAGInstance.adj.getD v.val []).card := by
      rw [outDegree, ← Set.ncard_coe_finset]
      congr 1
      ext w
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        Instance.graph, graphOf]
    rw [hncard]
    exact hdeg v hv
  exact ⟨exDAGInstance,
    ⟨⟨by decide, by decide, by decide, rfl⟩, exDAGInstance_acyclic, hkt, by decide⟩, by decide⟩

end Papers.arxiv_2608_30945

end
