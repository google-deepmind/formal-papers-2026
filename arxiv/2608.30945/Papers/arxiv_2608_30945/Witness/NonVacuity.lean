/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Statement.Main

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Papers.arxiv_2608_30945.Cuts.Basic
import Papers.arxiv_2608_30945.Cuts.Essential
import Papers.arxiv_2608_30945.Unweighted.PathFamily

/-!
# Non-vacuity witnesses for Theorems 1–4 and 6

This file exhibits small, non-degenerate instances satisfying all hypotheses of Theorems 1–4 and 6
simultaneously, showing that `Theorem1Statement`–`Theorem4Statement` and `Theorem6Statement` are
not vacuously true:

* `theorem1_nonvacuous`: a 5-vertex `2`-`T`-connected `Instance` with `∑ c = |V \ T|` and a
  non-terminal having no edge to any terminal.
* `theorem2_nonvacuous`: a 4-vertex `Instance` with `∑ c = |V \ T|` that satisfies the
  Flow-Essential Assignment Condition while failing `2`-`T`-connectivity.
* `theorem3_nonvacuous`: a 4-vertex `2`-`T`-connected `WeightedInstance` with distinct positive
  weights (`w_max = 3 ≥ 2`) and strict inequality `∑ w < ∑ c`.
* `theorem4_nonvacuous`: a 4-vertex `WeightedInstance` with distinct positive weights that is not
  `2`-`T`-connected and satisfies the Flow-Essential Split-Assignment Condition via a witness that
  splits a non-terminal between two terminals.
* `theorem6_nonvacuous`: a 5-vertex `AssignedInstance` whose assignment witnesses
  `IsFlowEssentialAssignment` and assigns a non-terminal to a terminal it has no edge to.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

/-! ### Shared helpers for terminal paths, cuts, and essentiality -/

/-- A two-edge path `[v, u, t]` through a non-terminal `u ≠ v` to a terminal `t` is a terminal
path. -/
private theorem isTerminalPath_three {V : Type*} {G : Digraph V} {T : Finset V} {v u t : V}
    (hv : v ∉ T) (hu : u ∉ T) (ht : t ∈ T) (hvu_ne : v ≠ u)
    (hvu : G.Adj v u) (hut : G.Adj u t) :
    IsTerminalPath G T v t [v, u, t] := by
  have hvt : v ≠ t := fun h => hv (h ▸ ht)
  have hut_ne : u ≠ t := fun h => hu (h ▸ ht)
  refine ⟨ht, ⟨?_, rfl, rfl, ?_⟩, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, hvu_ne, hvt, hut_ne, or_self,
      not_false_eq_true, List.nodup_nil, List.not_mem_nil, and_self]
  · exact List.isChain_cons_cons.mpr ⟨hvu,
      List.isChain_cons_cons.mpr ⟨hut, List.isChain_singleton t⟩⟩
  · intro x hx
    simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil u [t]),
      List.dropLast_cons_of_ne_nil (List.cons_ne_nil t []), List.dropLast_singleton,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hv
    · exact hu

/-- Two terminal paths from `v` to distinct terminals that intersect only at `v` establish
`κ_G(v) = 2` whenever `|T| = 2`. -/
private theorem terminalConnectivity_eq_two {V : Type*} {G : Digraph V} {T : Finset V}
    {v t₀ t₁ : V} {p₀ p₁ : List V} (hcard : T.card = 2)
    (hp₀ : IsTerminalPath G T v t₀ p₀) (hp₁ : IsTerminalPath G T v t₁ p₁)
    (htne : t₀ ≠ t₁) (hdisj : ∀ x ∈ p₀, x ∈ p₁ → x = v) :
    terminalConnectivity G T v = 2 := by
  let P : Fin 2 → List V := fun i => match i with | ⟨0, _⟩ => p₀ | ⟨1, _⟩ => p₁
  have hP : IsDisjointTerminalPaths G T v P := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨t₀, hp₀⟩
      · exact ⟨t₁, hp₁⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · dsimp only [P]
        rw [hp₀.getLast?_eq, hp₁.getLast?_eq]
        exact fun h => htne (Option.some.inj h)
      · dsimp only [P]
        rw [hp₁.getLast?_eq, hp₀.getLast?_eq]
        exact fun h => htne (Option.some.inj h).symm
      · exact absurd rfl hij
    · intro i j hij x hxi hxj
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hdisj x hxi hxj
      · exact hdisj x hxj hxi
      · exact absurd rfl hij
  exact le_antisymm (hcard ▸ terminalConnectivity_le_card_terminals G T v)
    hP.le_terminalConnectivity

/-- A cut separating some non-terminal `v` from `T` with size `< k` refutes `k`-`T`-connectivity. -/
private theorem not_isKTConnected_of_cut {V : Type*} {G : Digraph V} {T : Finset V} {k : ℕ}
    {v : V} {C : Cut V} (hv : v ∉ T) (hC : C.Separates G T v) (hsize : C.size < k) :
    ¬ IsKTConnected G T k := by
  intro hkt
  have hle := terminalConnectivity_le_cut_size hC
  have heq := hkt.right v hv
  omega

/-- When `κ_G(v) = |T|`, every terminal `t ∈ T` is essential for `v`. -/
private theorem isEssential_of_terminalConnectivity_eq_card {V : Type*} [DecidableEq V]
    {G : Digraph V} {T : Finset V} {v t : V} (hv : v ∉ T) (ht : t ∈ T)
    (hκ : terminalConnectivity G T v = T.card) :
    IsEssential G T t v := by
  have hle := terminalConnectivity_le_card_terminals (removeVertex G t) (T.erase t) v
  have hge := terminalConnectivity_le_removeVertex_add_one G T hv ht
  have hcard := Finset.card_erase_add_one ht
  exact ⟨hv, ht, by omega⟩

/-- A terminal path from `v` to `t` together with a cut separating `v` from `T` whose separator is
`{t}` certifies that `t` is essential for `v`. -/
private theorem isEssential_of_single_path_and_cut {V : Type*} [Finite V] [DecidableEq V]
    {G : Digraph V} {T : Finset V} {v t : V} {p : List V} {C : Cut V}
    (hp : IsTerminalPath G T v t p) (hC : C.Separates G T v) (hCS : C.S = {t}) :
    IsEssential G T t v := by
  have hP : IsDisjointTerminalPaths G T v (fun _ : Fin 1 => p) :=
    ⟨fun _ => ⟨t, hp⟩, fun i j hij => absurd (Subsingleton.elim i j) hij,
      fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  have hge : 1 ≤ terminalConnectivity G T v := hP.le_terminalConnectivity
  have hle : terminalConnectivity G T v ≤ 1 := by
    have h := terminalConnectivity_le_cut_size hC
    rw [Cut.size, hCS, Finset.card_singleton] at h
    exact h
  have hmin : C.IsMinCut G T v := by
    refine ⟨hC, ?_⟩
    rw [Cut.size, hCS, Finset.card_singleton]
    omega
  exact isEssential_of_mem_minCut_S hp.mem_terminals hmin
    (by rw [hCS]; exact Finset.mem_singleton_self t)

/-! ### Theorem 1 non-vacuity witness -/

/-- Explicit 5-vertex `2`-`T`-connected instance with terminals `3, 4`, capacities `1, 2`, and
non-terminal `0` having edges only to non-terminals `1, 2`. -/
private abbrev witness1 : Instance where
  adj := [[1, 2], [3, 4], [3, 4], [], []]
  terminals := [3, 4]
  capacities := [1, 2]

/-- `witness1` is `2`-`T`-connected. -/
private theorem witness1_isKTConnected :
    IsKTConnected witness1.graph witness1.terminalSet witness1.terminals.length := by
  have hcard : witness1.terminalSet.card = 2 := by decide
  refine ⟨hcard, fun v hv => ?_⟩
  fin_cases v
  · exact terminalConnectivity_eq_two hcard
      (isTerminalPath_three (v := (0 : Fin 5)) (u := 1) (t := 3)
        (by decide) (by decide) (by decide) (by decide)
        (by dsimp only [Instance.graph, graphOf]; decide)
        (by dsimp only [Instance.graph, graphOf]; decide))
      (isTerminalPath_three (v := (0 : Fin 5)) (u := 2) (t := 4)
        (by decide) (by decide) (by decide) (by decide)
        (by dsimp only [Instance.graph, graphOf]; decide)
        (by dsimp only [Instance.graph, graphOf]; decide))
      (by decide) (by decide)
  · exact terminalConnectivity_eq_two hcard
      (isTerminalPath_pair (v := (1 : Fin 5)) (t := 3) (by decide) (by decide)
        (by dsimp only [Instance.graph, graphOf]; decide))
      (isTerminalPath_pair (v := (1 : Fin 5)) (t := 4) (by decide) (by decide)
        (by dsimp only [Instance.graph, graphOf]; decide))
      (by decide) (by decide)
  · exact terminalConnectivity_eq_two hcard
      (isTerminalPath_pair (v := (2 : Fin 5)) (t := 3) (by decide) (by decide)
        (by dsimp only [Instance.graph, graphOf]; decide))
      (isTerminalPath_pair (v := (2 : Fin 5)) (t := 4) (by decide) (by decide)
        (by dsimp only [Instance.graph, graphOf]; decide))
      (by decide) (by decide)
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv

/-- Non-vacuity witness for Theorem 1: a valid `2`-`T`-connected `Instance` (`k ≥ 2`) with
`∑ c = |V \ T|` and a non-terminal (`0`) having no edge to any terminal. -/
theorem theorem1_nonvacuous :
    ∃ I : Instance,
      I.IsValid ∧
      2 ≤ I.terminals.length ∧
      IsKTConnected I.graph I.terminalSet I.terminals.length ∧
      I.capacities.sum = (Finset.univ \ I.terminalSet).card ∧
      ∃ v, v ∉ I.terminalSet ∧ ∀ t ∈ I.terminalSet, ¬ I.graph.Adj v t := by
  refine ⟨witness1, ⟨by decide, by decide, by decide, rfl⟩, by decide,
    witness1_isKTConnected, by decide, (0 : Fin 5), by decide, ?_⟩
  intro t ht
  dsimp only [Instance.graph, graphOf]
  fin_cases t <;> revert ht <;> decide

/-! ### Shared 4-vertex non-`k`-`T`-connected graph for Theorems 2 and 4 -/

/-- Adjacency lists of the 4-vertex graph `0 → 1, 2`, `1 → 3` with terminals `2, 3`. Vertex `0`
has terminal connectivity `2` (both terminals essential) while vertex `1` has terminal connectivity
`1` (only `3` essential). -/
private abbrev asymAdj : List (List ℕ) := [[1, 2], [3], [], []]

/-- Terminals `[2, 3]` for the 4-vertex graph `asymAdj`. -/
private abbrev asymTerms : List ℕ := [2, 3]

/-- Cut `({0, 2}, {3}, {1})` separating vertex `1` from `{2, 3}` in `graphOf asymAdj`. -/
private abbrev asymCut1 : Cut (Fin 4) := ⟨{0, 2}, {3}, {1}⟩

/-- `asymCut1` separates vertex `1` from `{2, 3}` in `graphOf asymAdj`. -/
private theorem asymCut1_separates :
    asymCut1.Separates (graphOf asymAdj) (terminalSetOf 4 asymTerms) 1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by dsimp only [graphOf]; decide⟩

/-- Vertex `0` has terminal connectivity `2` in `graphOf asymAdj`. -/
private theorem asym_conn_zero :
    terminalConnectivity (graphOf asymAdj) (terminalSetOf 4 asymTerms) 0 = 2 :=
  terminalConnectivity_eq_two (by decide)
    (isTerminalPath_pair (v := (0 : Fin 4)) (t := 2) (by decide) (by decide)
      (by dsimp only [graphOf]; decide))
    (isTerminalPath_three (v := (0 : Fin 4)) (u := 1) (t := 3)
      (by decide) (by decide) (by decide) (by decide)
      (by dsimp only [graphOf]; decide) (by dsimp only [graphOf]; decide))
    (by decide) (by decide)

/-- Both terminals `2` and `3` are essential for vertex `0` in `graphOf asymAdj`. -/
private theorem asym_essential_zero {t : Fin 4} (ht : t ∈ terminalSetOf 4 asymTerms) :
    IsEssential (graphOf asymAdj) (terminalSetOf 4 asymTerms) t 0 :=
  isEssential_of_terminalConnectivity_eq_card (by decide) ht
    (asym_conn_zero.trans (by decide))

/-- Terminal `3` is essential for vertex `1` in `graphOf asymAdj`. -/
private theorem asym_essential_one :
    IsEssential (graphOf asymAdj) (terminalSetOf 4 asymTerms) 3 1 :=
  isEssential_of_single_path_and_cut
    (isTerminalPath_pair (v := (1 : Fin 4)) (t := 3) (by decide) (by decide)
      (by dsimp only [graphOf]; decide))
    asymCut1_separates rfl

/-- `graphOf asymAdj` is not `2`-`T`-connected. -/
private theorem asym_not_isKTConnected :
    ¬ IsKTConnected (graphOf asymAdj) (terminalSetOf 4 asymTerms) 2 :=
  not_isKTConnected_of_cut (v := (1 : Fin 4)) (by decide) asymCut1_separates (by decide)

/-! ### Theorem 2 non-vacuity witness -/

/-- Explicit 4-vertex instance satisfying the Flow-Essential Assignment Condition without being
`2`-`T`-connected. -/
private abbrev witness2 : Instance where
  adj := asymAdj
  terminals := asymTerms
  capacities := [1, 1]

/-- The assignment `0 ↦ 2, 1 ↦ 3` witnesses the Flow-Essential Assignment Condition on
`witness2`. -/
private theorem witness2_feac :
    SatisfiesFlowEssentialAssignmentCondition witness2.graph witness2.terminalSet
      witness2.capacity := by
  let σ : Fin 4 → Fin 4 := fun v => if v = 0 then 2 else 3
  refine ⟨σ, ?_, ?_⟩
  · intro v hv
    fin_cases v
    · exact asym_essential_zero (t := 2) (by decide)
    · exact asym_essential_one
    · exact absurd (by decide) hv
    · exact absurd (by decide) hv
  · intro t ht
    fin_cases t <;> revert ht <;> decide

/-- Non-vacuity witness for Theorem 2: a valid `Instance` with `∑ c = |V \ T|` that satisfies the
Flow-Essential Assignment Condition and is not `k`-`T`-connected. -/
theorem theorem2_nonvacuous :
    ∃ I : Instance,
      I.IsValid ∧
      SatisfiesFlowEssentialAssignmentCondition I.graph I.terminalSet I.capacity ∧
      I.capacities.sum = (Finset.univ \ I.terminalSet).card ∧
      ¬ IsKTConnected I.graph I.terminalSet I.terminals.length :=
  ⟨witness2, ⟨by decide, by decide, by decide, rfl⟩, witness2_feac, by decide,
    asym_not_isKTConnected⟩

/-! ### Theorem 3 non-vacuity witness -/

/-- Explicit 4-vertex `2`-`T`-connected weighted instance with unequal positive weights `1, 3` and
strictly larger total capacity `2 + 3 = 5 > 4`. -/
private abbrev witness3 : WeightedInstance where
  adj := [[1, 2], [2, 3], [], []]
  terminals := [2, 3]
  capacities := [2, 3]
  weights := [1, 3, 0, 0]

/-- `witness3` is `2`-`T`-connected. -/
private theorem witness3_isKTConnected :
    IsKTConnected witness3.graph witness3.terminalSet witness3.terminals.length := by
  have hcard : witness3.terminalSet.card = 2 := by decide
  refine ⟨hcard, fun v hv => ?_⟩
  fin_cases v
  · exact terminalConnectivity_eq_two hcard
      (isTerminalPath_pair (v := (0 : Fin 4)) (t := 2) (by decide) (by decide)
        (by dsimp only [WeightedInstance.graph, graphOf]; decide))
      (isTerminalPath_three (v := (0 : Fin 4)) (u := 1) (t := 3)
        (by decide) (by decide) (by decide) (by decide)
        (by dsimp only [WeightedInstance.graph, graphOf]; decide)
        (by dsimp only [WeightedInstance.graph, graphOf]; decide))
      (by decide) (by decide)
  · exact terminalConnectivity_eq_two hcard
      (isTerminalPath_pair (v := (1 : Fin 4)) (t := 2) (by decide) (by decide)
        (by dsimp only [WeightedInstance.graph, graphOf]; decide))
      (isTerminalPath_pair (v := (1 : Fin 4)) (t := 3) (by decide) (by decide)
        (by dsimp only [WeightedInstance.graph, graphOf]; decide))
      (by decide) (by decide)
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv

/-- Non-vacuity witness for Theorem 3: a valid `2`-`T`-connected `WeightedInstance` (`k ≥ 2`) with
positive non-equal weights (`w_max ≥ 2`) and strict inequality `∑ w < ∑ c`. -/
theorem theorem3_nonvacuous :
    ∃ I : WeightedInstance,
      I.IsValid ∧
      HasPositiveWeights I ∧
      2 ≤ maxWeight I.terminalSet I.weight ∧
      (∃ u v, u ∉ I.terminalSet ∧ v ∉ I.terminalSet ∧ I.weight u ≠ I.weight v) ∧
      WeightFitsCapacity I ∧
      (∑ v ∈ Finset.univ \ I.terminalSet, I.weight v <
        ∑ t ∈ I.terminalSet, I.capacity t) ∧
      2 ≤ I.terminals.length ∧
      IsKTConnected I.graph I.terminalSet I.terminals.length := by
  have hpos : HasPositiveWeights witness3 := by
    intro v hv
    fin_cases v <;> revert hv <;> decide
  have hfits : WeightFitsCapacity witness3 := by
    dsimp only [WeightFitsCapacity]
    decide
  refine ⟨witness3, ⟨⟨by decide, by decide, by decide, rfl⟩, rfl⟩, hpos, by decide,
    ⟨(0 : Fin 4), (1 : Fin 4), by decide, by decide, by decide⟩,
    hfits, by decide, by decide, witness3_isKTConnected⟩

/-! ### Theorem 4 non-vacuity witness -/

/-- Explicit 4-vertex weighted instance on `asymAdj` with unequal positive weights `3, 1` and
capacities `2, 2`, forcing vertex `0` to split its weight between terminals `2` and `3`. -/
private abbrev witness4 : WeightedInstance where
  adj := asymAdj
  terminals := asymTerms
  capacities := [2, 2]
  weights := [3, 1, 0, 0]

/-- Split-assignment sending weight `2` from `0` to `2`, weight `1` from `0` to `3`, and weight `1`
from `1` to `3`. -/
private abbrev witness4Alpha (v t : Fin 4) : ℕ :=
  if v = 0 ∧ t = 2 then 2
  else if v = 0 ∧ t = 3 then 1
  else if v = 1 ∧ t = 3 then 1
  else 0

/-- `witness4Alpha` witnesses the Flow-Essential Split-Assignment Condition for `witness4`. -/
private theorem witness4_splitWitness :
    IsSplitAssignmentWitness witness4.graph witness4.terminalSet witness4.capacity
      witness4.weight witness4Alpha := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    fin_cases v <;> revert hv <;> decide
  · intro v hv t ht hpos
    fin_cases v <;> fin_cases t
    · exact absurd hpos (by decide)
    · exact absurd hpos (by decide)
    · exact asym_essential_zero (t := 2) ht
    · exact asym_essential_zero (t := 3) ht
    · exact absurd hpos (by decide)
    · exact absurd hpos (by decide)
    · exact absurd hpos (by decide)
    · exact asym_essential_one
    · exact absurd (by decide) hv
    · exact absurd (by decide) hv
    · exact absurd (by decide) hv
    · exact absurd (by decide) hv
    · exact absurd (by decide) hv
    · exact absurd (by decide) hv
    · exact absurd (by decide) hv
    · exact absurd (by decide) hv
  · intro t ht
    fin_cases t <;> revert ht <;> decide

/-- Non-vacuity witness for Theorem 4: a valid `WeightedInstance` with positive non-equal weights,
not `k`-`T`-connected, satisfying the Flow-Essential Split-Assignment Condition via a witness that
splits vertex `0` between terminals `2` and `3`. -/
theorem theorem4_nonvacuous :
    ∃ I : WeightedInstance,
      I.IsValid ∧
      HasPositiveWeights I ∧
      (∃ u v, u ∉ I.terminalSet ∧ v ∉ I.terminalSet ∧ I.weight u ≠ I.weight v) ∧
      SatisfiesSplitAssignmentCondition I.graph I.terminalSet I.capacity I.weight ∧
      (∃ α, IsSplitAssignmentWitness I.graph I.terminalSet I.capacity I.weight α ∧
        ∃ v, v ∉ I.terminalSet ∧ ∃ t₁ ∈ I.terminalSet, ∃ t₂ ∈ I.terminalSet,
          t₁ ≠ t₂ ∧ 0 < α v t₁ ∧ 0 < α v t₂) ∧
      ¬ IsKTConnected I.graph I.terminalSet I.terminals.length := by
  have hpos : HasPositiveWeights witness4 := by
    intro v hv
    fin_cases v <;> revert hv <;> decide
  refine ⟨witness4, ⟨⟨by decide, by decide, by decide, rfl⟩, rfl⟩, hpos,
    ⟨(0 : Fin 4), (1 : Fin 4), by decide, by decide, by decide⟩,
    ⟨witness4Alpha, witness4_splitWitness⟩,
    ⟨witness4Alpha, witness4_splitWitness, (0 : Fin 4), by decide, (2 : Fin 4), by decide,
      (3 : Fin 4), by decide, by decide, by decide, by decide⟩,
    asym_not_isKTConnected⟩

/-! ### Theorem 6 non-vacuity witness -/

/-- Explicit 5-vertex assigned instance `0 → 1, 2`, `1 → 3`, `2 → 4` with terminals `3, 4`,
capacities `1, 2`, and assignment `0 ↦ 4, 1 ↦ 3, 2 ↦ 4`, so non-terminal `0` is assigned to
terminal `4` despite having no edge to `4`. -/
private abbrev witness6 : AssignedInstance where
  adj := [[1, 2], [3], [4], [], []]
  terminals := [3, 4]
  capacities := [1, 2]
  assignment := [4, 3, 4, 3, 4]

/-- `witness6.assignmentMap` witnesses `IsFlowEssentialAssignment` for `witness6`. -/
private theorem witness6_isFlowEssentialAssignment :
    IsFlowEssentialAssignment witness6.graph witness6.terminalSet witness6.capacity
      witness6.assignmentMap := by
  have hcard : witness6.terminalSet.card = 2 := by decide
  have hκ0 : terminalConnectivity witness6.graph witness6.terminalSet 0 = 2 :=
    terminalConnectivity_eq_two hcard
      (isTerminalPath_three (v := (0 : Fin 5)) (u := 1) (t := 3)
        (by decide) (by decide) (by decide) (by decide)
        (by dsimp only [AssignedInstance.graph, graphOf]; decide)
        (by dsimp only [AssignedInstance.graph, graphOf]; decide))
      (isTerminalPath_three (v := (0 : Fin 5)) (u := 2) (t := 4)
        (by decide) (by decide) (by decide) (by decide)
        (by dsimp only [AssignedInstance.graph, graphOf]; decide)
        (by dsimp only [AssignedInstance.graph, graphOf]; decide))
      (by decide) (by decide)
  have hcut1 : (⟨{0, 2, 4}, {3}, {1}⟩ : Cut (Fin 5)).Separates
      witness6.graph witness6.terminalSet 1 :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by dsimp only [AssignedInstance.graph, graphOf]; decide⟩
  have hcut2 : (⟨{0, 1, 3}, {4}, {2}⟩ : Cut (Fin 5)).Separates
      witness6.graph witness6.terminalSet 2 :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by dsimp only [AssignedInstance.graph, graphOf]; decide⟩
  refine ⟨?_, ?_⟩
  · intro v hv
    fin_cases v
    · exact isEssential_of_terminalConnectivity_eq_card (by decide) (by decide)
        (hκ0.trans hcard.symm)
    · exact isEssential_of_single_path_and_cut
        (isTerminalPath_pair (v := (1 : Fin 5)) (t := 3) (by decide) (by decide)
          (by dsimp only [AssignedInstance.graph, graphOf]; decide))
        hcut1 rfl
    · exact isEssential_of_single_path_and_cut
        (isTerminalPath_pair (v := (2 : Fin 5)) (t := 4) (by decide) (by decide)
          (by dsimp only [AssignedInstance.graph, graphOf]; decide))
        hcut2 rfl
    · exact absurd (by decide) hv
    · exact absurd (by decide) hv
  · intro t ht
    fin_cases t <;> revert ht <;> decide

/-- Non-vacuity witness for Theorem 6: a valid `AssignedInstance` whose assignment witnesses
`IsFlowEssentialAssignment` and assigns non-terminal `0` to terminal `4`, to which `0` has no
outgoing edge. -/
theorem theorem6_nonvacuous :
    ∃ x : AssignedInstance,
      x.IsValid ∧
      IsFlowEssentialAssignment x.graph x.terminalSet x.capacity x.assignmentMap ∧
      ∃ v, v ∉ x.terminalSet ∧ ¬ x.graph.Adj v (x.assignmentMap v) :=
  ⟨witness6, ⟨⟨by decide, by decide, by decide, rfl⟩, rfl, by decide⟩,
    witness6_isFlowEssentialAssignment, (0 : Fin 5), by decide,
    by dsimp only [AssignedInstance.graph, graphOf]; decide⟩

end Papers.arxiv_2608_30945

end
