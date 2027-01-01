/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Weighted.Contraction
public import Papers.arxiv_2608_30945.Weighted.Rounding
public import Papers.arxiv_2608_30945.Weighted.Shift
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Papers.arxiv_2608_30945.Cuts.Basic
import Papers.arxiv_2608_30945.Unweighted.PathFamily

/-!
# Non-vacuity witnesses for Section 5

Concrete non-degenerate graphs witnessing that the hypotheses of the main Section 5 graph lemmas
can hold simultaneously:

* `nonvacuity_lemma_5_2`: a 3-vertex weighted graph with a pre-terminal of out-degree one,
  satisfying `SatisfiesSplitAssignmentCondition` and admitting an `IsWeightedGLPartition`.
* `nonvacuity_lemma_5_6_and_5_8`: the paper's `k = 2` example from Section 5 (two terminals of
  capacity `1` and one non-terminal of weight `2` adjacent to both), witnessing positive
  capacities, `SatisfiesSplitAssignmentCondition`, `IsMinimalHallDeficient`, and the absence of a
  saturating pre-terminal matching.
* `nonvacuity_matchingWithSecondary`: a 4-vertex bipartite graph witnessing
  `IsMatchingWithSecondary`.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

/-! ### Non-vacuity for Lemma 5.2 and `IsWeightedGLPartition` -/

/-- The 3-vertex graph with unique edge `2 → 0` used for `nonvacuity_lemma_5_2`. -/
private abbrev ex52Graph : Digraph (Fin 3) := ⟨fun a b => a = 2 ∧ b = 0⟩

/-- The terminal set `{0, 1}` on `Fin 3`. -/
private abbrev ex3Terminals : Finset (Fin 3) := {0, 1}

/-- The unique non-terminal in `Fin 3 \ {0, 1}` is `2`. -/
private theorem eq_two_of_not_mem_ex3 {v : Fin 3} (hv : v ∉ ex3Terminals) : v = 2 := by
  fin_cases v
  · exact absurd (by decide : (0 : Fin 3) ∈ ex3Terminals) hv
  · exact absurd (by decide : (1 : Fin 3) ∈ ex3Terminals) hv
  · rfl

/-- In `ex52Graph`, vertex `2` has out-degree one. -/
private theorem ex52_outDegree : outDegree ex52Graph 2 = 1 := by
  have hset : ({x | ex52Graph.Adj 2 x} : Set (Fin 3)) = {0} := by
    ext x
    simp only [Set.mem_ofPred_eq, true_and, Set.mem_singleton_iff]
  rw [outDegree, hset, Set.ncard_singleton]

/-- Witnessing `IsSplitAssignmentWitness` for `ex52Graph`. -/
private theorem ex52_isSplitAssignmentWitness :
    IsSplitAssignmentWitness ex52Graph ex3Terminals
      (fun x => if x = 0 then 3 else 0) (fun _ => 3)
      (fun v t => if v = 2 ∧ t = 0 then 3 else 0) := by
  have hp : (2 : Fin 3) ∈ preTerminals ex52Graph ex3Terminals ex3Terminals :=
    ⟨by decide, 0, by decide, ⟨rfl, rfl⟩⟩
  have hess20 : IsEssential ex52Graph ex3Terminals 0 2 :=
    (isEssential_iff_eq_of_outDegree_one hp ⟨rfl, rfl⟩ ex52_outDegree).mpr rfl
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    rw [eq_two_of_not_mem_ex3 hv]
    decide
  · intro v hv u hu hpos
    have hv2 := eq_two_of_not_mem_ex3 hv
    have hu0 : u = 0 := by
      fin_cases u
      · rfl
      · exfalso; rw [hv2] at hpos; exact absurd hpos (by decide)
      · exact absurd hu (by decide)
    rw [hv2, hu0]
    exact hess20
  · intro u hu
    fin_cases u
    · decide
    · decide
    · exact absurd hu (by decide)

/-- Witnessing `IsWeightedGLPartition` for `ex52Graph`. -/
private theorem ex52_isWeightedGLPartition :
    IsWeightedGLPartition ex52Graph ex3Terminals
      (fun x => if x = 0 then 3 else 0) (fun _ => 3)
      (fun v => if v = 2 then 0 else v) := by
  let part : Fin 3 → Fin 3 := fun v => if v = 2 then 0 else v
  refine ⟨⟨fun v => by fin_cases v <;> decide, ?_, ?_⟩, ?_⟩
  · intro u hu
    fin_cases u
    · rfl
    · rfl
    · exact absurd hu (by decide)
  · intro u hu v hv
    simp only [Set.mem_ofPred_eq] at hv
    fin_cases u
    · fin_cases v
      · exact ⟨[0], ⟨List.nodup_singleton _, rfl, rfl, List.isChain_singleton _⟩,
          fun x hx => by rw [List.mem_singleton] at hx; rw [hx]; decide⟩
      · exact absurd hv (by decide)
      · exact ⟨[2, 0], ⟨by decide, rfl, rfl, List.isChain_pair.mpr ⟨rfl, rfl⟩⟩, fun x hx => by
          rw [List.mem_cons, List.mem_singleton] at hx
          exact hx.elim (fun h => by rw [h]; decide) (fun h => by rw [h]; decide)⟩
    · fin_cases v
      · exact absurd hv (by decide)
      · exact ⟨[1], ⟨List.nodup_singleton _, rfl, rfl, List.isChain_singleton _⟩,
          fun x hx => by rw [List.mem_singleton] at hx; rw [hx]; decide⟩
      · exact absurd hv (by decide)
    · exact absurd hu (by decide)
  · intro u hu
    fin_cases u
    · decide
    · decide
    · exact absurd hu (by decide)

/-- Non-vacuity witness for Lemma 5.2 and `IsWeightedGLPartition` on `Fin 3`:
terminals `{0, 1}`, non-terminal `2` of weight `3` with unique edge `(2, 0)`, capacities
`c(0) = 3, c(1) = 0`. -/
theorem nonvacuity_lemma_5_2 :
    ∃ (G : Digraph (Fin 3)) (T : Finset (Fin 3)) (c w : Fin 3 → ℕ) (p t : Fin 3)
      (part : Fin 3 → Fin 3),
      SatisfiesSplitAssignmentCondition G T c w ∧
      p ∈ preTerminals G T T ∧ G.Adj p t ∧ outDegree G p = 1 ∧
      IsWeightedGLPartition G T c w part :=
  ⟨ex52Graph, ex3Terminals, fun x => if x = 0 then 3 else 0, fun _ => 3, 2, 0,
    fun v => if v = 2 then 0 else v,
    ⟨_, ex52_isSplitAssignmentWitness⟩, ⟨by decide, 0, by decide, ⟨rfl, rfl⟩⟩,
    ⟨rfl, rfl⟩, ex52_outDegree, ex52_isWeightedGLPartition⟩

/-! ### Non-vacuity for Lemmas 5.6 and 5.8 -/

/-- The 3-vertex graph with edges `2 → 0` and `2 → 1` used for `nonvacuity_lemma_5_6_and_5_8`. -/
private abbrev ex56Graph : Digraph (Fin 3) := ⟨fun a b => a = 2 ∧ (b = 0 ∨ b = 1)⟩

/-- Terminal connectivity of vertex `2` in `ex56Graph` is `2`. -/
private theorem ex56_terminalConnectivity :
    terminalConnectivity ex56Graph ex3Terminals 2 = 2 := by
  apply le_antisymm
  · exact le_trans (terminalConnectivity_le_card_terminals ex56Graph ex3Terminals 2) (by decide)
  · let P : Fin 2 → List (Fin 3) := fun i => if i = 0 then [2, 0] else [2, 1]
    refine IsDisjointTerminalPaths.le_terminalConnectivity (P := P) ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨0, isTerminalPath_pair (by decide) (by decide) ⟨rfl, Or.inl rfl⟩⟩
      · exact ⟨1, isTerminalPath_pair (by decide) (by decide) ⟨rfl, Or.inr rfl⟩⟩
    · intro i j hij; revert hij; fin_cases i <;> fin_cases j <;> decide
    · intro i j hij x hxi hxj; revert hij hxi hxj
      fin_cases i <;> fin_cases j <;> fin_cases x <;> decide

/-- Both terminals `0` and `1` are flow-essential for vertex `2` in `ex56Graph`. -/
private theorem ex56_isEssential {u : Fin 3} (hu : u ∈ ex3Terminals) :
    IsEssential ex56Graph ex3Terminals u 2 := by
  refine ⟨by decide, hu, ?_⟩
  rw [ex56_terminalConnectivity]
  have hcard : (ex3Terminals.erase u).card = 1 := by
    fin_cases u
    · decide
    · decide
    · exact absurd hu (by decide)
  have hle : terminalConnectivity (removeVertex ex56Graph u) (ex3Terminals.erase u) 2 ≤ 1 :=
    hcard ▸ terminalConnectivity_le_card_terminals _ _ _
  have hge := terminalConnectivity_le_removeVertex_add_one ex56Graph ex3Terminals (v := 2)
    (by decide) hu
  rw [ex56_terminalConnectivity] at hge
  omega

/-- Every nonempty subset `U ⊆ {0, 1}` has pre-terminal set `{2}` in `ex56Graph`. -/
private theorem ex56_preTerminals_eq {U : Finset (Fin 3)} (hUsub : U ⊆ ex3Terminals)
    (hUne : U.Nonempty) : preTerminals ex56Graph ex3Terminals U = {2} := by
  obtain ⟨u, hu⟩ := hUne
  ext x
  simp only [preTerminals, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hxT, _⟩; exact eq_two_of_not_mem_ex3 hxT
  · rintro rfl
    refine ⟨by decide, u, hu, rfl, ?_⟩
    have huT := hUsub hu
    fin_cases u
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd huT (by decide)

/-- `ex3Terminals` is inclusion-minimal Hall-deficient in `ex56Graph`. -/
private theorem ex56_isMinimalHallDeficient :
    IsMinimalHallDeficient ex56Graph ex3Terminals ex3Terminals := by
  refine ⟨Finset.Subset.refl _, ?_, fun S' hssub => ?_⟩
  · rw [ex56_preTerminals_eq (Finset.Subset.refl _) ⟨0, by decide⟩, Set.ncard_singleton]
    decide
  · by_cases hne : S'.Nonempty
    · rw [ex56_preTerminals_eq hssub.subset hne, Set.ncard_singleton]
      have hlt : S'.card < ex3Terminals.card := Finset.card_lt_card hssub
      have hTcard : ex3Terminals.card = 2 := by decide
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _

/-- No pre-terminal matching saturates `ex3Terminals` in `ex56Graph`. -/
private theorem ex56_no_matching :
    ¬ ∃ f : {t // t ∈ ex3Terminals} → Fin 3, IsPreTerminalMatching ex56Graph ex3Terminals f := by
  rintro ⟨f, hf⟩
  have hf2 : ∀ t, f t = 2 := fun t => by
    have hmem := hf.mem_preTerminals t
    rw [ex56_preTerminals_eq (Finset.Subset.refl _) ⟨0, by decide⟩, Set.mem_singleton_iff] at hmem
    exact hmem
  have h01 : (⟨0, by decide⟩ : {t // t ∈ ex3Terminals}) = ⟨1, by decide⟩ :=
    hf.injective ((hf2 _).trans (hf2 _).symm)
  exact absurd (congrArg Subtype.val h01) (by decide)

/-- Non-vacuity witness for Lemmas 5.6 and 5.8 on `Fin 3` (the motivating `k = 2` example of
Section 5): terminals `{0, 1}` of capacity `1`, non-terminal `2` of weight `2` adjacent to both
`0` and `1`. -/
theorem nonvacuity_lemma_5_6_and_5_8 :
    ∃ (G : Digraph (Fin 3)) (T S : Finset (Fin 3)) (c w : Fin 3 → ℕ),
      SatisfiesSplitAssignmentCondition G T c w ∧
      (∀ t ∈ T, 0 < c t) ∧
      (¬ ∃ f : {t // t ∈ T} → Fin 3, IsPreTerminalMatching G T f) ∧
      IsMinimalHallDeficient G T S := by
  let α : Fin 3 → Fin 3 → ℕ := fun v t => if v = 2 ∧ t ∈ ex3Terminals then 1 else 0
  have hα : IsSplitAssignmentWitness ex56Graph ex3Terminals (fun _ => 1) (fun _ => 2) α := by
    refine ⟨?_, ?_, ?_⟩
    · intro v hv; rw [eq_two_of_not_mem_ex3 hv]; decide
    · intro v hv u hu _; rw [eq_two_of_not_mem_ex3 hv]; exact ex56_isEssential hu
    · intro u hu
      fin_cases u
      · decide
      · decide
      · exact absurd hu (by decide)
  exact ⟨ex56Graph, ex3Terminals, ex3Terminals, fun _ => 1, fun _ => 2,
    ⟨α, hα⟩, fun _ _ => Nat.zero_lt_one, ex56_no_matching, ex56_isMinimalHallDeficient⟩

/-! ### Non-vacuity for `IsMatchingWithSecondary` -/

/-- Non-vacuity witness for `IsMatchingWithSecondary` on `Fin 4`: terminals `{0, 1}`, pre-terminals
`{2, 3}`, with all four edges from `{2, 3}` to `{0, 1}`. -/
theorem nonvacuity_matchingWithSecondary :
    ∃ (G : Digraph (Fin 4)) (T : Finset (Fin 4)) (p q : Fin 4 → Fin 4),
      T.Nonempty ∧ IsMatchingWithSecondary G T p q := by
  let G : Digraph (Fin 4) := ⟨fun a b => (a = 2 ∨ a = 3) ∧ (b = 0 ∨ b = 1)⟩
  let T : Finset (Fin 4) := {0, 1}
  let p : Fin 4 → Fin 4 := fun u => if u = 0 then 2 else 3
  let q : Fin 4 → Fin 4 := fun u => if u = 0 then 1 else 0
  refine ⟨G, T, p, q, ⟨0, by decide⟩, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    have ha' : a = 0 ∨ a = 1 := by
      simpa only [Finset.mem_coe, T, Finset.mem_insert, Finset.mem_singleton] using ha
    have hb' : b = 0 ∨ b = 1 := by
      simpa only [Finset.mem_coe, T, Finset.mem_insert, Finset.mem_singleton] using hb
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · rfl
    · exact absurd hab (by dsimp only [p]; decide)
    · exact absurd hab (by dsimp only [p]; decide)
    · rfl
  · intro u hu
    have hu' : u = 0 ∨ u = 1 := by
      simpa only [T, Finset.mem_insert, Finset.mem_singleton] using hu
    rcases hu' with rfl | rfl
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exact ⟨Or.inr rfl, Or.inr rfl⟩
  · intro u hu
    have hu' : u = 0 ∨ u = 1 := by
      simpa only [T, Finset.mem_insert, Finset.mem_singleton] using hu
    rcases hu' with rfl | rfl
    · exact ⟨Or.inl rfl, Or.inr rfl⟩
    · exact ⟨Or.inr rfl, Or.inl rfl⟩
  · intro u hu
    have hu' : u = 0 ∨ u = 1 := by
      simpa only [T, Finset.mem_insert, Finset.mem_singleton] using hu
    rcases hu' with rfl | rfl
    · simp only [q, ↓reduceIte]; decide
    · simp only [q, Fin.reduceEq, ↓reduceIte]; decide

end Papers.arxiv_2608_30945

end
