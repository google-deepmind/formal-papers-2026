/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution:
   Formalization of: Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
   "A Counting and Sampling Lovász Local Lemma", arXiv:2608.08616v3,
   https://arxiv.org/abs/2608.08616 (author-contributed under the Google CLA and Apache-2.0).
-/

public import Papers.arxiv_2608_08616.ChildTraversal

import Mathlib.Tactic.Linarith

/-!
# Preparing the recursive calls and redraw coordinates in Algorithm 4

The update first recovers the rejected vertices, then visits the neighbors of the tree to
collect the free boundary. Scanning the scopes once prepares a list of coordinates for all
attempts. Forward attempts fill only the coordinates outside the tree. The reverse redraw
uses the whole union. Repeated visits to an edge or coordinate still cost a step.
-/

public section

open Finset

namespace Papers.arxiv_2608_08616

variable {V : Type*} {Q : V → Type*} {C : Type*} [DecidableEq V] [DecidableEq C]

/-- Input for the removal or insertion loop, together with its preparation cost. -/
structure UpdatePlan (V C : Type*) where
  /-- Recursive subinstances in insertion order. -/
  calls : List (Finset C × C)
  /-- Neighbors outside the tree and the rejected set. -/
  boundary : Finset C
  /-- Variables to draw independently from their domains. -/
  vars : Finset V
  /-- All graph, prefix and scope visits made during preparation. -/
  steps : ℕ

variable [LinearOrder C]

/-- Enumerate the free neighbors, excluding tree vertices and the rejected entries. -/
@[expose] noncomputable def findBoundary (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (T : Finset C) : Finset C × ℕ :=
  let R := rejectedScan Φ 𝒞 c₀ T
  let F := collectScan (fun d => d ∉ T ∧ d ∉ R.1) (T.toList.flatMap (depList Φ 𝒞)) ∅
  (F.1, R.2 + F.2)

lemma findBoundary_val (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) : (findBoundary Φ 𝒞 c₀ T).1 = freeOne Φ 𝒞 c₀ T := by
  ext d
  simp only [findBoundary, rejectedScan_val Φ hT, collectScan_val, Finset.empty_union,
    Finset.mem_filter, List.mem_toFinset, List.mem_flatMap, Finset.mem_toList, mem_depList,
    freeOne, freeConstraints, Finset.mem_sdiff, Finset.mem_union]
  exact ⟨fun ⟨⟨u, hu, hd⟩, h⟩ => ⟨⟨hd.1, not_or.mpr h⟩, u, hu, hd⟩,
    fun ⟨⟨_, h⟩, h'⟩ => ⟨h', not_or.mp h⟩⟩

lemma findBoundary_steps_le (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C} {D : ℕ}
    (hD : ∀ u ∈ 𝒞, Φ.depDeg 𝒞 u ≤ D) (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    (findBoundary Φ 𝒞 c₀ T).2 ≤ 5 * (D + 1) ^ 2 * T.card := by
  have hs := ((Φ.mem_twoTrees_iff _ _ _).mp hT).1
  have hl := flatMap_bound T.toList (depList Φ 𝒞) (m := D) fun c hc => by
    rw [depList_length]
    exact hD c (hs (Finset.mem_toList.mp hc))
  rw [Finset.length_toList] at hl
  simp only [findBoundary, collectScan_steps]
  nlinarith [rejectedScan_steps_le Φ hD hT]

/-- Prepare a redraw (true) or conditional draw (false), keeping the tree variables marked
when collecting the boundary variables. -/
@[expose] noncomputable def prepareUpdate (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (T : Finset C) (redraw : Bool) : UpdatePlan V C :=
  let A := buildChildren Φ 𝒞 c₀ T
  let F := findBoundary Φ 𝒞 c₀ T
  let W := scopePlan Φ T F.1 redraw
  ⟨A.1, F.1, W.1, A.2 + F.2 + W.2⟩

lemma prepareUpdate_vars (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) (b : Bool) :
    (prepareUpdate Φ 𝒞 c₀ T b).vars =
      if b then Φ.vblSet (T ∪ freeOne Φ 𝒞 c₀ T) else Φ.vblSet (freeOne Φ 𝒞 c₀ T) \ Φ.vblSet T := by
  simp only [prepareUpdate, findBoundary_val Φ hT, scopePlan_val]

/-- Count visits for the entire plan, including the repeated occurrences in scope lists. -/
theorem prepareUpdate_steps_le (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C} {D k : ℕ}
    (hD : ∀ u ∈ 𝒞, Φ.depDeg 𝒞 u ≤ D) (hk : ∀ u ∈ 𝒞, (Φ.vbl u).card ≤ k)
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) (b : Bool) :
    (prepareUpdate Φ 𝒞 c₀ T b).steps + (Φ.vblSet (T ∪ freeOne Φ 𝒞 c₀ T)).card ≤
      (8 + 2 * k) * (D + 1) ^ 2 * T.card := by
  obtain ⟨hsub, hc, _⟩ := (Φ.mem_twoTrees_iff _ _ _).mp hT
  have hF : freeOne Φ 𝒞 c₀ T ⊆ 𝒞 := fun _ h =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
  have hlen : (freeOne Φ 𝒞 c₀ T).card + T.card ≤ (D + 1) ^ 2 * T.card := by
    nlinarith [card_freeOne_add_le Φ hD hT, Finset.card_pos.mpr ⟨c₀, hc⟩]
  have ht := scopeVisits_length_le Φ (T := T) fun c h => hk c (hsub h)
  have hf := scopeVisits_length_le Φ (T := freeOne Φ 𝒞 c₀ T) fun c h => hk c (hF h)
  have hu := scopeVisits_length_le Φ (T := T ∪ freeOne Φ 𝒞 c₀ T)
    fun c h => hk c (Finset.union_subset hsub hF h)
  have hv := List.toFinset_card_le (scopeVisits Φ (T ∪ freeOne Φ 𝒞 c₀ T))
  rw [scopeVisits_set] at hv
  simp only [prepareUpdate, scopePlan_steps, findBoundary_val Φ hT]
  linarith [findBoundary_steps_le Φ hD hT, buildChildren_steps_le Φ hD hsub c₀,
    Nat.mul_le_mul_left k hlen, Nat.mul_le_mul_left k (Finset.card_union_le T (freeOne Φ 𝒞 c₀ T))]

end Papers.arxiv_2608_08616
