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

public import Papers.arxiv_2608_08616.AlternateExpansion
public import Papers.arxiv_2608_08616.RouteTrace

import Mathlib.Tactic.Linarith

/-!
# Traversing the local subinstances in Algorithms 2, 4 and 5

Generate the closed two-hop neighborhood by scanning the dependency lists of each vertex
and its neighbors. Insertions count even when the same entry was already present. Removing
this neighborhood from the active family and inserting its vertices in order produces the
successive calls from the alternate two-tree expansion.
-/

public section

open Finset

namespace Papers.arxiv_2608_08616

variable {V : Type*} {Q : V → Type*} {C : Type*} [DecidableEq V] [DecidableEq C]

/-- All visited entries, with repeated edge visits retained for accounting. -/
@[expose] noncomputable def neighborhoodVisits (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c : C) :
    List C :=
  c :: (depList Φ 𝒞 c ++ twoHopList Φ 𝒞 c)

lemma mem_neighborhoodVisits (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c d : C) :
    d ∈ neighborhoodVisits Φ 𝒞 c ↔ d = c ∨ (sqGraph (Φ.depGraph 𝒞)).Adj d c := by
  simp only [neighborhoodVisits, List.mem_cons, List.mem_append, mem_depList, mem_twoHopList,
    sqGraph]
  tauto

lemma neighborhoodVisits_length_le (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c : C} {D : ℕ}
    (hD : ∀ u ∈ 𝒞, Φ.depDeg 𝒞 u ≤ D) (hc : c ∈ 𝒞) :
    (neighborhoodVisits Φ 𝒞 c).length ≤ (D + 1) ^ 2 := by
  rw [neighborhoodVisits, List.length_cons, List.length_append, depList_length]
  nlinarith [hD c hc, twoHopList_length_le Φ hD hc]

/-- Build the local set, charging one visit for each attempted insertion. -/
@[expose] noncomputable def neighborhoodScan (Φ : CSPFormula V Q C) (𝒞 T : Finset C) :
    Finset C × ℕ :=
  collectScan (fun d => d ∈ 𝒞) (T.toList.flatMap (neighborhoodVisits Φ 𝒞)) ∅

lemma neighborhoodScan_val (Φ : CSPFormula V Q C) (𝒞 T : Finset C) :
    (neighborhoodScan Φ 𝒞 T).1 = Φ.inclNbrTwo 𝒞 T := by
  rw [neighborhoodScan, collectScan_val, Finset.empty_union]
  ext d
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_flatMap, Finset.mem_toList,
    mem_neighborhoodVisits, CSPFormula.inclNbrTwo]
  grind only

theorem neighborhoodScan_steps_le (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {D : ℕ}
    (hD : ∀ u ∈ 𝒞, Φ.depDeg 𝒞 u ≤ D) (hs : T ⊆ 𝒞) :
    (neighborhoodScan Φ 𝒞 T).2 ≤ (D + 1) ^ 2 * T.card := by
  rw [neighborhoodScan, collectScan_steps, ← Finset.length_toList T]
  exact flatMap_bound _ _ fun _ h => neighborhoodVisits_length_le Φ hD (hs (Finset.mem_toList.mp h))

lemma neighborhoodScan_card_le (Φ : CSPFormula V Q C) (𝒞 T : Finset C) :
    (neighborhoodScan Φ 𝒞 T).1.card ≤ (neighborhoodScan Φ 𝒞 T).2 := by
  rw [neighborhoodScan, collectScan_steps, collectScan_val, Finset.empty_union]
  exact (Finset.card_filter_le _ _).trans (List.toFinset_card_le _)

variable [LinearOrder C]

/-- Construct the recursive instances by updating just the affected membership entries. -/
@[expose] noncomputable def buildChildren (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (T : Finset C) : List (Finset C × C) × ℕ :=
  let N := neighborhoodScan Φ 𝒞 T
  let base := deleteScan N.1.toList 𝒞
  let r := childScan ((N.1.erase c₀).sort (· ≤ ·)) base.1
  (r.1, N.2 + base.2 + r.2)

/-- All generated calls have exactly the prescribed active family and root. -/
theorem buildChildren_val (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) :
    (buildChildren Φ 𝒞 c₀ T).1 =
      (List.finRange (nbrTwoList Φ 𝒞 c₀ T).length).map fun i =>
        (nbrTwoPrefix Φ 𝒞 c₀ T (i.val + 1), (nbrTwoList Φ 𝒞 c₀ T)[i.val]'i.isLt) := by
  simp only [buildChildren, neighborhoodScan_val, deleteScan_val, Finset.toList_toFinset,
    childScan_val, nbrTwoPrefix, nbrTwoList, nbrTwoBase]

lemma buildChildren_steps_le (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {D : ℕ}
    (hD : ∀ u ∈ 𝒞, Φ.depDeg 𝒞 u ≤ D) (hs : T ⊆ 𝒞) (c₀ : C) :
    (buildChildren Φ 𝒞 c₀ T).2 ≤ 3 * (D + 1) ^ 2 * T.card := by
  simp only [buildChildren, deleteScan_steps, childScan_steps, Finset.length_sort,
    Finset.length_toList]
  linarith [neighborhoodScan_steps_le Φ hD hs, neighborhoodScan_card_le Φ 𝒞 T,
    Finset.card_le_card (Finset.erase_subset c₀ (neighborhoodScan Φ 𝒞 T).1)]

/-- Recover rejected entries by replaying the frontier on the selected tree. -/
@[expose] noncomputable def rejectedScan (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (T : Finset C) : Finset C × ℕ :=
  let r := routeTrace Φ 𝒞 c₀ T
  let rej := collectScan (fun c => c ∉ T) r.1 ∅
  (rej.1, r.2 + rej.2)

lemma rejectedScan_val (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    (rejectedScan Φ 𝒞 c₀ T).1 = canonicalRejected Φ 𝒞 c₀ T := by
  obtain ⟨hsub, hc, _⟩ := (Φ.mem_twoTrees_iff _ _ _).mp hT
  have hs := canonicalTreeState_spec Φ (hsub hc) hc
  simp only [rejectedScan, collectScan_val, Finset.empty_union, routeTrace_toFinset Φ hT]
  ext d
  simp only [Finset.mem_filter, Finset.mem_union]
  exact ⟨fun h => h.1.resolve_left h.2,
    fun h => ⟨Or.inr h, Finset.disjoint_left.mp hs.disjoint_rejected_D h⟩⟩

lemma rejectedScan_steps_le (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C} {D : ℕ}
    (hD : ∀ u ∈ 𝒞, Φ.depDeg 𝒞 u ≤ D) (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    (rejectedScan Φ 𝒞 c₀ T).2 ≤ 4 * (D + 1) ^ 2 * T.card := by
  obtain ⟨hr, hl, _⟩ := routeTrace_bounds Φ hD hT
  simp only [rejectedScan, collectScan_steps]
  nlinarith

end Papers.arxiv_2608_08616
