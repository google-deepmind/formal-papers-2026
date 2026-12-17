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

public import Papers.arxiv_2608_08616.RouteTrace
public import Papers.arxiv_2608_08616.TreeEnumeration

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preparing the recursive calls of the deterministic marginal estimator

Replay the graph search on a generated tree. Its stack contains exactly the non-free
constraints, including the root. Deleting the stack from the active family yields the
base for the recursive calls. Insert the other visited vertices in order, retaining each
prefix together with the vertex just inserted. A separate scan extracts the boundary.
-/

public section

open Finset

namespace Papers.arxiv_2608_08616

variable {V : Type*} {Q : V → Type*} {C : Type*} [DecidableEq C]

/-- The boundary for local enumeration and the ordered subinstances for the product. -/
structure DetLocalData (C : Type*) where
  /-- Free constraints adjacent to the tree. -/
  boundary : Finset C
  /-- Each prefix is paired with its last constraint. -/
  children : List (Finset C × C)
  /-- Work of the graph search, set scans and prefix construction. -/
  steps : ℕ

variable [DecidableEq V] [LinearOrder C]

/-- Gather the data for one term by traversing local neighborhoods and the visited stack.
The ordered set of visited non-root vertices is read once by the prefix iterator. -/
@[expose] noncomputable def detLocalData (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (T : Finset C) : DetLocalData C :=
  let r := routeTrace Φ 𝒞 c₀ T
  let base := deleteScan r.1 𝒞
  let visited := collectScan (fun d => d ≠ c₀) r.1 ∅
  let rej := collectScan (fun d => d ∉ T) r.1 ∅
  let front := loadFrontier Φ 𝒞 T.toList
  let b := boundaryScan T rej.1 front.1
  let calls := childScan (visited.1.sort (· ≤ ·)) base.1
  ⟨b.1, calls.1, r.2 + base.2 + visited.2 + rej.2 + front.2 + b.2 + calls.2⟩

/-- The computed boundary and prefixes coincide with those in the two-tree identity. -/
theorem detLocalData_val (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    (detLocalData Φ 𝒞 c₀ T).boundary = freeOne Φ 𝒞 c₀ T ∧
    (detLocalData Φ 𝒞 c₀ T).children =
      (List.finRange (nonFreeList Φ 𝒞 c₀ T).length).map fun i =>
        (nonFreePrefix Φ 𝒞 c₀ T (i.val + 1), (nonFreeList Φ 𝒞 c₀ T)[i.val]'i.isLt) := by
  obtain ⟨hsub, hc, _⟩ := (Φ.mem_twoTrees_iff _ _ _).mp hT
  have hs := canonicalTreeState_spec Φ (hsub hc) hc
  have hf := loadFrontier_val Φ T.toList (fun _ h => hsub (Finset.mem_toList.mp h))
  rw [Finset.toList_toFinset] at hf
  have hr : (T ∪ canonicalRejected Φ 𝒞 c₀ T).filter (fun d => d ∉ T) =
      canonicalRejected Φ 𝒞 c₀ T := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,
      fun h => ⟨Or.inr h, Finset.disjoint_left.mp hs.disjoint_rejected_D h⟩⟩
  have hv : (T ∪ canonicalRejected Φ 𝒞 c₀ T).filter (fun d => d ≠ c₀) =
      𝒞 \ ({c₀} ∪ freeConstraints Φ 𝒞 c₀ T) := by
    ext d
    have hmem : d ∈ T ∪ canonicalRejected Φ 𝒞 c₀ T → d ∈ 𝒞 :=
      fun h => Finset.union_subset hsub hs.rejected_sub h
    simp only [Finset.mem_filter, freeConstraints, Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_singleton] at hmem ⊢
    tauto
  simp only [detLocalData, hf, collectScan_val, Finset.empty_union, deleteScan_val,
    routeTrace_toFinset Φ hT,
    hr, hv, childScan_val]
  exact ⟨boundaryScan_val Φ 𝒞 T c₀, rfl⟩

/-- Each scanned list is local to the two-step neighborhood of the tree. -/
theorem detLocalData_steps_le (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C} {D : ℕ}
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    (detLocalData Φ 𝒞 c₀ T).steps ≤ 10 * (D + 1) ^ 2 * T.card := by
  have hsub := ((Φ.mem_twoTrees_iff _ _ _).mp hT).1
  have hL : ∀ c ∈ T.toList, c ∈ 𝒞 := fun _ h => hsub (Finset.mem_toList.mp h)
  have hf := loadFrontier_val Φ T.toList hL
  have hload := loadFrontier_steps_le Φ hD T.toList hL
  rw [Finset.toList_toFinset] at hf
  rw [Finset.length_toList] at hload
  obtain ⟨hr, hl, _⟩ := routeTrace_bounds Φ hD hT
  let L := (routeTrace Φ 𝒞 c₀ T).1
  have hv := (Finset.card_filter_le L.toFinset (fun d => d ≠ c₀)).trans
    (List.toFinset_card_le L)
  have hb := card_inclNbr_le Φ hD hsub
  simp only [detLocalData, deleteScan_steps, collectScan_steps, boundaryScan_steps, hf,
    treeFrontierOf, childScan_steps, Finset.length_sort, collectScan_val, Finset.empty_union]
  dsimp only [L] at hv
  nlinarith

end Papers.arxiv_2608_08616
