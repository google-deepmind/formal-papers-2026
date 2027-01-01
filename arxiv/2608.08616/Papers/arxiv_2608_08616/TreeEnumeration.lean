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

public import Papers.arxiv_2608_08616.TreeFrontier

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded enumeration of rooted two-trees

Build one layer per tree size. For each tree in the current layer the same local graph scans
used by the lazy search generate all one-vertex extensions. A set stores each resulting tree
once, even when it can be reached by several paths. Completeness follows by taking the last
accepted vertex of the canonical search on a target tree.

The work account charges every attempted insertion, including duplicates. It carries forward
the cost of extending the last layer so that each tree pays for its own expansion only once.
-/

public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2608_08616

variable {V : Type*} {Q : V → Type*} {C : Type*} [DecidableEq V] [DecidableEq C]

/-- Mark the neighborhoods of the supplied vertices, starting with an empty frontier. -/
@[expose] noncomputable def loadFrontier (Φ : CSPFormula V Q C) (𝒞 : Finset C) :
    List C → TreeFrontier C × ℕ
  | [] => (⟨∅, ∅⟩, 0)
  | c :: L =>
    let r := loadFrontier Φ 𝒞 L
    let e := expandFrontier Φ 𝒞 ∅ c r.1
    (e.1, r.2 + e.2)

lemma loadFrontier_val (Φ : CSPFormula V Q C) {𝒞 : Finset C} (L : List C)
    (h : ∀ c ∈ L, c ∈ 𝒞) :
    (loadFrontier Φ 𝒞 L).1 = treeFrontierOf Φ 𝒞 L.toFinset ∅ := by
  induction L with
  | nil => simp [loadFrontier, treeFrontierOf_empty]
  | cons c L ih =>
    rw [loadFrontier, List.toFinset_cons]
    dsimp only
    rw [ih (fun d hd => h d (List.mem_cons_of_mem c hd)),
      expandFrontier_val Φ (h c List.mem_cons_self)]

lemma loadFrontier_steps_le (Φ : CSPFormula V Q C) {𝒞 : Finset C} {D : ℕ}
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (L : List C) (h : ∀ c ∈ L, c ∈ 𝒞) :
    (loadFrontier Φ 𝒞 L).2 ≤ 2 * (D + 1) ^ 2 * L.length := by
  induction L with
  | nil => simp [loadFrontier]
  | cons c L ih =>
    rw [loadFrontier, List.length_cons, Nat.mul_succ]
    exact Nat.add_le_add (ih (fun d hd => h d (List.mem_cons_of_mem c hd)))
      (expandFrontier_steps_le Φ hD (h c List.mem_cons_self) _ _)

private lemma card_candidates_le (Φ : CSPFormula V Q C) {𝒞 A : Finset C} {D : ℕ}
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (hA : A ⊆ 𝒞) :
    (distTwoCandidates Φ 𝒞 A ∅).card ≤ D ^ 2 * A.card := by
  have hsub : distTwoCandidates Φ 𝒞 A ∅ ⊆ A.biUnion (fun u => (twoHopList Φ 𝒞 u).toFinset) := by
    intro d hd
    obtain ⟨_, _, _, hn, u, hu, ha⟩ := (mem_distTwoCandidates_iff _ _ _ _ _).mp hd
    exact Finset.mem_biUnion.mpr ⟨u, hu, List.mem_toFinset.mpr
      ((mem_twoHopList Φ 𝒞 u d).mpr (ha.2.resolve_left (hn u hu)))⟩
  refine ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans ?_
  simpa only [Finset.sum_const, smul_eq_mul, mul_comm] using
    Finset.sum_le_sum (s := A) (f := fun u => (twoHopList Φ 𝒞 u).toFinset.card)
      (g := fun _ => D ^ 2)
      (fun u hu => (List.toFinset_card_le _).trans (twoHopList_length_le Φ hD (hA hu)))

/-- Try each eligible extension once and insert its result into the next layer. -/
@[expose] noncomputable def extendTree (Φ : CSPFormula V Q C) (𝒞 T : Finset C)
    (S : Finset (Finset C)) : Finset (Finset C) × ℕ :=
  let e := loadFrontier Φ 𝒞 T.toList
  let r := stepScan (fun x B => insert (insert x T) B) e.1.queue.toList S
  (r.1, e.2 + r.2 + 1)

/-- Expand a list of trees into the next layer. -/
@[expose] noncomputable def extendLayer (Φ : CSPFormula V Q C) (𝒞 : Finset C) :
    List (Finset C) → Finset (Finset C) × ℕ
  | [] => (∅, 0)
  | T :: L =>
    let s := extendLayer Φ 𝒞 L
    let r := extendTree Φ 𝒞 T s.1
    (r.1, s.2 + r.2)

private lemma extendTree_mem (Φ : CSPFormula V Q C) {𝒞 T : Finset C} (hT : T ⊆ 𝒞)
    (S : Finset (Finset C)) (U : Finset C) :
    U ∈ (extendTree Φ 𝒞 T S).1 ↔
      U ∈ S ∨ ∃ x ∈ distTwoCandidates Φ 𝒞 T ∅, U = insert x T := by
  have ha : ∀ (L : List C) (B : Finset (Finset C)),
      U ∈ (stepScan (fun x A => insert (insert x T) A) L B).1 ↔
        U ∈ B ∨ ∃ x ∈ L, U = insert x T := by
    intro L
    induction L with
    | nil => intro B; simp [stepScan]
    | cons x L ih =>
      intro B
      rw [stepScan, ih]
      simp only [Finset.mem_insert, List.mem_cons, or_and_right, exists_or, exists_eq_left]
      tauto
  dsimp only [extendTree]
  rw [ha, loadFrontier_val Φ T.toList (fun _ h => hT (Finset.mem_toList.mp h)),
    Finset.toList_toFinset]
  simp only [treeFrontierOf, Finset.mem_toList]

private lemma extendTree_steps (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {D : ℕ}
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (hT : T ⊆ 𝒞) (S : Finset (Finset C)) :
    (extendTree Φ 𝒞 T S).2 ≤ 3 * (D + 1) ^ 2 * T.card + 1 := by
  have hm : ∀ c ∈ T.toList, c ∈ 𝒞 := fun _ h => hT (Finset.mem_toList.mp h)
  have h := loadFrontier_steps_le Φ hD T.toList hm
  rw [Finset.length_toList] at h
  dsimp only [extendTree]
  rw [stepScan_steps, Finset.length_toList, loadFrontier_val Φ _ hm, Finset.toList_toFinset]
  dsimp only [treeFrontierOf]
  nlinarith [card_candidates_le Φ hD hT,
    Nat.mul_le_mul_right T.card (Nat.pow_le_pow_left (Nat.le_succ D) 2)]

private lemma extendLayer_mem (Φ : CSPFormula V Q C) {𝒞 : Finset C} (L : List (Finset C))
    (hL : ∀ T ∈ L, T ⊆ 𝒞) (U : Finset C) :
    U ∈ (extendLayer Φ 𝒞 L).1 ↔
      ∃ T ∈ L, ∃ x ∈ distTwoCandidates Φ 𝒞 T ∅, U = insert x T := by
  induction L with
  | nil => simp [extendLayer]
  | cons T L ih =>
    dsimp only [extendLayer]
    rw [extendTree_mem Φ (hL T List.mem_cons_self), ih fun t ht => hL t (List.mem_cons_of_mem T ht)]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, or_comm]

private lemma extendLayer_steps (Φ : CSPFormula V Q C) {𝒞 : Finset C} {D : ℕ}
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (L : List (Finset C)) (hL : ∀ T ∈ L, T ⊆ 𝒞) :
    (extendLayer Φ 𝒞 L).2 ≤ (L.map (fun T => 3 * (D + 1) ^ 2 * T.card + 1)).sum := by
  induction L with
  | nil => simp [extendLayer]
  | cons T L ih =>
    rw [extendLayer, List.map_cons, List.sum_cons, add_comm (3 * _ * _ + 1)]
    exact Nat.add_le_add (ih fun t ht => hL t (List.mem_cons_of_mem T ht))
      (extendTree_steps Φ hD (hL T List.mem_cons_self) _)

/-- Stored layers and the cumulative number of operations. -/
structure TreeBatch (C : Type*) where
  /-- All trees through the requested size. -/
  trees : Finset (Finset C)
  /-- Trees at exactly the requested size. -/
  last : Finset (Finset C)
  /-- Steps spent generating, inserting and transferring candidates. -/
  steps : ℕ

/-- Generate all trees of sizes one through n + 1. The loop never ranges over a power set. -/
@[expose] noncomputable def enumerateTrees (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) :
    ℕ → TreeBatch C
  | 0 => ⟨{{c₀}}, {{c₀}}, 1⟩
  | n + 1 =>
    let b := enumerateTrees Φ 𝒞 c₀ n
    let r := extendLayer Φ 𝒞 b.last.toList
    let u := collectScan (fun _ => True) r.1.toList b.trees
    ⟨u.1, r.1, b.steps + r.2 + u.2⟩

private lemma valid_extension (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ x : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) (hx : x ∈ distTwoCandidates Φ 𝒞 T ∅) :
    insert x T ∈ Φ.twoTrees 𝒞 c₀ ∧ (insert x T).card = T.card + 1 := by
  obtain ⟨hsub, hc, ht⟩ := (Φ.mem_twoTrees_iff _ _ _).mp hT
  obtain ⟨hxC, _, hxT, hn, hsq⟩ := (mem_distTwoCandidates_iff _ _ _ _ _).mp hx
  exact ⟨(Φ.mem_twoTrees_iff _ _ _).mpr ⟨Finset.insert_subset hxC hsub,
    Finset.mem_insert_of_mem hc, isTwoTree_insert ht hn hsq⟩, Finset.card_insert_of_notMem hxT⟩

variable [LinearOrder C]

/-- The final accepted set either equals the starting set or has a last extension. -/
private lemma last_extension (Φ : CSPFormula V Q C) {𝒞 A : Finset C} {c₀ : C}
    (S R : Finset C) (rev : List C) (hA : A ∈ Φ.twoTrees 𝒞 c₀) :
    let U := (canonicalTreeLoop Φ 𝒞 S A R rev).accepted
    U = A ∨ ∃ T ∈ Φ.twoTrees 𝒞 c₀, ∃ x ∈ distTwoCandidates Φ 𝒞 T ∅, U = insert x T := by
  dsimp only
  by_cases he : (distTwoCandidates Φ 𝒞 A R).Nonempty
  · let c := (distTwoCandidates Φ 𝒞 A R).min' he
    obtain ⟨hc, hcR, hcA, hn, hsq⟩ := (mem_distTwoCandidates_iff Φ 𝒞 A R c).mp
      (Finset.min'_mem _ he)
    have hcan : c ∈ distTwoCandidates Φ 𝒞 A ∅ :=
      (mem_distTwoCandidates_iff _ _ _ _ _).mpr ⟨hc, Finset.notMem_empty _, hcA, hn, hsq⟩
    by_cases hs : c ∈ S
    · rw [canonicalTreeLoop_step_mem _ _ _ _ _ _ he hs]
      rcases last_extension Φ S R (c :: rev) (valid_extension Φ hA hcan).1 with h | h
      · exact Or.inr ⟨A, hA, c, hcan, h⟩
      · exact Or.inr h
    · rw [canonicalTreeLoop_step_notMem _ _ _ _ _ _ he hs]
      exact last_extension Φ S (insert c R) (c :: rev) hA
  · rw [canonicalTreeLoop_of_not_nonempty _ _ _ _ _ _ he]
    exact Or.inl rfl
termination_by (𝒞 \ (A ∪ R)).card
decreasing_by
  · exact card_sdiff_insert_union_lt hc hcR hcA
  · exact card_sdiff_union_insert_lt hc hcR hcA

private lemma next_layer_eq (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    (hc : c₀ ∈ 𝒞) (n : ℕ) :
    let S := (Φ.twoTrees 𝒞 c₀).filter (fun T => T.card = n + 1)
    (extendLayer Φ 𝒞 S.toList).1 = (Φ.twoTrees 𝒞 c₀).filter (fun T => T.card = n + 2) := by
  intro S
  have hm : ∀ T ∈ S.toList, T ⊆ 𝒞 := fun _ h =>
    ((Φ.mem_twoTrees_iff _ _ _).mp (Finset.mem_filter.mp (Finset.mem_toList.mp h)).1).1
  ext U
  rw [extendLayer_mem Φ _ hm, Finset.mem_filter]
  constructor
  · rintro ⟨T, hT, x, hx, rfl⟩
    obtain ⟨hT, hsize⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hT)
    obtain ⟨h, hcard⟩ := valid_extension Φ hT hx
    exact ⟨h, by omega⟩
  · rintro ⟨hU, hsize⟩
    have hl := last_extension Φ U ∅ [c₀] (Φ.singleton_mem_twoTrees hc)
    have he : (canonicalTreeLoop Φ 𝒞 U {c₀} ∅ [c₀]).accepted = U :=
      canonicalTree_fixed_point Φ hU
    dsimp only at hl
    rw [he] at hl
    rcases hl with rfl | ⟨T, hT, x, hx, rfl⟩
    · rw [Finset.card_singleton] at hsize
      omega
    · have hcard := (valid_extension Φ hT hx).2
      exact ⟨T, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hT, by omega⟩), x, hx, rfl⟩

/-- The value generated by the level search is exactly the truncated family. -/
theorem enumerateTrees_eq (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    (hc : c₀ ∈ 𝒞) (n : ℕ) :
    (enumerateTrees Φ 𝒞 c₀ n).trees = (Φ.twoTrees 𝒞 c₀).filter (fun T => T.card ≤ n + 1) ∧
    (enumerateTrees Φ 𝒞 c₀ n).last = (Φ.twoTrees 𝒞 c₀).filter (fun T => T.card = n + 1) := by
  induction n with
  | zero =>
    have hs : ∀ T ∈ Φ.twoTrees 𝒞 c₀, T.card ≤ 1 → T = {c₀} := by
      intro T hT hle
      have hsub := Finset.singleton_subset_iff.mpr ((Φ.mem_twoTrees_iff _ _ _).mp hT).2.1
      exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hle)).symm
    constructor <;> ext T <;>
      simp only [enumerateTrees, Finset.mem_singleton, Finset.mem_filter, zero_add]
    · exact ⟨fun h => h.symm ▸ ⟨Φ.singleton_mem_twoTrees hc, by simp⟩, fun h => hs T h.1 h.2⟩
    · exact ⟨fun h => h.symm ▸ ⟨Φ.singleton_mem_twoTrees hc, by simp⟩, fun h => hs T h.1 h.2.le⟩
  | succ n ih =>
    simp only [enumerateTrees, ih.1, ih.2, next_layer_eq Φ hc, collectScan_val,
      Finset.toList_toFinset, Finset.filter_true]
    refine ⟨?_, True.intro⟩
    ext T
    simp only [Finset.mem_union, Finset.mem_filter, ← and_or_left]
    exact and_congr_right fun _ => by omega

private lemma enum_account (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C} {D : ℕ}
    (hc : c₀ ∈ 𝒞) (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (n : ℕ) :
    let b := enumerateTrees Φ 𝒞 c₀ n
    b.steps + (∑ T ∈ b.last, (3 * (D + 1) ^ 2 * T.card + 1)) ≤
      ∑ T ∈ b.trees, (3 * (D + 1) ^ 2 * T.card + 2) := by
  induction n with
  | zero => simp [enumerateTrees]; omega
  | succ n ih =>
    let b := enumerateTrees Φ 𝒞 c₀ n
    let r := extendLayer Φ 𝒞 b.last.toList
    have hL : ∀ T ∈ b.last.toList, T ⊆ 𝒞 := by
      intro T hT
      rw [Finset.mem_toList, show b.last = _ from (enumerateTrees_eq Φ hc n).2] at hT
      exact ((Φ.mem_twoTrees_iff _ _ _).mp (Finset.mem_filter.mp hT).1).1
    have hcost : r.2 ≤ ∑ T ∈ b.last, (3 * (D + 1) ^ 2 * T.card + 1) := by
      have h := extendLayer_steps Φ hD _ hL
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList] at h
      exact h
    have he : r.1 = (Φ.twoTrees 𝒞 c₀).filter (fun T => T.card = n + 2) := by
      dsimp only [r, b]
      rw [(enumerateTrees_eq Φ hc n).2]
      exact next_layer_eq Φ hc n
    have hd : Disjoint b.trees r.1 := by
      rw [he, show b.trees = _ from (enumerateTrees_eq Φ hc n).1]
      exact Finset.disjoint_left.mpr fun _ ht hu => by
        have h₁ := (Finset.mem_filter.mp ht).2
        have h₂ := (Finset.mem_filter.mp hu).2
        omega
    have hm : (∑ T ∈ r.1, (3 * (D + 1) ^ 2 * T.card + 2)) =
        (∑ T ∈ r.1, (3 * (D + 1) ^ 2 * T.card + 1)) + r.1.card := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      ring
    simp only [enumerateTrees, collectScan_steps, collectScan_val, Finset.length_toList,
      Finset.toList_toFinset, Finset.filter_true]
    rw [Finset.sum_union hd, hm]
    dsimp only [b, r] at hcost ⊢
    dsimp only at ih
    omega

/-- The bound counts duplicate insertion attempts and transfers of the deduplicated layers. -/
theorem enumerateTrees_steps_le (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C} {D : ℕ}
    (hc : c₀ ∈ 𝒞) (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (n : ℕ) :
    (enumerateTrees Φ 𝒞 c₀ n).steps ≤
      ∑ T ∈ (Φ.twoTrees 𝒞 c₀).filter (fun T => T.card ≤ n + 1), 5 * (D + 1) ^ 2 * T.card := by
  have h := enum_account Φ hc hD n
  dsimp only at h
  rw [(enumerateTrees_eq Φ hc n).1] at h
  refine (Nat.le_add_right _ _).trans (h.trans (Finset.sum_le_sum fun T hT => ?_))
  have ht := ((Φ.mem_twoTrees_iff _ _ _).mp (Finset.mem_filter.mp hT).1).2.2.nonempty.card_pos
  have hm : 1 ≤ (D + 1) ^ 2 * T.card := Nat.succ_le_of_lt (by positivity)
  linarith

end Papers.arxiv_2608_08616
