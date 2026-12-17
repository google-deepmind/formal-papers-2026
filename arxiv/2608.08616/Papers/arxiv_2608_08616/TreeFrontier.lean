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

public import Papers.arxiv_2608_08616.TruncatedRecursion

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Step-counted frontier of the greedy tree search

The implementation of Remark 5.2 maintains the inclusive neighborhood of the accepted set
and an ordered set of unexamined candidates. A rejection deletes just one candidate. Acceptance
visits the new vertex, its neighbors and their adjacency lists. The traversal counts repeated
visits, including visits that leave the sets unchanged. The invariant identifies the minimum
of this queue with the vertex chosen by Algorithm 1. All lists are adjacency lists of the
current graph, as in the shared preprocessing model of the remark.
-/

public section

open Finset

namespace Papers.arxiv_2608_08616

/-- A deterministic traversal. Each application of the transition pays one step, including
unsuccessful insertions and deletions. -/
@[expose] def stepScan {α σ : Type*} (f : α → σ → σ) : List α → σ → σ × ℕ
  | [], s => (s, 0)
  | a :: L, s =>
    let r := stepScan f L (f a s)
    (r.1, r.2 + 1)

lemma stepScan_steps {α σ : Type*} (f : α → σ → σ) (L : List α) (s : σ) :
    (stepScan f L s).2 = L.length := by
  induction L generalizing s <;> simp [stepScan, *]

section Buckets

variable {α β C : Type*} [DecidableEq C]

/-- Group entries by key into ordered sets. Missing keys are skipped. -/
@[expose] def setBuckets [DecidableEq β] (key : α → Option C) (val : α → β) (L : List α) :
    (C → Finset β) × ℕ :=
  stepScan (fun x b => match key x with
    | none => b
    | some c => Function.update b c (insert (val x) (b c))) L (fun _ => ∅)

lemma mem_setBuckets [DecidableEq β] (key : α → Option C) (val : α → β) (L : List α)
    (c : C) (y : β) :
    y ∈ (setBuckets key val L).1 c ↔ ∃ x ∈ L, key x = some c ∧ val x = y := by
  let f := fun (x : α) (b : C → Finset β) => match key x with
    | none => b
    | some d => Function.update b d (insert (val x) (b d))
  have h (l : List α) (b : C → Finset β) :
      y ∈ (stepScan f l b).1 c ↔ y ∈ b c ∨ ∃ x ∈ l, key x = some c ∧ val x = y := by
    induction l generalizing b with
    | nil => simp [stepScan]
    | cons x l ih =>
      rw [stepScan, ih]
      simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
      cases hx : key x with
      | none => simp [f, hx]
      | some d =>
        by_cases hd : c = d
        · subst d
          simp [f, hx, eq_comm, or_assoc, or_left_comm]
        · simp [f, hx, hd, Ne.symm hd]
  simpa only [setBuckets, f, Finset.notMem_empty, false_or] using h L (fun _ => ∅)

end Buckets

section Scans

variable {α : Type*} [DecidableEq α]

/-- Insert entries passing the supplied test. -/
@[expose] def collectScan (p : α → Prop) [DecidablePred p] (L : List α) (S : Finset α) :
    Finset α × ℕ := stepScan (fun x A => if p x then insert x A else A) L S

lemma collectScan_val (p : α → Prop) [DecidablePred p] (L : List α) (S : Finset α) :
    (collectScan p L S).1 = S ∪ L.toFinset.filter p := by
  induction L generalizing S with
  | nil => simp [collectScan, stepScan]
  | cons x L ih =>
    rw [collectScan, stepScan, ← collectScan, ih]
    ext y
    by_cases hx : p x <;> by_cases hy : y = x <;> simp [hx, hy]

lemma collectScan_steps (p : α → Prop) [DecidablePred p] (L : List α) (S : Finset α) :
    (collectScan p L S).2 = L.length := stepScan_steps _ _ _

/-- Delete the listed entries. -/
@[expose] def deleteScan (L : List α) (S : Finset α) : Finset α × ℕ :=
  stepScan (fun x A => A.erase x) L S

lemma deleteScan_val (L : List α) (S : Finset α) :
    (deleteScan L S).1 = S \ L.toFinset := by
  induction L generalizing S with
  | nil => simp [deleteScan, stepScan]
  | cons x L ih =>
    rw [deleteScan, stepScan, ← deleteScan, ih]
    ext
    simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert]
    tauto

lemma deleteScan_steps (L : List α) (S : Finset α) :
    (deleteScan L S).2 = L.length := stepScan_steps _ _ _

/-- Walk an ordered set and extend the active family once for each emitted vertex. -/
@[expose] def childScan : List α → Finset α → List (Finset α × α) × ℕ
  | [], _ => ([], 0)
  | c :: L, A =>
    let B := insert c A
    let r := childScan L B
    ((B, c) :: r.1, r.2 + 1)

lemma childScan_steps (L : List α) (A : Finset α) :
    (childScan L A).2 = L.length := by
  induction L generalizing A <;> simp [childScan, *]

lemma childScan_val (L : List α) (A : Finset α) :
    (childScan L A).1 = (List.finRange L.length).map fun i =>
      (A ∪ (L.take (i.val + 1)).toFinset, L[i.val]'i.isLt) := by
  induction L generalizing A with
  | nil => simp [childScan]
  | cons x L ih =>
    simp only [childScan, List.length_cons, List.finRange_succ, List.map_cons, List.map_map,
      Fin.val_zero, List.take_succ_cons, List.take_zero, List.toFinset_cons, List.toFinset_nil,
      List.getElem_cons_zero, ih, List.cons.injEq]
    refine ⟨by simp, ?_⟩
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, Fin.val_succ, List.getElem_cons_succ,
      Finset.union_insert, Finset.insert_union]

end Scans

/-- The ordered queue of candidates and the set blocked by accepted vertices. -/
@[ext] structure TreeFrontier (C : Type*) where
  /-- Currently eligible unexamined vertices. -/
  queue : Finset C
  /-- Accepted vertices and their neighbors. -/
  blocked : Finset C

section Graph

variable {V : Type*} {Q : V → Type*} {C : Type*} [DecidableEq V] [DecidableEq C]

lemma flatMap_bound {α β : Type*} (L : List α) (f : α → List β) {m : ℕ}
    (h : ∀ x ∈ L, (f x).length ≤ m) : (L.flatMap f).length ≤ m * L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ, add_comm]
    exact Nat.add_le_add (ih fun x hx => h x (List.mem_cons_of_mem a hx))
      (h a List.mem_cons_self)

/-- Scope entries in visit order, including occurrences shared by several constraints. -/
@[expose] noncomputable def scopeVisits (Φ : CSPFormula V Q C) (T : Finset C) : List V :=
  T.toList.flatMap fun c => (Φ.vbl c).toList

omit [DecidableEq C] in
lemma scopeVisits_set (Φ : CSPFormula V Q C) (T : Finset C) :
    (scopeVisits Φ T).toFinset = Φ.vblSet T := by
  ext x
  simp [scopeVisits, CSPFormula.vblSet]

omit [DecidableEq V] [DecidableEq C] in
lemma scopeVisits_length_le (Φ : CSPFormula V Q C) {T : Finset C} {k : ℕ}
    (hk : ∀ c ∈ T, (Φ.vbl c).card ≤ k) : (scopeVisits Φ T).length ≤ k * T.card := by
  rw [scopeVisits, ← Finset.length_toList T]
  exact flatMap_bound _ _ fun c h => by simpa using hk c (Finset.mem_toList.mp h)

/-- Scan the tree scopes, then the boundary scopes. The flag selects a full redraw,
as opposed to filling only those coordinates that were not drawn on the tree. -/
@[expose] noncomputable def scopePlan (Φ : CSPFormula V Q C) (T F : Finset C) (redraw : Bool) :
    Finset V × ℕ :=
  let U := collectScan (fun _ => True) (scopeVisits Φ T) ∅
  let W := collectScan (fun v => v ∉ U.1) (scopeVisits Φ F) (if redraw then U.1 else ∅)
  (W.1, U.2 + W.2)

lemma scopePlan_val (Φ : CSPFormula V Q C) (T F : Finset C) (b : Bool) :
    (scopePlan Φ T F b).1 =
      if b then Φ.vblSet (T ∪ F) else Φ.vblSet F \ Φ.vblSet T := by
  simp only [scopePlan, collectScan_val, scopeVisits_set, Finset.filter_true, Finset.empty_union]
  ext v
  cases b <;> simp [CSPFormula.vblSet, exists_or, or_and_right]
  grind only

omit [DecidableEq C] in
lemma scopePlan_steps (Φ : CSPFormula V Q C) (T F : Finset C) (b : Bool) :
    (scopePlan Φ T F b).2 = (scopeVisits Φ T).length + (scopeVisits Φ F).length := by
  simp only [scopePlan, collectScan_steps]

/-- Adjacency-list interface in the current family. The filter specifies the contents of the
list, which is accessed once per vertex whose neighborhood we traverse. -/
@[expose] noncomputable def depList (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c : C) : List C :=
  (𝒞.filter (fun d => (Φ.depGraph 𝒞).Adj c d)).toList

lemma mem_depList (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c d : C) :
    d ∈ depList Φ 𝒞 c ↔ (Φ.depGraph 𝒞).Adj d c := by
  rw [depList, Finset.mem_toList, Finset.mem_filter]
  exact ⟨fun h => h.2.symm, fun h => ⟨h.1, h.symm⟩⟩

lemma depList_length (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c : C) :
    (depList Φ 𝒞 c).length = Φ.depDeg 𝒞 c := Finset.length_toList _

/-- A second layer of the search, keeping duplicates so that every edge visit is charged. -/
@[expose] noncomputable def twoHopList (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c : C) : List C :=
  (depList Φ 𝒞 c).flatMap (depList Φ 𝒞)

lemma mem_twoHopList (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c d : C) :
    d ∈ twoHopList Φ 𝒞 c ↔ ∃ w, (Φ.depGraph 𝒞).Adj d w ∧ (Φ.depGraph 𝒞).Adj w c := by
  simp only [twoHopList, List.mem_flatMap, mem_depList, and_comm]

lemma twoHopList_length_le (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c : C} {D : ℕ}
    (hD : ∀ u ∈ 𝒞, Φ.depDeg 𝒞 u ≤ D) (hc : c ∈ 𝒞) :
    (twoHopList Φ 𝒞 c).length ≤ D ^ 2 := by
  have haux : ∀ L : List C, (∀ u ∈ L, u ∈ 𝒞) →
      (L.flatMap (depList Φ 𝒞)).length ≤ L.length * D := by
    intro L
    induction L with
    | nil => intro; simp
    | cons d L ih =>
      intro h
      rw [List.flatMap_cons, List.length_append, depList_length, List.length_cons, Nat.succ_mul,
        Nat.add_comm (_ * D)]
      exact Nat.add_le_add (hD d (h d List.mem_cons_self))
        (ih fun u hu => h u (List.mem_cons_of_mem d hu))
  refine (haux (depList Φ 𝒞 c) fun u hu => ((mem_depList Φ 𝒞 c u).mp hu).1).trans ?_
  rw [depList_length, sq]
  exact Nat.mul_le_mul_right D (hD c hc)

/-- Expand a newly accepted vertex. Mark its closed neighborhood, remove those vertices from the
queue and insert previously unblocked distance-two candidates other than rejections. -/
@[expose] noncomputable def expandFrontier (Φ : CSPFormula V Q C) (𝒞 R : Finset C)
    (c : C) (s : TreeFrontier C) : TreeFrontier C × ℕ :=
  let near := c :: depList Φ 𝒞 c
  let mark := collectScan (fun _ => True) near s.blocked
  let trim := deleteScan near s.queue
  let add := collectScan (fun x => x ∉ mark.1 ∧ x ∉ R) (twoHopList Φ 𝒞 c) trim.1
  (⟨add.1, mark.1⟩, mark.2 + trim.2 + add.2)

lemma expandFrontier_steps_le (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c : C} {D : ℕ}
    (hD : ∀ u ∈ 𝒞, Φ.depDeg 𝒞 u ≤ D) (hc : c ∈ 𝒞) (R : Finset C) (s : TreeFrontier C) :
    (expandFrontier Φ 𝒞 R c s).2 ≤ 2 * (D + 1) ^ 2 := by
  simp only [expandFrontier, collectScan_steps, deleteScan_steps, List.length_cons, depList_length]
  nlinarith [twoHopList_length_le Φ hD hc, hD c hc]

/-- Mathematical invariant of the frontier after accepting `T` and rejecting `R`. -/
@[expose] def treeFrontierOf (Φ : CSPFormula V Q C) (𝒞 T R : Finset C) : TreeFrontier C :=
  ⟨distTwoCandidates Φ 𝒞 T R, Φ.inclNbr 𝒞 T⟩

lemma treeFrontierOf_empty (Φ : CSPFormula V Q C) (𝒞 : Finset C) :
    treeFrontierOf Φ 𝒞 ∅ ∅ = ⟨∅, ∅⟩ := by
  ext <;> simp [treeFrontierOf, mem_distTwoCandidates_iff, CSPFormula.inclNbr]

lemma treeFrontierOf_reject (Φ : CSPFormula V Q C) (𝒞 T R : Finset C) (c : C) :
    treeFrontierOf Φ 𝒞 T (insert c R) =
      ⟨(distTwoCandidates Φ 𝒞 T R).erase c, Φ.inclNbr 𝒞 T⟩ := by
  refine TreeFrontier.ext ?_ rfl
  ext d
  simp only [treeFrontierOf, mem_distTwoCandidates_iff, Finset.mem_erase, Finset.mem_insert]
  tauto

private lemma new_blocked (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c : C} (hc : c ∈ 𝒞)
    (T : Finset C) :
    Φ.inclNbr 𝒞 T ∪ (c :: depList Φ 𝒞 c).toFinset = Φ.inclNbr 𝒞 (insert c T) := by
  ext d
  simp only [CSPFormula.inclNbr, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
    List.mem_toFinset, List.mem_cons, mem_depList, or_and_right, exists_or, exists_eq_left]
  have h₁ : d = c → d ∈ 𝒞 := fun h => h.symm ▸ hc
  have h₂ : (Φ.depGraph 𝒞).Adj d c → d ∈ 𝒞 := fun h => h.1
  grind only

private lemma mem_queue_iff (Φ : CSPFormula V Q C) (𝒞 T R : Finset C) (d : C) :
    d ∈ distTwoCandidates Φ 𝒞 T R ↔
      d ∉ Φ.inclNbr 𝒞 T ∧ d ∉ R ∧ ∃ u ∈ T, d ∈ twoHopList Φ 𝒞 u := by
  rw [mem_distTwoCandidates_iff, CSPFormula.inclNbr, Finset.mem_filter]
  constructor
  · rintro ⟨_, hr, ht, hn, u, hu, hadj⟩
    exact ⟨fun h => h.2.elim ht (fun ⟨v, hv, h⟩ => hn v hv h), hr, u, hu,
      (mem_twoHopList _ _ _ _).mpr (hadj.2.resolve_left (hn u hu))⟩
  · rintro ⟨hb, hr, u, hu, htwo⟩
    obtain ⟨w, hw, hwu⟩ := (mem_twoHopList _ _ _ _).mp htwo
    have ht : d ∉ T := fun h => hb ⟨hw.1, .inl h⟩
    exact ⟨hw.1, hr, ht, fun v hv h => hb ⟨hw.1, .inr ⟨v, hv, h⟩⟩,
      u, hu, fun h => ht (h ▸ hu), .inr ⟨w, hw, hwu⟩⟩

/-- The two scans of the closed neighborhood and one scan of the second layer implement exactly
the change to Algorithm 1's eligible set. -/
theorem expandFrontier_val (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c : C} (hc : c ∈ 𝒞)
    (T R : Finset C) :
    (expandFrontier Φ 𝒞 R c (treeFrontierOf Φ 𝒞 T R)).1 =
      treeFrontierOf Φ 𝒞 (insert c T) R := by
  simp only [expandFrontier, treeFrontierOf, collectScan_val, Finset.filter_true, deleteScan_val]
  refine TreeFrontier.ext ?_ (new_blocked Φ hc T)
  ext d
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, mem_queue_iff,
    ← new_blocked Φ hc T, Finset.mem_insert, or_and_right, exists_or, exists_eq_left,
    List.mem_toFinset]
  grind only

/-- Extract the boundary directly from the marked set, excluding all examined constraints. -/
@[expose] noncomputable def boundaryScan (T R : Finset C) (s : TreeFrontier C) :
    Finset C × ℕ :=
  collectScan (fun c => c ∉ T ∧ c ∉ R) s.blocked.toList ∅

lemma boundaryScan_steps (T R : Finset C) (s : TreeFrontier C) :
    (boundaryScan T R s).2 = s.blocked.card := by
  rw [boundaryScan, collectScan_steps, Finset.length_toList]

lemma card_inclNbr_le (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {D : ℕ}
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (hT : T ⊆ 𝒞) :
    (Φ.inclNbr 𝒞 T).card ≤ (D + 1) * T.card := by
  let f := fun c => insert c (𝒞.filter fun d => (Φ.depGraph 𝒞).Adj c d)
  have hs : Φ.inclNbr 𝒞 T ⊆ T.biUnion f := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxC, hxT | ⟨u, hu, ha⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨x, hxT, Finset.mem_insert_self _ _⟩
    · exact Finset.mem_biUnion.mpr ⟨u, hu,
        Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxC, ha.symm⟩)⟩
  calc (Φ.inclNbr 𝒞 T).card
      ≤ ∑ u ∈ T, (f u).card := (Finset.card_le_card hs).trans Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ T, (D + 1) := Finset.sum_le_sum fun u hu =>
      (Finset.card_insert_le u _).trans (Nat.add_le_add_right (hD u (hT hu)) _)
    _ = _ := by simp [mul_comm]

variable [LinearOrder C]

/-- The boundary computed from the final frontier is the first layer of the free set. -/
theorem boundaryScan_val (Φ : CSPFormula V Q C) (𝒞 T : Finset C) (c₀ : C) :
    (boundaryScan T (canonicalRejected Φ 𝒞 c₀ T)
      (treeFrontierOf Φ 𝒞 T (canonicalRejected Φ 𝒞 c₀ T))).1 = freeOne Φ 𝒞 c₀ T := by
  rw [boundaryScan, collectScan_val, Finset.empty_union, Finset.toList_toFinset]
  ext x
  simp only [treeFrontierOf, CSPFormula.inclNbr, freeOne, freeConstraints, Finset.mem_filter,
    Finset.mem_sdiff, Finset.mem_union]
  by_cases hx : x ∈ T <;> simp [hx, and_assoc, and_comm, and_left_comm]

end Graph

end Papers.arxiv_2608_08616
