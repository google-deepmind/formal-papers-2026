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
public import Papers.arxiv_2608_08616.TreeWeights

import Mathlib.Tactic.Linarith

/-!
# Grouping the local checks of Algorithm 5

Scan the two-hop lists of the accepted vertices once to build an index. For each constraint
the first key in the index is its assigned tree vertex. Use this index to distribute rejected
vertices and recursive calls to the respective checks. Prefix families are persistent, so
repeated calls can reuse a prepared prefix without scanning a suffix again.
-/

public section

namespace Papers.arxiv_2608_08616

section Buckets

variable {α β C : Type*} [DecidableEq C]

/-- Group a list by key, pushing each new entry to the front of its list. -/
@[expose] def listBuckets (key : α → Option C) (L : List α) : (C → List α) × ℕ :=
  stepScan (fun x b => match key x with
    | none => b
    | some c => Function.update b c (x :: b c)) L (fun _ => [])

lemma listBuckets_val (key : α → Option C) (L : List α) (c : C) :
    (listBuckets key L).1 c = L.reverse.filter fun x => key x == some c := by
  let f := fun (x : α) (b : C → List α) => match key x with
    | none => b
    | some d => Function.update b d (x :: b d)
  have h (l : List α) (b : C → List α) :
      (stepScan f l b).1 c = (l.reverse.filter fun x => key x == some c) ++ b c := by
    induction l generalizing b with
    | nil => simp [stepScan]
    | cons x l ih =>
      rw [stepScan, ih, List.reverse_cons, List.filter_append, List.append_assoc]
      cases hx : key x with
      | none => simp [f, hx]
      | some d => by_cases hd : c = d <;> simp [f, hx, hd, Ne.symm]
  simpa only [listBuckets, f, List.append_nil] using h L (fun _ => [])

end Buckets

variable {V : Type*} {Q : V → Type*} {C : Type*} [DecidableEq V] [DecidableEq C]

/-- Emit the visited constraint together with the accepted vertex that led to it. -/
@[expose] noncomputable def ownerEntries (Φ : CSPFormula V Q C) (𝒞 T : Finset C) :
    List (C × C) :=
  T.toList.flatMap fun c => (neighborhoodVisits Φ 𝒞 c).map (fun x => (x, c))

/-- For each constraint collect the tree vertices at distance at most two. -/
@[expose] noncomputable def ownerIndex (Φ : CSPFormula V Q C) (𝒞 T : Finset C) :
    (C → Finset C) × ℕ :=
  setBuckets (fun e => if e.1 ∈ 𝒞 then some e.1 else none) Prod.snd (ownerEntries Φ 𝒞 T)

lemma ownerIndex_val (Φ : CSPFormula V Q C) (𝒞 T : Finset C) (x : C) :
    (ownerIndex Φ 𝒞 T).1 x = T.filter (fun c => x ∈ Φ.inclNbrTwo 𝒞 {c}) := by
  ext c
  simp only [ownerIndex, mem_setBuckets, ownerEntries, List.mem_flatMap, Finset.mem_toList,
    List.mem_map, mem_neighborhoodVisits, CSPFormula.inclNbrTwo, Finset.mem_filter,
    Finset.mem_singleton, exists_eq_left]
  constructor
  · rintro ⟨p, ⟨d, hd, y, hy, rfl⟩, he, rfl⟩
    split_ifs at he with hm
    · cases he
      exact ⟨hd, hm, hy⟩
  · rintro ⟨hc, hm, hy⟩
    exact ⟨(x, c), ⟨c, hc, x, hy, rfl⟩, ite_eq_left hm, rfl⟩

lemma ownerIndex_steps_le (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {D : ℕ}
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (hs : T ⊆ 𝒞) :
    (ownerIndex Φ 𝒞 T).2 ≤ (D + 1) ^ 2 * T.card := by
  rw [ownerIndex, setBuckets, stepScan_steps, ownerEntries, ← Finset.length_toList T]
  refine flatMap_bound _ _ fun c h => ?_
  rw [List.length_map]
  exact neighborhoodVisits_length_le Φ hD (hs (Finset.mem_toList.mp h))

variable [LinearOrder C]

/-- Read the least key from a nonempty ordered set. -/
@[expose] def firstOwner (I : C → Finset C) (x : C) : Option C :=
  if h : (I x).Nonempty then some ((I x).min' h) else none

lemma firstOwner_val (Φ : CSPFormula V Q C) (𝒞 T : Finset C) :
    firstOwner (ownerIndex Φ 𝒞 T).1 = assignRoot Φ 𝒞 T := by
  funext x
  simp only [firstOwner, ownerIndex_val, assignRoot]

/-- Input to Stages 2 and 3. Each recursive call includes its active family and its root. -/
structure ProposalPlan (C : Type*) where
  /-- Tree vertices in order. -/
  roots : List C
  /-- The rejected constraints assigned to a given vertex. -/
  rejected : C → Finset C
  /-- Stage 2 calls in decreasing prefix order for each vertex. -/
  checks : C → List (Finset C × C)
  /-- Stage 3 calls in decreasing prefix order. -/
  finalCalls : List (Finset C × C)
  /-- Total number of graph, indexing, and list operations. -/
  steps : ℕ

/-- Compute the ordered check lists before running the acceptance tests. -/
@[expose] noncomputable def prepareProposal (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (T : Finset C) : ProposalPlan C :=
  let A := buildChildren Φ 𝒞 c₀ T
  let R := rejectedScan Φ 𝒞 c₀ T
  let I := ownerIndex Φ 𝒞 T
  let B := setBuckets (firstOwner I.1) id R.1.toList
  let L := listBuckets (fun e => firstOwner I.1 e.2) A.1
  let roots := T.sort (· ≤ ·)
  ⟨roots, B.1, L.1, A.1.reverse, A.2 + R.2 + I.2 + B.2 + L.2 + A.1.length + roots.length⟩

lemma prepareProposal_rejected (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    (prepareProposal Φ 𝒞 c₀ T).rejected = assignedRejected Φ 𝒞 c₀ T := by
  funext c
  ext x
  simp only [prepareProposal, mem_setBuckets, firstOwner_val, id_eq, rejectedScan_val Φ hT,
    Finset.mem_toList, assignedRejected, Finset.mem_filter]
  grind only

/-- Reading the prepared lists agrees with the index-based description of Stage 2. -/
lemma prepareProposal_checks (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (T : Finset C) (c : C) :
    (prepareProposal Φ 𝒞 c₀ T).checks c = (assignedNbrTwo Φ 𝒞 c₀ T c).map fun i =>
      (nbrTwoPrefix Φ 𝒞 c₀ T (i.1 + 1), (nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2) := by
  simp only [prepareProposal, listBuckets_val, firstOwner_val, buildChildren_val,
    ← List.map_reverse, List.filter_map, Function.comp_def, assignedNbrTwo]

lemma prepareProposal_final (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) :
    (prepareProposal Φ 𝒞 c₀ T).finalCalls =
      (List.finRange (nbrTwoList Φ 𝒞 c₀ T).length).reverse.map fun i =>
        (nbrTwoPrefix Φ 𝒞 c₀ T (i.1 + 1), (nbrTwoList Φ 𝒞 c₀ T)[i.1]'i.2) := by
  simp only [prepareProposal, buildChildren_val, List.map_reverse]

theorem prepareProposal_steps_le (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C} {D : ℕ}
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    (prepareProposal Φ 𝒞 c₀ T).steps ≤ 12 * (D + 1) ^ 2 * T.card := by
  have hs := ((Φ.mem_twoTrees_iff _ _ _).mp hT).1
  simp only [prepareProposal, listBuckets, setBuckets, stepScan_steps, rejectedScan_val Φ hT,
    buildChildren_val, Finset.length_toList, List.length_map, List.length_finRange,
    Finset.length_sort]
  have hl := nbrTwoList_length_le Φ hD hT
  have hr := (card_canonicalRejected_le Φ hD hT).trans
    (Nat.mul_le_mul_right T.card (Nat.pow_le_pow_left (Nat.le_succ D) 2))
  have ht : T.card ≤ (D + 1) ^ 2 * T.card := Nat.le_mul_of_pos_left _ (by positivity)
  linarith [ownerIndex_steps_le Φ hD hs, buildChildren_steps_le Φ hD hs c₀,
    rejectedScan_steps_le Φ hD hT]

end Papers.arxiv_2608_08616
