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
# Recording a canonical trace for Algorithm 7

The frontier implementation of Algorithm 1 takes a fixed set of positive answers. The
recording is a stack, so the marking phase can pop entries in reverse chronological order.
The cost counts one queue and stack operation per vertex and the scans made on acceptance.
-/

public section

open Finset

namespace Papers.arxiv_2608_08616

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [DecidableEq V] [DecidableEq C] [LinearOrder C]

/-- Replay the minimum-candidate rule with a fixed test set. -/
@[expose] noncomputable def recordTrace (Φ : CSPFormula V Q C) (𝒞 S : Finset C) :
    ℕ → Finset C → TreeFrontier C → List C → List C × ℕ
  | 0, _, _, rev => (rev, 0)
  | n + 1, R, s, rev =>
    if h : s.queue.Nonempty then
      let c := s.queue.min' h
      if c ∈ S then
        let e := expandFrontier Φ 𝒞 R c s
        let r := recordTrace Φ 𝒞 S n R e.1 (c :: rev)
        (r.1, r.2 + e.2 + 1)
      else
        let r := recordTrace Φ 𝒞 S n (insert c R) ⟨s.queue.erase c, s.blocked⟩ (c :: rev)
        (r.1, r.2 + 1)
    else (rev, 0)

/-- Generate the stack, starting by expanding the root. -/
@[expose] noncomputable def routeTrace (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (T : Finset C) : List C × ℕ :=
  let e := expandFrontier Φ 𝒞 ∅ c₀ ⟨∅, ∅⟩
  let r := recordTrace Φ 𝒞 T 𝒞.card ∅ e.1 [c₀]
  (r.1, r.2 + e.2 + 1)

omit [LinearOrder C] in
/-- Exact scan lengths give a slightly sharper bound than twice the square degree bound. -/
lemma expandFrontier_steps_le_sharp (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c : C} {D : ℕ}
    (hD : ∀ u ∈ 𝒞, Φ.depDeg 𝒞 u ≤ D) (hc : c ∈ 𝒞) (R : Finset C) (s : TreeFrontier C) :
    (expandFrontier Φ 𝒞 R c s).2 ≤ D ^ 2 + 2 * D + 2 := by
  simp only [expandFrontier, collectScan_steps, deleteScan_steps, List.length_cons, depList_length]
  have := twoHopList_length_le Φ hD hc
  have := hD c hc
  omega

private lemma recordTrace_spec (Φ : CSPFormula V Q C) {𝒞 : Finset C} (S : Finset C)
    {D : ℕ} (hD : ∀ u ∈ 𝒞, Φ.depDeg 𝒞 u ≤ D)
    (n : ℕ) (A R : Finset C) (rev : List C) (hn : (𝒞 \ (A ∪ R)).card ≤ n)
    (Z : CanonicalTreeState C) (hZ : canonicalTreeLoop Φ 𝒞 S A R rev = Z) :
    let r := recordTrace Φ 𝒞 S n R (treeFrontierOf Φ 𝒞 A R) rev
    r.1 = Z.revTrace ∧
      r.2 + (D ^ 2 + 2 * D + 2) * A.card + rev.length ≤
        (D ^ 2 + 2 * D + 2) * Z.accepted.card + Z.revTrace.length := by
  induction n generalizing A R rev with
  | zero =>
    have he : ¬(distTwoCandidates Φ 𝒞 A R).Nonempty := by
      rintro ⟨c, hc⟩
      obtain ⟨hc, hcR, hcA, _⟩ := (mem_distTwoCandidates_iff Φ 𝒞 A R c).mp hc
      exact Nat.not_lt_zero _ ((card_sdiff_insert_union_lt hc hcR hcA).trans_le hn)
    rw [canonicalTreeLoop_of_not_nonempty _ _ _ _ _ _ he] at hZ
    subst Z
    simp [recordTrace]
  | succ n ih =>
    dsimp only
    by_cases he : (distTwoCandidates Φ 𝒞 A R).Nonempty
    · let c := (distTwoCandidates Φ 𝒞 A R).min' he
      obtain ⟨hc, hcR, hcA, _⟩ := (mem_distTwoCandidates_iff Φ 𝒞 A R c).mp
        (Finset.min'_mem _ he)
      have hs : (treeFrontierOf Φ 𝒞 A R).queue.Nonempty := he
      have hmin : (treeFrontierOf Φ 𝒞 A R).queue.min' hs = c := rfl
      rw [recordTrace, dite_eq_left hs]
      dsimp only
      rw [hmin]
      by_cases h : c ∈ S
      · rw [canonicalTreeLoop_step_mem _ _ _ _ _ _ he h] at hZ
        have hn' := Nat.le_of_lt_succ ((card_sdiff_insert_union_lt hc hcR hcA).trans_le hn)
        have hi := ih (insert c A) R (c :: rev) hn' hZ
        dsimp only at hi
        rw [ite_eq_left h, expandFrontier_val Φ hc]
        refine ⟨hi.1, ?_⟩
        have ht := hi.2
        rw [Finset.card_insert_of_notMem hcA, Nat.mul_succ, List.length_cons] at ht
        have := expandFrontier_steps_le_sharp Φ hD hc R (treeFrontierOf Φ 𝒞 A R)
        omega
      · rw [canonicalTreeLoop_step_notMem _ _ _ _ _ _ he h] at hZ
        have hn' := Nat.le_of_lt_succ ((card_sdiff_union_insert_lt hc hcR hcA).trans_le hn)
        have hi := ih A (insert c R) (c :: rev) hn' hZ
        dsimp only at hi
        have hf : TreeFrontier.mk ((treeFrontierOf Φ 𝒞 A R).queue.erase c)
            (treeFrontierOf Φ 𝒞 A R).blocked = treeFrontierOf Φ 𝒞 A (insert c R) :=
          (treeFrontierOf_reject Φ 𝒞 A R c).symm
        rw [ite_eq_right h, hf]
        refine ⟨hi.1, ?_⟩
        have ht := hi.2
        rw [List.length_cons] at ht
        omega
    · have hs : ¬(treeFrontierOf Φ 𝒞 A R).queue.Nonempty := he
      rw [canonicalTreeLoop_of_not_nonempty _ _ _ _ _ _ he] at hZ
      subst Z
      rw [recordTrace, dite_eq_right hs]
      simp

private lemma routeTrace_spec (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    (T : Finset C) {D : ℕ} (hc₀ : c₀ ∈ 𝒞) (hD : ∀ u ∈ 𝒞, Φ.depDeg 𝒞 u ≤ D) :
    (routeTrace Φ 𝒞 c₀ T).1 = (canonicalTreeState Φ 𝒞 c₀ T).revTrace ∧
    (routeTrace Φ 𝒞 c₀ T).2 ≤ (D ^ 2 + 2 * D + 2) * (canonicalTree Φ 𝒞 c₀ T).card +
      (canonicalTreeState Φ 𝒞 c₀ T).revTrace.length := by
  have hi := recordTrace_spec Φ T hD 𝒞.card {c₀} ∅ [c₀]
    (Finset.card_le_card Finset.sdiff_subset) (canonicalTreeState Φ 𝒞 c₀ T) rfl
  have ht := hi.2
  simp only [Finset.card_singleton, mul_one, List.length_singleton] at ht
  rw [routeTrace, ← treeFrontierOf_empty Φ 𝒞]
  dsimp only
  rw [expandFrontier_val Φ hc₀]
  refine ⟨hi.1, le_trans ?_ ht⟩
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (expandFrontier_steps_le_sharp Φ hD hc₀ ∅ (treeFrontierOf Φ 𝒞 ∅ ∅)) _) _

lemma routeTrace_val (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    (T : Finset C) (hc₀ : c₀ ∈ 𝒞) :
    (routeTrace Φ 𝒞 c₀ T).1 = (canonicalTreeState Φ 𝒞 c₀ T).revTrace :=
  (routeTrace_spec Φ T hc₀ fun _ hc => Φ.depDeg_le_maxDepDeg hc).1

/-- Work, length, and membership invariants of the stack of visited vertices. -/
theorem routeTrace_bounds (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C} {D : ℕ}
    (hD : ∀ u ∈ 𝒞, Φ.depDeg 𝒞 u ≤ D) (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    let r := routeTrace Φ 𝒞 c₀ T
    r.2 ≤ (D ^ 2 + 2 * D + 2) * T.card + r.1.length ∧
    r.1.length ≤ (D ^ 2 + 1) * T.card ∧ (∀ c ∈ r.1, c ∈ 𝒞) := by
  obtain ⟨hsub, hc, _⟩ := (Φ.mem_twoTrees_iff _ _ _).mp hT
  have hs := canonicalTreeState_spec Φ (hsub hc) hc
  obtain ⟨hval, hcost⟩ := routeTrace_spec Φ T (hsub hc) hD
  have heq := canonicalTree_fixed_point Φ hT
  rw [heq] at hcost
  dsimp only
  rw [hval]
  refine ⟨hcost, ?_, fun c hc => ?_⟩
  · have he : (canonicalTreeState Φ 𝒞 c₀ T).revTrace.toFinset =
        T ∪ canonicalRejected Φ 𝒞 c₀ T := by
      ext d
      rw [List.mem_toFinset, hs.revTrace_set, heq]
    rw [← List.toFinset_card_of_nodup hs.revTrace_nodup, he]
    refine (Finset.card_union_le _ _).trans ?_
    have := card_canonicalRejected_le Φ hD hT
    rw [add_mul, one_mul]
    omega
  · exact Finset.union_subset hs.accepted_sub hs.rejected_sub ((hs.revTrace_set c).mp hc)

lemma routeTrace_toFinset (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) :
    (routeTrace Φ 𝒞 c₀ T).1.toFinset = T ∪ canonicalRejected Φ 𝒞 c₀ T := by
  obtain ⟨hsub, hc, _⟩ := (Φ.mem_twoTrees_iff _ _ _).mp hT
  have hs := canonicalTreeState_spec Φ (hsub hc) hc
  ext d
  rw [routeTrace_val Φ T (hsub hc), List.mem_toFinset, hs.revTrace_set,
    canonicalTree_fixed_point Φ hT]

end Papers.arxiv_2608_08616
