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

public import Papers.arxiv_2608_08616.DistributionalExpansion
public import Papers.arxiv_2608_08616.RouteTrace

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.4: Routing Between 2-Tree Parities (Algorithm 7 `Route` & Lemma 6.4)

This module formalizes Section 6.4 (`sec:samp-route`) of
Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
"A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

1. **Violated trace, safe set, and flip invariance**: `violTrace`, `safeSetOfList`, `safeSet`
   ($\mathcal{A}(X, T)$), `toggleElem` ($T \triangle \{c\}$), `RouteFlipInvariance`, and
   `route_flip_invariance` (using the canonical $2$-tree flip-coupling theorem
   `canonicalTreeState_flip_coupling` and **Lemma 3.2** `lem:property-2-tree`).
2. **Algorithm 7 (`alg:samp-route`, `Route`) and Lemma 6.4 (`lem:samp-parity-pairing`)**:
   `routePMF`, `routePMF_hasFiniteCost`, `routePMF_assignment_invariant`, `routePMF_prob_fst`,
   `RoutePMFSpec`, and `routePMF_correctness`, proving assignment preservation, exact parity
   transport $\nu_{\mathrm{even}} \leftrightarrow \nu_{\mathrm{odd}}$ (via **Lemma 6.1**),
   $O(D^2 |T|)$ oracle cost, and $O(k D^4 |T|)$ running-time steps.
-/

public section

open Finset
open scoped BigOperators ENNReal Nat

namespace Papers.arxiv_2608_08616

/-! ### 1. Violated Trace, Safe Set, and Flip Invariance (Section 6.4) -/

section SafeSetAndInvariance

variable {V : Type*} {Q : V → Type*} {C : Type*}

/-- Ordered list of constraints selected by **Algorithm 1** (`Tree_{𝒞, c₀}(T)`) that are
violated by `X` (Section 6.4). -/
@[expose] def violTrace [DecidableEq V] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (X : Assignment V Q) (T : Finset C) : List C :=
  (canonicalTrace Φ 𝒞 c₀ T).filter (fun d => Φ.violates d X)

/-- Safe set extracted from an ordered list of violated constraints: nonroot entries `c`
whose distance in `G(𝒞)` to every strictly later entry `d` is `> 2`. -/
@[expose] def safeSetOfList [DecidableEq V] [DecidableEq C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) : List C → Finset C
  | [] => ∅
  | c :: rest =>
    let tail := safeSetOfList Φ 𝒞 c₀ rest
    if c ≠ c₀ ∧ ∀ d ∈ rest, ¬(sqGraph (Φ.depGraph 𝒞)).Adj c d then
      insert c tail
    else tail

/-- Safe set `𝒜(X, T)` of nonroot violated constraints whose distance in `G(𝒞)` to every
later selected violated constraint is `> 2` (Section 6.4). -/
@[expose] def safeSet [DecidableEq V] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (X : Assignment V Q) (T : Finset C) : Finset C :=
  safeSetOfList Φ 𝒞 c₀ (violTrace Φ 𝒞 c₀ X T)

/-- Symmetric difference `T △ {c}`. -/
@[expose] def toggleElem [DecidableEq C] (T : Finset C) (c : C) : Finset C :=
  if c ∈ T then T.erase c else insert c T

lemma toggleElem_involutive [DecidableEq C] (T : Finset C) (c : C) :
    toggleElem (toggleElem T c) c = T := by
  unfold toggleElem
  by_cases hc : c ∈ T
  · rw [ite_eq_left hc, ite_eq_right (Finset.notMem_erase c T), Finset.insert_erase hc]
  · rw [ite_eq_right hc, ite_eq_left (Finset.mem_insert_self c T), Finset.erase_insert hc]

lemma mem_toggleElem_self_iff [DecidableEq C] (T : Finset C) (c : C) :
    c ∈ toggleElem T c ↔ c ∉ T := by
  unfold toggleElem
  split_ifs with h <;> simp [h]

lemma mem_toggleElem_of_ne [DecidableEq C] (T : Finset C) {c x : C} (hne : x ≠ c) :
    x ∈ toggleElem T c ↔ x ∈ T := by
  unfold toggleElem
  split_ifs <;> simp [hne]

lemma toggleElem_injective [DecidableEq C] (T : Finset C) :
    Function.Injective (toggleElem T) := by
  intro c₁ c₂ hEq
  by_contra hne
  have h1 := mem_toggleElem_self_iff T c₁
  have h2 := mem_toggleElem_of_ne T hne
  rw [hEq] at h1
  tauto

lemma toggleElem_card_parity [DecidableEq C] (T : Finset C) (c : C) :
    Even (toggleElem T c).card ↔ Odd T.card := by
  unfold toggleElem
  by_cases hc : c ∈ T
  · rw [ite_eq_left hc, Finset.card_erase_of_mem hc]
    have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨c, hc⟩
    exact ⟨fun ⟨m, hm⟩ => ⟨m, by omega⟩, fun ⟨m, hm⟩ => ⟨m, by omega⟩⟩
  · rw [ite_eq_right hc, Finset.card_insert_of_notMem hc]
    exact ⟨fun ⟨m, hm⟩ => ⟨m - 1, by omega⟩, fun ⟨m, hm⟩ => ⟨m + 1, by omega⟩⟩

private lemma mem_safeSetOfList_iff [DecidableEq V] [DecidableEq C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    {L : List C} (hnodup : L.Nodup) {c : C} :
    c ∈ safeSetOfList Φ 𝒞 c₀ L ↔
      c ≠ c₀ ∧ ∃ L₁ L₂ : List C, L = L₁ ++ c :: L₂ ∧
        ∀ d ∈ L₂, ¬(sqGraph (Φ.depGraph 𝒞)).Adj c d := by
  induction L with
  | nil => simp [safeSetOfList]
  | cons a rest ih =>
    have hrest_nd := (List.nodup_cons.mp hnodup).2
    unfold safeSetOfList
    by_cases hcond : a ≠ c₀ ∧ ∀ d ∈ rest, ¬(sqGraph (Φ.depGraph 𝒞)).Adj a d
    · rw [ite_eq_left hcond, Finset.mem_insert, ih hrest_nd]
      constructor
      · rintro (rfl | ⟨hne, L₁, L₂, hEq, hdist⟩)
        · exact ⟨hcond.1, [], rest, rfl, hcond.2⟩
        · exact ⟨hne, a :: L₁, L₂, by simp [hEq], hdist⟩
      · rintro ⟨hne, L₁, L₂, hEq, hdist⟩
        cases L₁ with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hEq
          exact Or.inl hEq.1.symm
        | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at hEq
          exact Or.inr ⟨hne, xs, L₂, hEq.2, hdist⟩
    · rw [ite_eq_right hcond, ih hrest_nd]
      constructor
      · rintro ⟨hne, L₁, L₂, hEq, hdist⟩
        exact ⟨hne, a :: L₁, L₂, by simp [hEq], hdist⟩
      · rintro ⟨hne, L₁, L₂, hEq, hdist⟩
        cases L₁ with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hEq
          rcases hEq with ⟨rfl, rfl⟩
          exact absurd ⟨hne, hdist⟩ hcond
        | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at hEq
          exact ⟨hne, xs, L₂, hEq.2, hdist⟩

/-- If `L` is nodup, starts with `c₀`, and contains an element distinct from `c₀`,
then its last element belongs to `safeSetOfList Φ 𝒞 c₀ L`. -/
private lemma safeSetOfList_nonempty_of_head [DecidableEq V] [DecidableEq C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    {L : List C} (hnodup : L.Nodup) (hhead : L.head? = some c₀) (hex : ∃ d ∈ L, d ≠ c₀) :
    (safeSetOfList Φ 𝒞 c₀ L).Nonempty := by
  cases L with
  | nil => simp at hhead
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst a
    rcases hex with ⟨d, hd, hne⟩
    have hd_rest : d ∈ rest := (List.mem_cons.mp hd).resolve_left hne
    have hrest_ne : rest ≠ [] := fun h => by
      subst h
      exact List.not_mem_nil hd_rest
    obtain ⟨init, last, hEq⟩ := (List.eq_nil_or_concat rest).resolve_left hrest_ne
    have hlast_mem : last ∈ rest := by
      rw [hEq, List.concat_eq_append]
      simp
    have hlast_ne : last ≠ c₀ := fun heq =>
      (List.nodup_cons.mp hnodup).1 (heq ▸ hlast_mem)
    refine ⟨last, (mem_safeSetOfList_iff Φ 𝒞 c₀ hnodup).mpr ⟨hlast_ne, c₀ :: init, [], ?_, by simp⟩⟩
    rw [hEq, List.concat_eq_append]
    simp

private lemma list_split_right_eq_of_nodup {α : Type*} {c : α} {A B A' B' : List α}
    (hnd : (A ++ c :: B).Nodup) (hEq : A ++ c :: B = A' ++ c :: B') : B = B' := by
  induction A generalizing A' with
  | nil =>
    cases A' with
    | nil => exact (List.cons.inj hEq).2
    | cons x xs =>
      have hcA' : c ∉ x :: xs := fun hm =>
        (List.nodup_append.mp (hEq ▸ hnd)).2.2 c hm c List.mem_cons_self rfl
      exact absurd ((List.cons.inj hEq).1 ▸ List.mem_cons_self) hcA'
  | cons x xs ih =>
    cases A' with
    | nil =>
      have hcA : c ∉ x :: xs := fun hm =>
        (List.nodup_append.mp hnd).2.2 c hm c List.mem_cons_self rfl
      exact absurd ((List.cons.inj hEq).1 ▸ List.mem_cons_self) hcA
    | cons y ys =>
      exact ih (List.nodup_cons.mp hnd).2 (List.cons.inj hEq).2

private lemma far_in_canonicalTrace_of_safeSet [DecidableEq V] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ c : C} {X : Assignment V Q}
    {L₁ L₂ : List C}
    (hvt_nd : (violTrace Φ 𝒞 c₀ X T).Nodup)
    (hvt_eq : violTrace Φ 𝒞 c₀ X T = L₁ ++ c :: L₂)
    (hL₂_far : ∀ d ∈ L₂, ¬(sqGraph (Φ.depGraph 𝒞)).Adj c d)
    (hc_viol : Φ.violates c X = true) :
    ∀ y ∈ 𝒞.filter (fun d => Φ.violates d X = true),
      (∃ M₁ M₂ : List C, canonicalTrace Φ 𝒞 c₀ T = M₁ ++ c :: M₂ ∧ y ∈ M₂) →
      ¬(sqGraph (Φ.depGraph 𝒞)).Adj c y := by
  intro y hyV ⟨M₁, M₂, htr_eq, hyM2⟩
  have hfilt : violTrace Φ 𝒞 c₀ X T =
      M₁.filter (fun d => Φ.violates d X) ++ c :: M₂.filter (fun d => Φ.violates d X) := by
    rw [violTrace, htr_eq, List.filter_append, List.filter_cons, ite_eq_left hc_viol]
  have hM2_eq : L₂ = M₂.filter (fun d => Φ.violates d X) :=
    list_split_right_eq_of_nodup (hvt_eq ▸ hvt_nd) (hvt_eq.symm.trans hfilt)
  exact hL₂_far y (hM2_eq ▸ List.mem_filter.mpr ⟨hyM2, (Finset.mem_filter.mp hyV).2⟩)

private lemma filter_violates_eq_filter_mem_violFinset [DecidableEq C]
    (Φ : CSPFormula V Q C) {𝒞 : Finset C} {X : Assignment V Q}
    {L : List C} (hL : ∀ d ∈ L, d ∈ 𝒞) :
    L.filter (fun d => Φ.violates d X) =
      L.filter (fun d => decide (d ∈ 𝒞.filter (fun e => Φ.violates e X = true))) := by
  induction L with
  | nil => rfl
  | cons a tl ih =>
    have haC : a ∈ 𝒞 := hL a List.mem_cons_self
    have htlC : ∀ d ∈ tl, d ∈ 𝒞 := fun d hd => hL d (List.mem_cons_of_mem _ hd)
    have hbool : Φ.violates a X = decide (a ∈ 𝒞.filter (fun e => Φ.violates e X = true)) := by
      cases hv : Φ.violates a X <;> simp [haC, hv]
    simp only [List.filter_cons, hbool, ih htlC]

private lemma canonicalTree_fixed_point_of_flip [DecidableEq V] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) {𝒞 T T' V_X : Finset C} {c₀ c : C}
    (hfixT : canonicalTree Φ 𝒞 c₀ T = T)
    (hagree : ∀ x, x ≠ c → (x ∈ T ↔ x ∈ T'))
    (hc_flipD : c ∈ T ↔ c ∉ T')
    (hcoup : CanonicalTreeFlipCoupling Φ 𝒞 c₀ T T' V_X c) :
    canonicalTree Φ 𝒞 c₀ T' = T' := by
  ext x
  by_cases hxc : x = c
  · subst x
    have h1 : c ∈ canonicalTree Φ 𝒞 c₀ T ↔ c ∈ T := by rw [hfixT]
    have h2 := hcoup.accepted_flip
    tauto
  · have h1 := Finset.ext_iff.mp hcoup.accepted_erase_eq x
    simp only [Finset.mem_erase, hxc, ne_eq, not_false_eq_true, true_and] at h1
    rw [hfixT] at h1
    rw [← h1, hagree x hxc]

private lemma mem_allViol_inter_sol_free_of_flip [Fintype V] [DecidableEq V]
    [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) {𝒞 T T' : Finset C} {c₀ c : C} {X : Assignment V Q}
    (hfixT : canonicalTree Φ 𝒞 c₀ T = T)
    (hfixT' : canonicalTree Φ 𝒞 c₀ T' = T')
    (hT'_sub_VX : T' ⊆ 𝒞.filter (fun d => Φ.violates d X = true))
    (hVX_sub_TR : 𝒞.filter (fun d => Φ.violates d X = true) ⊆ T ∪ canonicalRejected Φ 𝒞 c₀ T)
    (hcoup : CanonicalTreeFlipCoupling Φ 𝒞 c₀ T T'
      (𝒞.filter (fun d => Φ.violates d X = true)) c) :
    X ∈ Φ.allViolSet T' ∩ Φ.solSet (freeConstraints Φ 𝒞 c₀ T') := by
  rw [Finset.mem_inter, CSPFormula.mem_allViolSet_iff, CSPFormula.mem_solSet_iff]
  refine ⟨fun d hd => by
    have hv := (Finset.mem_filter.mp (hT'_sub_VX hd)).2
    simpa [CSPFormula.violates] using hv, fun d hd => ?_⟩
  cases hs : Φ.satisfies d X with
  | true => rfl
  | false =>
    exfalso
    have hdV : d ∈ 𝒞.filter (fun e => Φ.violates e X = true) :=
      Finset.mem_filter.mpr ⟨Finset.sdiff_subset hd, by simp [CSPFormula.violates, hs]⟩
    have hdTR1 : d ∈ (canonicalTree Φ 𝒞 c₀ T ∪ canonicalRejected Φ 𝒞 c₀ T) ∩
        𝒞.filter (fun e => Φ.violates e X = true) :=
      Finset.mem_inter.mpr ⟨by rw [hfixT]; exact hVX_sub_TR hdV, hdV⟩
    have hdTR2 := Finset.mem_inter.mp (hcoup.visited_inter_eq ▸ hdTR1)
    rw [hfixT'] at hdTR2
    exact (Finset.mem_sdiff.mp hd).2 hdTR2.1

/-- Flip-invariance properties of `T' = toggleElem T c` for `c ∈ safeSet Φ 𝒞 c₀ X T`
(Section 6.4, proof of **Lemma 6.4**). -/
structure RouteFlipInvariance [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [∀ v, DecidableEq (Q v)] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) (𝒞 T : Finset C) (c₀ c : C) (X : Assignment V Q) : Prop where
  /-- The toggled constraint set `T △ {c}` remains a $2$-tree in `𝔗_{𝒞, c₀}`. -/
  mem_twoTrees : toggleElem T c ∈ Φ.twoTrees 𝒞 c₀
  /-- The assignment `X` remains in `allViolSet (T △ {c}) ∩ solSet (free(T △ {c}))`. -/
  mem_support :
    X ∈ Φ.allViolSet (toggleElem T c) ∩ Φ.solSet (freeConstraints Φ 𝒞 c₀ (toggleElem T c))
  /-- The safe set is invariant under toggling `c`: `𝒜(X, T △ {c}) = 𝒜(X, T)`. -/
  safeSet_eq : safeSet Φ 𝒞 c₀ X (toggleElem T c) = safeSet Φ 𝒞 c₀ X T

private lemma violFinset_sandwich_of_mem_support [Fintype V] [DecidableEq V]
    [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C} {X : Assignment V Q}
    (hT_sub : T ⊆ 𝒞) (hX : X ∈ Φ.allViolSet T ∩ Φ.solSet (freeConstraints Φ 𝒞 c₀ T)) :
    T ⊆ 𝒞.filter (fun d => Φ.violates d X = true) ∧
      𝒞.filter (fun d => Φ.violates d X = true) ⊆ T ∪ canonicalRejected Φ 𝒞 c₀ T := by
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
  · have hv := (CSPFormula.mem_allViolSet_iff Φ T X).mp (Finset.mem_inter.mp hX).1 d hd
    exact Finset.mem_filter.mpr ⟨hT_sub hd, by simp [CSPFormula.violates, hv]⟩
  · have hdsat := (CSPFormula.mem_solSet_iff Φ _ X).mp (Finset.mem_inter.mp hX).2
    by_contra hnot
    have hs := hdsat d (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hd).1, hnot⟩)
    have hv := (Finset.mem_filter.mp hd).2
    simp [CSPFormula.violates, hs] at hv

/-- **Key invariance of `Route` (Section 6.4, proof of Lemma 6.4)**:
for any `T ∈ 𝔗_{𝒞, c₀}`, `X ∈ allViolSet T ∩ solSet (free(T))`, and `c ∈ 𝒜(X, T)`,
setting `T' = T △ {c}` preserves membership in `𝔗_{𝒞, c₀}`, satisfaction/violation support,
the violated trace, and the safe set `𝒜(X, T') = 𝒜(X, T)`. -/
theorem route_flip_invariance [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [∀ v, DecidableEq (Q v)] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ c : C}
    {X : Assignment V Q}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀)
    (hX : X ∈ Φ.allViolSet T ∩ Φ.solSet (freeConstraints Φ 𝒞 c₀ T))
    (hc : c ∈ safeSet Φ 𝒞 c₀ X T) :
    RouteFlipInvariance Φ 𝒞 T c₀ c X := by
  set T' := toggleElem T c
  set V_X : Finset C := 𝒞.filter (fun d => Φ.violates d X = true)
  rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨hT_sub, hc₀T, _⟩
  have hc₀C : c₀ ∈ 𝒞 := hT_sub hc₀T
  have hspecT := canonicalTreeState_spec Φ hc₀C hc₀T
  have hfixT : canonicalTree Φ 𝒞 c₀ T = T := canonicalTree_fixed_point Φ hT
  obtain ⟨hT_sub_VX, hVX_sub_TR⟩ := violFinset_sandwich_of_mem_support Φ hT_sub hX
  have hvt_nd : (violTrace Φ 𝒞 c₀ X T).Nodup := hspecT.trace_nodup.filter _
  obtain ⟨hc_ne, L₁, L₂, hvt_eq, hL₂_far⟩ := (mem_safeSetOfList_iff Φ 𝒞 c₀ hvt_nd).mp hc
  have hc_in_vt : c ∈ violTrace Φ 𝒞 c₀ X T := by rw [hvt_eq]; simp
  have hc_viol : Φ.violates c X = true := (List.mem_filter.mp hc_in_vt).2
  have hc_in_TR : c ∈ canonicalTree Φ 𝒞 c₀ T ∪ canonicalRejected Φ 𝒞 c₀ T :=
    (hspecT.trace_set c).mp (List.mem_filter.mp hc_in_vt).1
  have hc_in_VX : c ∈ V_X :=
    Finset.mem_filter.mpr ⟨Finset.union_subset hspecT.accepted_sub hspecT.rejected_sub hc_in_TR,
      hc_viol⟩
  have hagree : ∀ x, x ≠ c → (x ∈ T ↔ x ∈ T') := fun _ hne => (mem_toggleElem_of_ne T hne).symm
  have hc_flipD : c ∈ T ↔ c ∉ T' := (mem_toggleElem_self_iff T c).not_left.symm
  have hc₀_in_T' : c₀ ∈ T' := (hagree c₀ hc_ne.symm).mp hc₀T
  have hT'_sub_VX : T' ⊆ V_X := fun x hx =>
    if hxc : x = c then hxc ▸ hc_in_VX else hT_sub_VX ((hagree x hxc).mpr hx)
  have hcoup := canonicalTreeState_flip_coupling Φ hc_ne hT_sub_VX hT'_sub_VX hagree hc_flipD
    (far_in_canonicalTrace_of_safeSet Φ hvt_nd hvt_eq hL₂_far hc_viol)
    hc_in_TR (hfixT.symm ▸ hVX_sub_TR)
  have hfixT' := canonicalTree_fixed_point_of_flip Φ hfixT hagree hc_flipD hcoup
  have hspecT' := canonicalTreeState_spec Φ hc₀C hc₀_in_T'
  have htr1_sub : ∀ d ∈ canonicalTrace Φ 𝒞 c₀ T, d ∈ 𝒞 := fun d hd =>
    Finset.union_subset hspecT.accepted_sub hspecT.rejected_sub ((hspecT.trace_set d).mp hd)
  have htr2_sub : ∀ d ∈ canonicalTrace Φ 𝒞 c₀ T', d ∈ 𝒞 := fun d hd =>
    Finset.union_subset hspecT'.accepted_sub hspecT'.rejected_sub ((hspecT'.trace_set d).mp hd)
  have hT'_mem : T' ∈ Φ.twoTrees 𝒞 c₀ := hfixT' ▸ canonicalTree_mem_twoTrees Φ hc₀C hc₀_in_T'
  refine ⟨hT'_mem,
    mem_allViol_inter_sol_free_of_flip Φ hfixT hfixT' hT'_sub_VX hVX_sub_TR hcoup, ?_⟩
  rw [safeSet, safeSet, violTrace, violTrace,
    filter_violates_eq_filter_mem_violFinset Φ htr2_sub,
    filter_violates_eq_filter_mem_violFinset Φ htr1_sub, hcoup.trace_filter_eq]

end SafeSetAndInvariance

/-! ### 2. Algorithm 7 (`Route`) and Lemma 6.4 (`lem:samp-parity-pairing`) -/

section Marking

variable {V : Type*} {Q : V → Type*} {C : Type*} [DecidableEq V] [DecidableEq C]

/-- State of the backwards marking pass in Algorithm 7. -/
structure RouteMarks (C : Type*) where
  /-- Vertices of the square graph adjacent to a later violated vertex. -/
  blocked : Finset C
  /-- Safe choices seen so far. -/
  safe : Finset C
  /-- Oracle calls made so far. -/
  queries : ℕ
  /-- Work done so far. -/
  steps : ℕ

/-- Query a recorded vertex, then for a violation check safety against earlier marks and
traverse both adjacency layers. The vertex's own mark is excluded. -/
@[expose] noncomputable def markVertex (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (X : Assignment V Q) (s : RouteMarks C) (c : C) : RouteMarks C :=
  let t := s.steps + (Φ.vbl c).card + 2
  if Φ.violates c X then
    let marks := collectScan (fun d => d ≠ c) (depList Φ 𝒞 c ++ twoHopList Φ 𝒞 c) s.blocked
    let A := if c ≠ c₀ ∧ c ∉ s.blocked then insert c s.safe else s.safe
    ⟨marks.1, A, s.queries + 1, t + marks.2⟩
  else ⟨s.blocked, s.safe, s.queries + 1, t⟩

/-- Pop entries from the trace stack until it is empty. -/
@[expose] noncomputable def markTrace (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (X : Assignment V Q) (rev : List C) : RouteMarks C :=
  rev.foldl (markVertex Φ 𝒞 c₀ X) ⟨∅, ∅, 0, 0⟩

private lemma markTrace_cons (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (X : Assignment V Q) (c : C) (L : List C) :
    markTrace Φ 𝒞 c₀ X (c :: L).reverse =
      markVertex Φ 𝒞 c₀ X (markTrace Φ 𝒞 c₀ X L.reverse) c := by
  simp [markTrace]

private lemma markTrace_spec (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (X : Assignment V Q) (L : List C) :
    let s := markTrace Φ 𝒞 c₀ X L.reverse
    let B := L.filter (fun d => Φ.violates d X)
    (∀ x, x ∈ s.blocked ↔ ∃ d ∈ B, (sqGraph (Φ.depGraph 𝒞)).Adj x d) ∧
      s.safe = safeSetOfList Φ 𝒞 c₀ B := by
  induction L with
  | nil => simp [markTrace, safeSetOfList]
  | cons c L ih =>
    dsimp only at ih ⊢
    rw [markTrace_cons, List.filter_cons]
    by_cases hc : Φ.violates c X = true
    · simp only [hc, ↓reduceIte, markVertex, collectScan_val, safeSetOfList]
      constructor
      · intro x
        simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset, List.mem_append,
          mem_depList, mem_twoHopList, List.mem_cons, ih.1, sqGraph]
        grind only
      · have he : c ∉ (markTrace Φ 𝒞 c₀ X L.reverse).blocked ↔
            ∀ d ∈ L.filter (fun d => Φ.violates d X), ¬(sqGraph (Φ.depGraph 𝒞)).Adj c d := by
          rw [ih.1]
          simp
        simp only [he, ih.2]
    · simpa only [hc, Bool.false_eq_true, ↓reduceIte, markVertex] using ih

private lemma markTrace_cost (Φ : CSPFormula V Q C) {𝒞 : Finset C} (c₀ : C)
    {D k : ℕ} (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k)
    (X : Assignment V Q) (L : List C) (hL : ∀ c ∈ L, c ∈ 𝒞) :
    (markTrace Φ 𝒞 c₀ X L.reverse).queries = L.length ∧
    (markTrace Φ 𝒞 c₀ X L.reverse).steps ≤ (k + 2 + D + D ^ 2) * L.length := by
  induction L with
  | nil => simp [markTrace]
  | cons c L ih =>
    obtain ⟨hq, ht⟩ := ih fun d hd => hL d (List.mem_cons_of_mem c hd)
    have hc := hL c List.mem_cons_self
    have h1 := hk c hc
    have h2 := hD c hc
    have h3 := twoHopList_length_le Φ hD hc
    rw [markTrace_cons, List.length_cons, Nat.mul_succ]
    dsimp only [markVertex]
    split
    · simp only [collectScan_steps, List.length_append, depList_length, hq, true_and]
      omega
    · simp only [hq, true_and]
      omega

variable [LinearOrder C]

private lemma isolated_safe (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    (h : depList Φ 𝒞 c₀ = []) (T : Finset C) (X : Assignment V Q) :
    safeSet Φ 𝒞 c₀ X T = ∅ := by
  have he : ¬(distTwoCandidates Φ 𝒞 {c₀} ∅).Nonempty := by
    rintro ⟨d, hd⟩
    obtain ⟨_, _, _, hn, c, hc, hdc⟩ := (mem_distTwoCandidates_iff _ _ _ _ _).mp hd
    obtain rfl := Finset.mem_singleton.mp hc
    obtain ⟨u, _, hu⟩ := hdc.2.resolve_left (hn c (Finset.mem_singleton_self c))
    have := (mem_depList Φ 𝒞 c u).mpr hu
    simp [h] at this
  rw [safeSet, violTrace, canonicalTrace, canonicalTreeState,
    canonicalTreeLoop_of_not_nonempty _ _ _ _ _ _ he]
  simp [List.filter_cons]
  split <;> simp [safeSetOfList]

/-- Compute the safe choices and their costs. An isolated root cannot have a safe nonroot
vertex. Otherwise the stack is built once and scanned once. -/
@[expose] noncomputable def routeWork (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (T : Finset C) (X : Assignment V Q) : CostedOutcome (Finset C) :=
  if depList Φ 𝒞 c₀ = [] then ⟨∅, 0, 1⟩
  else
    let r := routeTrace Φ 𝒞 c₀ T
    let m := markTrace Φ 𝒞 c₀ X r.1
    ⟨m.safe, m.queries, 1 + r.2 + m.steps⟩

lemma routeWork_val (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (T : Finset C) (X : Assignment V Q) :
    (routeWork Φ 𝒞 c₀ T X).val = safeSet Φ 𝒞 c₀ X T := by
  rw [routeWork]
  split
  · rename_i h
    exact (isolated_safe Φ h T X).symm
  · rename_i h
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ h
    have hc₀ := ((mem_depList Φ 𝒞 c₀ d).mp hd).2.1
    dsimp only
    rw [routeTrace_val Φ T hc₀]
    have hm := (markTrace_spec Φ 𝒞 c₀ X (canonicalTrace Φ 𝒞 c₀ T)).2
    simpa only [safeSet, violTrace, canonicalTrace, List.reverse_reverse] using hm

private lemma route_work_arith {D k m n : ℕ} (hD : 0 < D) (hm : 0 < m)
    (hn : n ≤ (D ^ 2 + 1) * m) :
    1 + ((D ^ 2 + 2 * D + 2) * m + n) + (k + 2 + D + D ^ 2) * n ≤
      (k + 1) * (D + 1) ^ 4 * m := by
  refine (Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add_left hn _) _)
    (Nat.mul_le_mul_left _ hn)).trans ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hD.ne'
  simp only [Nat.succ_eq_add_one]
  ring_nf
  omega

/-- Exact operations of the forward and backward traversals satisfy the route bounds. -/
lemma routeWork_cost (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C} {D k : ℕ}
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k)
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) (X : Assignment V Q) :
    (routeWork Φ 𝒞 c₀ T X).queries ≤ (D ^ 2 + 1) * T.card ∧
      (routeWork Φ 𝒞 c₀ T X).steps ≤ (k + 1) * (D + 1) ^ 4 * T.card := by
  obtain ⟨hsub, hc, _⟩ := (Φ.mem_twoTrees_iff _ _ _).mp hT
  have ht := Finset.card_pos.mpr ⟨c₀, hc⟩
  rw [routeWork]
  split
  · exact ⟨Nat.zero_le _, Nat.succ_le_of_lt (by positivity)⟩
  · rename_i h
    have hd : 0 < D := by
      have hp := List.length_pos_iff.mpr h
      rw [depList_length] at hp
      exact hp.trans_le (hD c₀ (hsub hc))
    obtain ⟨hr, hl, hm⟩ := routeTrace_bounds Φ hD hT
    let r := routeTrace Φ 𝒞 c₀ T
    have hrev := markTrace_cost Φ c₀ hD hk X r.1.reverse
      (fun c h => hm c (List.mem_reverse.mp h))
    rw [List.reverse_reverse, List.length_reverse] at hrev
    exact ⟨hrev.1.le.trans hl, (Nat.add_le_add (Nat.add_le_add_left hr _) hrev.2).trans
      (route_work_arith hd ht hl)⟩

end Marking

section ParityRouting

variable {V : Type*} {Q : V → Type*} {C : Type*}

/-- The last operation of Algorithm 7, including the draw when a safe choice exists. -/
@[expose] noncomputable def routeChoice [DecidableEq C] (T : Finset C) (X : Assignment V Q)
    (A : Finset C) (q t : ℕ) : CostedPMF (Finset C × Assignment V Q) :=
  if hA : A.Nonempty then
    have : Nonempty {c : C // c ∈ A} := ⟨⟨hA.choose, hA.choose_spec⟩⟩
    (uniformPMF {c : C // c ∈ A}).map fun c => ⟨(toggleElem T c.1, X), q, t⟩
  else
    PMF.pure ⟨(T, X), q, t⟩

/-- **Algorithm 7 (`alg:samp-route`, `Route`)**: parity-pairing randomized transport on
tree-assignment pairs `(T, X)`, preserving `X` and flipping a uniformly random `c ∈ 𝒜(X, T)`
when nonempty. -/
@[expose] noncomputable def routePMF [DecidableEq V] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (T : Finset C) (X : Assignment V Q) : CostedPMF (Finset C × Assignment V Q) :=
  let r := routeWork Φ 𝒞 c₀ T X
  routeChoice T X r.val r.queries (r.steps + 1)

lemma routePMF_support_finite [DecidableEq V] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) (X : Assignment V Q) :
    (routePMF Φ 𝒞 c₀ T X).support.Finite := by
  unfold routePMF routeChoice
  dsimp only
  split_ifs with hA
  · rw [PMF.support_map]
    exact (Set.toFinite _).image _
  · simp [PMF.support_pure]

lemma routePMF_hasFiniteCost [DecidableEq V] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) (X : Assignment V Q) :
    HasFiniteCost (routePMF Φ 𝒞 c₀ T X) :=
  ⟨pmf_summable_of_finite_support (routePMF_support_finite Φ 𝒞 c₀ T X) _,
   pmf_summable_of_finite_support (routePMF_support_finite Φ 𝒞 c₀ T X) _⟩

lemma routePMF_assignment_invariant [DecidableEq V] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) (X : Assignment V Q)
    {s : CostedOutcome (Finset C × Assignment V Q)} (hs : s ∈ (routePMF Φ 𝒞 c₀ T X).support) :
    s.val.2 = X := by
  unfold routePMF routeChoice at hs
  dsimp only at hs
  split_ifs at hs with hA
  · obtain ⟨c, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    rfl
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hs
    rw [hs]

lemma routePMF_prob_fst [DecidableEq V] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (T T' : Finset C) (X : Assignment V Q) :
    pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.val.1 = T') =
      if (safeSet Φ 𝒞 c₀ X T).Nonempty then
        if ∃ c ∈ safeSet Φ 𝒞 c₀ X T, toggleElem T c = T' then
          ((safeSet Φ 𝒞 c₀ X T).card : ℝ)⁻¹
        else 0
      else if T = T' then 1 else 0 := by
  classical
  rw [routePMF, routeWork_val, routeChoice]
  by_cases hA : (safeSet Φ 𝒞 c₀ X T).Nonempty
  · rw [dite_eq_left hA, ite_eq_left hA]
    have : Nonempty {c : C // c ∈ safeSet Φ 𝒞 c₀ X T} := ⟨⟨hA.choose, hA.choose_spec⟩⟩
    rw [pmfProb_map, pmfProb_uniformOfFintype, Fintype.card_coe]
    by_cases hex : ∃ c ∈ safeSet Φ 𝒞 c₀ X T, toggleElem T c = T'
    · rw [ite_eq_left hex]
      rcases hex with ⟨c, hcA, hEq⟩
      have huniq : Finset.univ.filter (fun x : {c : C // c ∈ safeSet Φ 𝒞 c₀ X T} =>
          toggleElem T x.1 = T') = {⟨c, hcA⟩} := by
        ext ⟨x, hxA⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Subtype.mk.injEq]
        exact ⟨fun hxEq => toggleElem_injective T (hxEq.trans hEq.symm), fun h => h ▸ hEq⟩
      rw [huniq, Finset.card_singleton, Nat.cast_one, one_div]
    · rw [ite_eq_right hex]
      have hemp : Finset.univ.filter (fun x : {c : C // c ∈ safeSet Φ 𝒞 c₀ X T} =>
          toggleElem T x.1 = T') = ∅ := by
        ext ⟨x, hxA⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact fun h => hex ⟨x, hxA, h⟩
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
  · rw [dite_eq_right hA, ite_eq_right hA, pmfProb_pure]

private lemma erase_nonempty_of_mem_ne_singleton [DecidableEq C] {T : Finset C} {c₀ : C}
    (hc₀T : c₀ ∈ T) (hne : T ≠ {c₀}) : (T.erase c₀).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  apply hne
  ext x
  simp only [Finset.mem_singleton]
  refine ⟨fun hx => ?_, fun hx => hx ▸ hc₀T⟩
  by_contra hxc
  exact Finset.notMem_empty x (hemp ▸ Finset.mem_erase.mpr ⟨hxc, hx⟩)

private lemma safeSet_singleton_eq_empty [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [DecidableEq C] [LinearOrder C] (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    (hc₀ : c₀ ∈ 𝒞) {X : Assignment V Q} (hsat : X ∈ Φ.solSet (𝒞.erase c₀)) :
    safeSet Φ 𝒞 c₀ X {c₀} = ∅ := by
  have hspec := canonicalTreeState_spec Φ hc₀ (Finset.mem_singleton_self c₀)
  have hnd : (violTrace Φ 𝒞 c₀ X {c₀}).Nodup := hspec.trace_nodup.filter _
  ext c
  rw [safeSet, mem_safeSetOfList_iff Φ 𝒞 c₀ hnd]
  simp only [Finset.notMem_empty, iff_false]
  rintro ⟨hne, L₁, L₂, hEq, _⟩
  have hcmem : c ∈ violTrace Φ 𝒞 c₀ X {c₀} := by rw [hEq]; simp
  have hc_tr := (List.mem_filter.mp hcmem).1
  have hc_v := (List.mem_filter.mp hcmem).2
  have hcC : c ∈ 𝒞 :=
    Finset.union_subset hspec.accepted_sub hspec.rejected_sub ((hspec.trace_set c).mp hc_tr)
  have hs := (CSPFormula.mem_solSet_iff Φ (𝒞.erase c₀) X).mp hsat c
    (Finset.mem_erase.mpr ⟨hne, hcC⟩)
  simp [CSPFormula.violates, hs] at hc_v

private lemma safeSet_nonempty_of_nonexceptional [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [∀ v, DecidableEq (Q v)] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C} (hc₀ : c₀ ∈ 𝒞)
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) {X : Assignment V Q}
    (hX : X ∈ Φ.allViolSet T ∩ Φ.solSet (freeConstraints Φ 𝒞 c₀ T))
    (hnot : ¬(T = {c₀} ∧ X ∈ Φ.solSet (𝒞.erase c₀))) :
    (safeSet Φ 𝒞 c₀ X T).Nonempty := by
  rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨_, hc₀T, _⟩
  have hspec := canonicalTreeState_spec Φ hc₀ hc₀T
  have hfix : canonicalTree Φ 𝒞 c₀ T = T := canonicalTree_fixed_point Φ hT
  have hhead_tr : (canonicalTrace Φ 𝒞 c₀ T).head? = some c₀ := canonicalTrace_head? Φ 𝒞 T c₀
  have hc0_viol : Φ.violates c₀ X = true := by
    have := (CSPFormula.mem_allViolSet_iff Φ T X).mp (Finset.mem_inter.mp hX).1 c₀ hc₀T
    simp [CSPFormula.violates, this]
  have hhead_vt : (violTrace Φ 𝒞 c₀ X T).head? = some c₀ := by
    rw [violTrace]
    cases htr : canonicalTrace Φ 𝒞 c₀ T with
    | nil => rw [htr] at hhead_tr; simp at hhead_tr
    | cons a rest =>
      rw [htr] at hhead_tr
      simp only [List.head?_cons, Option.some.injEq] at hhead_tr
      subst a
      simp [hc0_viol]
  have hex : ∃ d ∈ violTrace Φ 𝒞 c₀ X T, d ≠ c₀ := by
    by_cases hT1 : T = {c₀}
    · have hnot_sat : X ∉ Φ.solSet (𝒞.erase c₀) := fun hs => hnot ⟨hT1, hs⟩
      rw [CSPFormula.mem_solSet_iff] at hnot_sat
      push Not at hnot_sat
      obtain ⟨d, hd, hds⟩ := hnot_sat
      have hd_viol : Φ.violates d X = true := by
        cases h : Φ.satisfies d X
        · simp [CSPFormula.violates, h]
        · exact absurd h hds
      have hd_TR : d ∈ T ∪ canonicalRejected Φ 𝒞 c₀ T := by
        by_contra hn
        have hs := (CSPFormula.mem_solSet_iff Φ _ X).mp (Finset.mem_inter.mp hX).2 d
          (Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hd).2, hn⟩)
        exact hds hs
      have hd_tr : d ∈ canonicalTrace Φ 𝒞 c₀ T := by
        rw [hspec.trace_set, hfix]
        exact hd_TR
      exact ⟨d, List.mem_filter.mpr ⟨hd_tr, hd_viol⟩, (Finset.mem_erase.mp hd).1⟩
    · obtain ⟨d, hd⟩ := erase_nonempty_of_mem_ne_singleton hc₀T hT1
      have hdT : d ∈ T := Finset.mem_of_mem_erase hd
      have hd_tr : d ∈ canonicalTrace Φ 𝒞 c₀ T := by
        rw [hspec.trace_set, hfix]
        exact Finset.mem_union_left _ hdT
      have hd_v : Φ.violates d X = true := by
        have := (CSPFormula.mem_allViolSet_iff Φ T X).mp (Finset.mem_inter.mp hX).1 d hdT
        simp [CSPFormula.violates, this]
      exact ⟨d, List.mem_filter.mpr ⟨hd_tr, hd_v⟩, (Finset.mem_erase.mp hd).1⟩
  exact safeSetOfList_nonempty_of_head Φ 𝒞 c₀ (hspec.trace_nodup.filter _) hhead_vt hex

private lemma treeWeight_mul_treeCondMeasure_eq_zero_of_solSet_erase [Fintype V] [DecidableEq V]
    [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)]
    [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C} {X : Assignment V Q}
    (hpos : ∀ 𝒟 ⊆ 𝒞, 0 < Φ.partitionFun 𝒟)
    (hsat : X ∈ Φ.solSet (𝒞.erase c₀)) (hT : T ∈ Φ.twoTrees 𝒞 c₀) (hne : T ≠ {c₀}) :
    treeWeight Φ 𝒞 c₀ T * treeCondMeasure Φ 𝒞 c₀ T X = 0 := by
  rw [treeWeight_mul_treeCondMeasure Φ hT hpos X, ite_eq_right]
  intro hXT
  rcases (Φ.mem_twoTrees_iff 𝒞 c₀ T).mp hT with ⟨hT_sub, hc₀T, _⟩
  obtain ⟨d, hd⟩ := erase_nonempty_of_mem_ne_singleton hc₀T hne
  have hs := (CSPFormula.mem_solSet_iff Φ (𝒞.erase c₀) X).mp hsat d
    (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hd).1, hT_sub (Finset.mem_of_mem_erase hd)⟩)
  have hv := (CSPFormula.mem_allViolSet_iff Φ T X).mp (Finset.mem_inter.mp hXT).1 d
    (Finset.mem_of_mem_erase hd)
  simp [hs] at hv

private lemma singleton_mem_allViol_inter_free_of_exceptional [Fintype V] [DecidableEq V]
    [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C} {X : Assignment V Q}
    (hviol : Φ.violates c₀ X = true) (hsat : X ∈ Φ.solSet (𝒞.erase c₀)) :
    X ∈ Φ.allViolSet {c₀} ∩ Φ.solSet (freeConstraints Φ 𝒞 c₀ {c₀}) := by
  refine Finset.mem_inter.mpr ⟨?_, ?_⟩
  · rw [CSPFormula.mem_allViolSet_iff]
    intro c hc
    rw [Finset.mem_singleton.mp hc]
    simpa [CSPFormula.violates] using hviol
  · rw [CSPFormula.mem_solSet_iff]
    intro c hc
    have hcE : c ∈ 𝒞.erase c₀ := Finset.mem_erase.mpr ⟨fun h => by
      subst c
      exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_union_left _ (Finset.mem_singleton_self c₀)),
      Finset.sdiff_subset hc⟩
    exact (CSPFormula.mem_solSet_iff Φ (𝒞.erase c₀) X).mp hsat c hcE

private lemma route_transport_nonempty_term [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) {𝒞 T T' : Finset C} {c₀ : C} {X : Assignment V Q}
    (hpos : ∀ 𝒟 ⊆ 𝒞, 0 < Φ.partitionFun 𝒟)
    (parity : Bool) (hT : T ∈ Φ.twoTrees 𝒞 c₀) (hT' : T' ∈ Φ.twoTrees 𝒞 c₀)
    (hX' : X ∈ Φ.allViolSet T' ∩ Φ.solSet (freeConstraints Φ 𝒞 c₀ T'))
    (hA' : (safeSet Φ 𝒞 c₀ X T').Nonempty) (hpar' : Even T'.card ↔ parity = true) :
    (if (Even T.card ↔ parity = false) then
      treeWeight Φ 𝒞 c₀ T * treeCondMeasure Φ 𝒞 c₀ T X else 0) *
      pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.val.1 = T') =
    if T ∈ (safeSet Φ 𝒞 c₀ X T').image (toggleElem T') then
      (Φ.partitionFun (𝒞.erase c₀) : ℝ)⁻¹ * ((safeSet Φ 𝒞 c₀ X T').card : ℝ)⁻¹
    else 0 := by
  set A := safeSet Φ 𝒞 c₀ X T'
  by_cases hmem : T ∈ A.image (toggleElem T')
  · rw [ite_eq_left hmem]
    rcases Finset.mem_image.mp hmem with ⟨c, hcA, rfl⟩
    have hinv := route_flip_invariance Φ hT' hX' hcA
    have hparT : Even (toggleElem T' c).card ↔ parity = false := by
      rw [toggleElem_card_parity, ← Nat.not_even_iff_odd, hpar']
      cases parity <;> simp
    rw [ite_eq_left hparT, treeWeight_mul_treeCondMeasure Φ hinv.mem_twoTrees hpos X,
      ite_eq_left hinv.mem_support, routePMF_prob_fst, hinv.safeSet_eq, ite_eq_left hA']
    have hex : ∃ c' ∈ A, toggleElem (toggleElem T' c) c' = T' :=
      ⟨c, hcA, toggleElem_involutive T' c⟩
    rw [ite_eq_left hex]
  · rw [ite_eq_right hmem]
    by_cases hparT : Even T.card ↔ parity = false
    · rw [ite_eq_left hparT, treeWeight_mul_treeCondMeasure Φ hT hpos X]
      by_cases hXT : X ∈ Φ.allViolSet T ∩ Φ.solSet (freeConstraints Φ 𝒞 c₀ T)
      · rw [ite_eq_left hXT, routePMF_prob_fst]
        split_ifs with hAT hex hTeq
        · exfalso
          rcases hex with ⟨c, hcAT, rfl⟩
          have hinv := route_flip_invariance Φ hT hXT hcAT
          have hcA : c ∈ A := by
            dsimp only [A]
            rw [hinv.safeSet_eq]
            exact hcAT
          exact hmem (Finset.mem_image.mpr ⟨c, hcA, toggleElem_involutive T c⟩)
        · simp
        · subst hTeq
          rw [hpar'] at hparT
          cases parity <;> simp at hparT
        · simp
      · rw [ite_eq_right hXT, zero_mul]
    · rw [ite_eq_right hparT, zero_mul]

private lemma route_transport_nonempty [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) {𝒞 T' : Finset C} {c₀ : C} {X : Assignment V Q}
    (hpos : ∀ 𝒟 ⊆ 𝒞, 0 < Φ.partitionFun 𝒟)
    (parity : Bool) (hT' : T' ∈ Φ.twoTrees 𝒞 c₀)
    (hX' : X ∈ Φ.allViolSet T' ∩ Φ.solSet (freeConstraints Φ 𝒞 c₀ T'))
    (hA' : (safeSet Φ 𝒞 c₀ X T').Nonempty) (hpar' : Even T'.card ↔ parity = true) :
    ∑ T ∈ Φ.twoTrees 𝒞 c₀,
      (if (Even T.card ↔ parity = false) then
        treeWeight Φ 𝒞 c₀ T * treeCondMeasure Φ 𝒞 c₀ T X else 0) *
        pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.val.1 = T') =
    (Φ.partitionFun (𝒞.erase c₀) : ℝ)⁻¹ := by
  set A := safeSet Φ 𝒞 c₀ X T'
  rw [Finset.sum_congr rfl fun T hT =>
    route_transport_nonempty_term Φ hpos parity hT hT' hX' hA' hpar', ← Finset.sum_filter]
  have hsub : A.image (toggleElem T') ⊆ Φ.twoTrees 𝒞 c₀ := by
    intro T hT
    rcases Finset.mem_image.mp hT with ⟨c, hcA, rfl⟩
    exact (route_flip_invariance Φ hT' hX' hcA).mem_twoTrees
  have hfilt : (Φ.twoTrees 𝒞 c₀).filter (fun T => T ∈ A.image (toggleElem T')) =
      A.image (toggleElem T') := by
    ext T
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun h => hsub h
  rw [hfilt, Finset.sum_const, nsmul_eq_mul,
    Finset.card_image_of_injOn (toggleElem_injective T').injOn]
  have hAne : ((safeSet Φ 𝒞 c₀ X T').card : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Finset.card_pos.mpr hA')
  dsimp only [A]
  field_simp [hAne]

private lemma route_transport_zero_of_notMem_support [Fintype V] [DecidableEq V]
    [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)]
    [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) {𝒞 T' : Finset C} {c₀ : C} {X : Assignment V Q}
    (hpos : ∀ 𝒟 ⊆ 𝒞, 0 < Φ.partitionFun 𝒟)
    (parity : Bool) (hX' : X ∉ Φ.allViolSet T' ∩ Φ.solSet (freeConstraints Φ 𝒞 c₀ T')) :
    ∑ T ∈ Φ.twoTrees 𝒞 c₀,
      (if (Even T.card ↔ parity = false) then
        treeWeight Φ 𝒞 c₀ T * treeCondMeasure Φ 𝒞 c₀ T X else 0) *
        pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.val.1 = T') = 0 := by
  refine Finset.sum_eq_zero fun T hT => ?_
  by_cases hpar : Even T.card ↔ parity = false
  · rw [ite_eq_left hpar, treeWeight_mul_treeCondMeasure Φ hT hpos X]
    by_cases hXT : X ∈ Φ.allViolSet T ∩ Φ.solSet (freeConstraints Φ 𝒞 c₀ T)
    · rw [ite_eq_left hXT, routePMF_prob_fst]
      split_ifs with hAT hex hTeq
      · exfalso
        rcases hex with ⟨c, hcAT, rfl⟩
        exact hX' (route_flip_invariance Φ hT hXT hcAT).mem_support
      · simp
      · subst hTeq
        exact absurd hXT hX'
      · simp
    · rw [ite_eq_right hXT, zero_mul]
  · rw [ite_eq_right hpar, zero_mul]

private lemma route_transport_zero_of_wrong_parity [Fintype V] [DecidableEq V]
    [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)]
    [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) {𝒞 T' : Finset C} {c₀ : C} {X : Assignment V Q}
    (hc₀ : c₀ ∈ 𝒞) (hpos : ∀ 𝒟 ⊆ 𝒞, 0 < Φ.partitionFun 𝒟)
    (parity : Bool)
    (hnonex : ¬(Φ.violates c₀ X = true ∧ X ∈ Φ.solSet (𝒞.erase c₀)))
    (hpar' : ¬(Even T'.card ↔ parity = true)) :
    ∑ T ∈ Φ.twoTrees 𝒞 c₀,
      (if (Even T.card ↔ parity = false) then
        treeWeight Φ 𝒞 c₀ T * treeCondMeasure Φ 𝒞 c₀ T X else 0) *
        pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.val.1 = T') = 0 := by
  refine Finset.sum_eq_zero fun T hT => ?_
  by_cases hpar : Even T.card ↔ parity = false
  · rw [ite_eq_left hpar, treeWeight_mul_treeCondMeasure Φ hT hpos X]
    by_cases hXT : X ∈ Φ.allViolSet T ∩ Φ.solSet (freeConstraints Φ 𝒞 c₀ T)
    · rw [ite_eq_left hXT, routePMF_prob_fst]
      split_ifs with hAT hex hTeq
      · exfalso
        rcases hex with ⟨c, _, rfl⟩
        apply hpar'
        rw [toggleElem_card_parity, ← Nat.not_even_iff_odd, hpar]
        cases parity <;> simp
      · simp
      · exfalso
        have hnot_ex : ¬(T = {c₀} ∧ X ∈ Φ.solSet (𝒞.erase c₀)) := by
          rintro ⟨rfl, hs⟩
          have hv : Φ.violates c₀ X = true := by
            have := (CSPFormula.mem_allViolSet_iff Φ {c₀} X).mp (Finset.mem_inter.mp hXT).1 c₀
              (Finset.mem_singleton_self c₀)
            simp [CSPFormula.violates, this]
          exact hnonex ⟨hv, hs⟩
        exact hAT (safeSet_nonempty_of_nonexceptional Φ hc₀ hT hXT hnot_ex)
      · simp
    · rw [ite_eq_right hXT, zero_mul]
  · rw [ite_eq_right hpar, zero_mul]

private lemma routePMF_even_to_odd_exceptional [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) {𝒞 T' : Finset C} {c₀ : C} {X : Assignment V Q}
    (hc₀ : c₀ ∈ 𝒞) (hpos : ∀ 𝒟 ⊆ 𝒞, 0 < Φ.partitionFun 𝒟)
    (hT' : T' ∈ Φ.twoTrees 𝒞 c₀)
    (hexcept : Φ.violates c₀ X = true ∧ X ∈ Φ.solSet (𝒞.erase c₀)) :
    ∑ T ∈ Φ.twoTrees 𝒞 c₀,
      nuEven Φ 𝒞 c₀ T X * pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.val.1 = T') =
    nuOdd Φ 𝒞 c₀ T' X := by
  have hsing := Φ.singleton_mem_twoTrees hc₀
  have hsum_eq : ∑ T ∈ Φ.twoTrees 𝒞 c₀,
        nuEven Φ 𝒞 c₀ T X * pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.val.1 = T') =
      Φ.solMeasure (𝒞.erase c₀) X * pmfProb (routePMF Φ 𝒞 c₀ {c₀} X) (fun s => s.val.1 = T') := by
    rw [Finset.sum_eq_single {c₀}]
    · simp [nuEven, hexcept.1]
    · intro T hT hne
      unfold nuEven
      simp only [hne, false_and, ↓reduceIte, add_zero]
      split_ifs with h
      · rw [treeWeight_mul_treeCondMeasure_eq_zero_of_solSet_erase Φ hpos hexcept.2 hT hne,
          zero_mul]
      · simp
    · exact fun h => absurd hsing h
  rw [hsum_eq, routePMF_prob_fst, safeSet_singleton_eq_empty Φ hc₀ hexcept.2,
    ite_eq_right (by simp)]
  by_cases hT'1 : T' = {c₀}
  · subst hT'1
    rw [ite_eq_left rfl, mul_one]
    unfold nuOdd CSPFormula.solMeasure
    rw [ite_eq_left hexcept.2, ite_eq_left ⟨hsing, by simp⟩, one_div,
      treeWeight_mul_treeCondMeasure Φ hsing hpos X,
      ite_eq_left (singleton_mem_allViol_inter_free_of_exceptional Φ hexcept.1 hexcept.2)]
  · rw [ite_eq_right (Ne.symm hT'1), mul_zero]
    unfold nuOdd
    split_ifs with hodd
    · exact (treeWeight_mul_treeCondMeasure_eq_zero_of_solSet_erase Φ hpos hexcept.2 hT' hT'1).symm
    · rfl

private lemma routePMF_even_to_odd_nonexceptional [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) {𝒞 T' : Finset C} {c₀ : C} {X : Assignment V Q}
    (hc₀ : c₀ ∈ 𝒞) (hpos : ∀ 𝒟 ⊆ 𝒞, 0 < Φ.partitionFun 𝒟)
    (hT' : T' ∈ Φ.twoTrees 𝒞 c₀)
    (hnonex : ¬(Φ.violates c₀ X = true ∧ X ∈ Φ.solSet (𝒞.erase c₀))) :
    ∑ T ∈ Φ.twoTrees 𝒞 c₀,
      nuEven Φ 𝒞 c₀ T X * pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.val.1 = T') =
    nuOdd Φ 𝒞 c₀ T' X := by
  have hnuEven_eq : ∀ T ∈ Φ.twoTrees 𝒞 c₀,
      nuEven Φ 𝒞 c₀ T X =
        if (Even T.card ↔ false = false) then
          treeWeight Φ 𝒞 c₀ T * treeCondMeasure Φ 𝒞 c₀ T X else 0 := by
    intro T hT
    unfold nuEven
    have hsing0 :
        (if T = {c₀} ∧ Φ.violates c₀ X = true then Φ.solMeasure (𝒞.erase c₀) X else 0) = 0 := by
      split_ifs with h
      · unfold CSPFormula.solMeasure
        rw [ite_eq_right fun hs => hnonex ⟨h.2, hs⟩]
      · rfl
    rw [hsing0, add_zero]
    simp [hT]
  rw [Finset.sum_congr rfl fun T hT => by rw [hnuEven_eq T hT]]
  by_cases hodd' : Odd T'.card
  · by_cases hX' : X ∈ Φ.allViolSet T' ∩ Φ.solSet (freeConstraints Φ 𝒞 c₀ T')
    · have hnot_ex : ¬(T' = {c₀} ∧ X ∈ Φ.solSet (𝒞.erase c₀)) := by
        rintro ⟨rfl, hs⟩
        have hv : Φ.violates c₀ X = true := by
          have := (CSPFormula.mem_allViolSet_iff Φ {c₀} X).mp (Finset.mem_inter.mp hX').1 c₀
            (Finset.mem_singleton_self c₀)
          simp [CSPFormula.violates, this]
        exact hnonex ⟨hv, hs⟩
      have hA' := safeSet_nonempty_of_nonexceptional Φ hc₀ hT' hX' hnot_ex
      rw [route_transport_nonempty Φ hpos false hT' hX' hA'
        (by simp [Nat.not_even_iff_odd.mpr hodd'])]
      unfold nuOdd
      rw [ite_eq_left ⟨hT', hodd'⟩, treeWeight_mul_treeCondMeasure Φ hT' hpos X, ite_eq_left hX']
    · unfold nuOdd
      rw [ite_eq_left ⟨hT', hodd'⟩, treeWeight_mul_treeCondMeasure Φ hT' hpos X, ite_eq_right hX']
      exact route_transport_zero_of_notMem_support Φ hpos false hX'
  · unfold nuOdd
    rw [ite_eq_right fun h => hodd' h.2]
    exact route_transport_zero_of_wrong_parity Φ hc₀ hpos false hnonex
      (by simp [Nat.not_odd_iff_even.mp hodd'])

private lemma routePMF_odd_to_even_exceptional [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) {𝒞 T' : Finset C} {c₀ : C} {X : Assignment V Q}
    (hc₀ : c₀ ∈ 𝒞) (hpos : ∀ 𝒟 ⊆ 𝒞, 0 < Φ.partitionFun 𝒟)
    (hT' : T' ∈ Φ.twoTrees 𝒞 c₀)
    (hexcept : Φ.violates c₀ X = true ∧ X ∈ Φ.solSet (𝒞.erase c₀)) :
    ∑ T ∈ Φ.twoTrees 𝒞 c₀,
      nuOdd Φ 𝒞 c₀ T X * pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.val.1 = T') =
    nuEven Φ 𝒞 c₀ T' X := by
  have hsing := Φ.singleton_mem_twoTrees hc₀
  have hsum_eq : ∑ T ∈ Φ.twoTrees 𝒞 c₀,
        nuOdd Φ 𝒞 c₀ T X * pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.val.1 = T') =
      (Φ.partitionFun (𝒞.erase c₀) : ℝ)⁻¹ *
        pmfProb (routePMF Φ 𝒞 c₀ {c₀} X) (fun s => s.val.1 = T') := by
    rw [Finset.sum_eq_single {c₀}]
    · unfold nuOdd
      rw [ite_eq_left ⟨hsing, by simp⟩, treeWeight_mul_treeCondMeasure Φ hsing hpos X,
        ite_eq_left (singleton_mem_allViol_inter_free_of_exceptional Φ hexcept.1 hexcept.2)]
    · intro T hT hne
      unfold nuOdd
      split_ifs with h
      · rw [treeWeight_mul_treeCondMeasure_eq_zero_of_solSet_erase Φ hpos hexcept.2 hT hne,
          zero_mul]
      · simp
    · exact fun h => absurd hsing h
  rw [hsum_eq, routePMF_prob_fst, safeSet_singleton_eq_empty Φ hc₀ hexcept.2,
    ite_eq_right (by simp)]
  by_cases hT'1 : T' = {c₀}
  · subst hT'1
    rw [ite_eq_left rfl, mul_one]
    unfold nuEven CSPFormula.solMeasure
    simp [hexcept.1, hexcept.2, one_div]
  · rw [ite_eq_right (Ne.symm hT'1), mul_zero]
    unfold nuEven
    simp only [hT'1, false_and, ↓reduceIte, add_zero]
    split_ifs with h
    · exact (treeWeight_mul_treeCondMeasure_eq_zero_of_solSet_erase Φ hpos hexcept.2 hT' hT'1).symm
    · rfl

private lemma routePMF_odd_to_even_nonexceptional [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) {𝒞 T' : Finset C} {c₀ : C} {X : Assignment V Q}
    (hc₀ : c₀ ∈ 𝒞) (hpos : ∀ 𝒟 ⊆ 𝒞, 0 < Φ.partitionFun 𝒟)
    (hT' : T' ∈ Φ.twoTrees 𝒞 c₀)
    (hnonex : ¬(Φ.violates c₀ X = true ∧ X ∈ Φ.solSet (𝒞.erase c₀))) :
    ∑ T ∈ Φ.twoTrees 𝒞 c₀,
      nuOdd Φ 𝒞 c₀ T X * pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.val.1 = T') =
    nuEven Φ 𝒞 c₀ T' X := by
  have hnuOdd_eq : ∀ T ∈ Φ.twoTrees 𝒞 c₀,
      nuOdd Φ 𝒞 c₀ T X =
        if (Even T.card ↔ true = false) then
          treeWeight Φ 𝒞 c₀ T * treeCondMeasure Φ 𝒞 c₀ T X else 0 := by
    intro T hT
    unfold nuOdd
    simp [hT, Nat.not_even_iff_odd]
  rw [Finset.sum_congr rfl fun T hT => by rw [hnuOdd_eq T hT]]
  have hsing0 :
      (if T' = {c₀} ∧ Φ.violates c₀ X = true then Φ.solMeasure (𝒞.erase c₀) X else 0) = 0 := by
    split_ifs with h
    · unfold CSPFormula.solMeasure
      rw [ite_eq_right fun hs => hnonex ⟨h.2, hs⟩]
    · rfl
  by_cases hev' : Even T'.card
  · by_cases hX' : X ∈ Φ.allViolSet T' ∩ Φ.solSet (freeConstraints Φ 𝒞 c₀ T')
    · have hnot_ex : ¬(T' = {c₀} ∧ X ∈ Φ.solSet (𝒞.erase c₀)) := by
        rintro ⟨rfl, _⟩
        simp at hev'
      have hA' := safeSet_nonempty_of_nonexceptional Φ hc₀ hT' hX' hnot_ex
      rw [route_transport_nonempty Φ hpos true hT' hX' hA' (by simp [hev'])]
      unfold nuEven
      rw [ite_eq_left ⟨hT', hev'⟩, hsing0, add_zero,
        treeWeight_mul_treeCondMeasure Φ hT' hpos X, ite_eq_left hX']
    · unfold nuEven
      rw [ite_eq_left ⟨hT', hev'⟩, hsing0, add_zero,
        treeWeight_mul_treeCondMeasure Φ hT' hpos X, ite_eq_right hX']
      exact route_transport_zero_of_notMem_support Φ hpos true hX'
  · unfold nuEven
    rw [ite_eq_right fun h => hev' h.2, hsing0, add_zero]
    exact route_transport_zero_of_wrong_parity Φ hc₀ hpos true hnonex (by simp [hev'])

private lemma routePMF_cost_bounds [DecidableEq V] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ : C} {D k : ℕ}
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k)
    (hT : T ∈ Φ.twoTrees 𝒞 c₀) (X : Assignment V Q)
    {s : CostedOutcome (Finset C × Assignment V Q)} (hs : s ∈ (routePMF Φ 𝒞 c₀ T X).support) :
    s.queries ≤ (D ^ 2 + 1) * T.card ∧ s.steps ≤ (k + 1) * (D + 1) ^ 4 * T.card + 1 := by
  obtain ⟨hq, ht⟩ := routeWork_cost Φ hD hk hT X
  unfold routePMF routeChoice at hs
  dsimp only at hs
  split_ifs at hs
  · obtain ⟨c, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    exact ⟨hq, Nat.add_le_add_right ht 1⟩
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hs
    rw [hs]
    exact ⟨hq, Nat.add_le_add_right ht 1⟩

/-- Bundled correctness and efficiency specification for `routePMF` (**Algorithm 7**, `Route`)
from **Lemma 6.4** (`lem:samp-parity-pairing`, Sections 6.2 and 6.4). -/
structure RoutePMFSpec [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [∀ v, DecidableEq (Q v)] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (D k : ℕ) : Prop where
  /-- `Route(T, X)` leaves the assignment component `X` unchanged. -/
  assignment_invariant : ∀ T X s, s ∈ (routePMF Φ 𝒞 c₀ T X).support → s.val.2 = X
  /-- Exact pushforward from `ν_even` to `ν_odd`. -/
  even_to_odd : ∀ T' ∈ Φ.twoTrees 𝒞 c₀, ∀ X : Assignment V Q,
    ∑ T ∈ Φ.twoTrees 𝒞 c₀,
      nuEven Φ 𝒞 c₀ T X * pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.val.1 = T') =
    nuOdd Φ 𝒞 c₀ T' X
  /-- Exact pushforward from `ν_odd` to `ν_even`. -/
  odd_to_even : ∀ T' ∈ Φ.twoTrees 𝒞 c₀, ∀ X : Assignment V Q,
    ∑ T ∈ Φ.twoTrees 𝒞 c₀,
      nuOdd Φ 𝒞 c₀ T X * pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.val.1 = T') =
    nuEven Φ 𝒞 c₀ T' X
  /-- Finite expected oracle queries and time steps for every `(T, X)`. -/
  finiteCost : ∀ T X, HasFiniteCost (routePMF Φ 𝒞 c₀ T X)
  /-- Deterministic oracle query bound `≤ (D^2 + 1) |T|` on the support of `Route(T, X)`. -/
  queries_le : ∀ T ∈ Φ.twoTrees 𝒞 c₀, ∀ X s, s ∈ (routePMF Φ 𝒞 c₀ T X).support →
    s.queries ≤ (D ^ 2 + 1) * T.card
  /-- Deterministic time step bound `≤ (k + 1) (D + 1)^4 |T| + 1` on the support of
  `Route(T, X)`. -/
  steps_le : ∀ T ∈ Φ.twoTrees 𝒞 c₀, ∀ X s, s ∈ (routePMF Φ 𝒞 c₀ T X).support →
    s.steps ≤ (k + 1) * (D + 1) ^ 4 * T.card + 1
  /-- Expected oracle query bound `E[q] ≤ (D^2 + 1) |T|`. -/
  expQueries_le : ∀ T ∈ Φ.twoTrees 𝒞 c₀, ∀ X,
    pmfExpQueries (routePMF Φ 𝒞 c₀ T X) ≤ ((D : ℝ) ^ 2 + 1) * (T.card : ℝ)
  /-- Expected time step bound `E[t] ≤ (k + 1) (D + 1)^4 |T| + 1`. -/
  expSteps_le : ∀ T ∈ Φ.twoTrees 𝒞 c₀, ∀ X,
    pmfExpSteps (routePMF Φ 𝒞 c₀ T X) ≤
      ((k : ℝ) + 1) * ((D : ℝ) + 1) ^ 4 * (T.card : ℝ) + 1

/-- **Lemma 6.4 (`lem:samp-parity-pairing`, Sections 6.2 and 6.4)**:
`routePMF Φ 𝒞 c₀ T X` (**Algorithm 7**, `Route`) leaves `X` unchanged, transports `ν_even`
exactly to `ν_odd` and `ν_odd` exactly to `ν_even`, has finite cost, and incurs deterministic
and expected oracle cost `≤ (D^2 + 1) |T|` and time steps `≤ (k + 1) (D + 1)^4 |T| + 1`. -/
theorem routePMF_correctness [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    {D k : ℕ} (hc₀ : c₀ ∈ 𝒞)
    (hpos : ∀ 𝒟 ⊆ 𝒞, 0 < Φ.partitionFun 𝒟)
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k) :
    RoutePMFSpec Φ 𝒞 c₀ D k where
  assignment_invariant T X _ hs := routePMF_assignment_invariant Φ 𝒞 c₀ T X hs
  even_to_odd T' hT' X := by
    by_cases hexcept : Φ.violates c₀ X = true ∧ X ∈ Φ.solSet (𝒞.erase c₀)
    · exact routePMF_even_to_odd_exceptional Φ hc₀ hpos hT' hexcept
    · exact routePMF_even_to_odd_nonexceptional Φ hc₀ hpos hT' hexcept
  odd_to_even T' hT' X := by
    by_cases hexcept : Φ.violates c₀ X = true ∧ X ∈ Φ.solSet (𝒞.erase c₀)
    · exact routePMF_odd_to_even_exceptional Φ hc₀ hpos hT' hexcept
    · exact routePMF_odd_to_even_nonexceptional Φ hc₀ hpos hT' hexcept
  finiteCost T X := routePMF_hasFiniteCost Φ 𝒞 c₀ T X
  queries_le T hT X _ hs := (routePMF_cost_bounds Φ hD hk hT X hs).1
  steps_le T hT X _ hs := (routePMF_cost_bounds Φ hD hk hT X hs).2
  expQueries_le T hT X := by
    rw [pmfExpQueries_def]
    refine pmfExp_le_of_support_le _ _ _ (routePMF_hasFiniteCost Φ 𝒞 c₀ T X).summable_queries
      fun s hs => ?_
    exact_mod_cast (routePMF_cost_bounds Φ hD hk hT X hs).1
  expSteps_le T hT X := by
    rw [pmfExpSteps_def]
    refine pmfExp_le_of_support_le _ _ _ (routePMF_hasFiniteCost Φ 𝒞 c₀ T X).summable_steps
      fun s hs => ?_
    exact_mod_cast (routePMF_cost_bounds Φ hD hk hT X hs).2

end ParityRouting

end Papers.arxiv_2608_08616
