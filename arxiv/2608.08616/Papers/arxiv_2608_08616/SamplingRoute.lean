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
import all Papers.arxiv_2608_08616.TwoTreeExpansion

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.4: Routing Between 2-Tree Parities (Algorithm 7 `Route` & Lemma 18)

This module formalizes Section 6.4 of
Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
"A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

- `violTrace`, `safeSet` ($\mathcal{A}(X, T)$), and `toggleElem` ($T \triangle \{c\}$).
- `route_flip_invariance`: trace and safe-set invariance under $T \mapsto T \triangle \{c\}$
  for $c \in \mathcal{A}(X, T)$.
- `routePMF` (**Algorithm 7**, `Route`) and `routePMF_correctness` (**Lemma 18**,
  `lem:samp-parity-pairing`): $X$-preservation, exact transport
  $\nu_{\mathrm{even}} \leftrightarrow \nu_{\mathrm{odd}}$, $O(D^2 |T|)$ oracle cost,
  and $O(k D^4 |T|)$ running-time steps.
-/

public section

open Finset
open scoped BigOperators ENNReal Nat

namespace Papers.arxiv_2608_08616

/-! ### 2. Algorithm 7 (`Route`) and Lemma 18 (`lem:samp-parity-pairing`) -/

section ParityRouting

variable {V : Type*} {Q : V → Type*} {C : Type*}

private lemma mem_twoTrees_iff [DecidableEq V]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) :
    T ∈ Φ.twoTrees 𝒞 c₀ ↔ T ⊆ 𝒞 ∧ c₀ ∈ T ∧ IsTwoTree (Φ.depGraph 𝒞) T := by
  simp [CSPFormula.twoTrees]

private lemma card_sdiff_union_insert_left_lt [DecidableEq C]
    {𝒞 A R : Finset C} {a : C} (haC : a ∈ 𝒞) (haA : a ∉ A) (haR : a ∉ R) :
    (𝒞 \ (insert a A ∪ R)).card < (𝒞 \ (A ∪ R)).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.sdiff_subset_sdiff Subset.rfl (union_subset_union_left (subset_insert a A)), ?_⟩)
  intro heq
  have hm : a ∈ 𝒞 \ (A ∪ R) := mem_sdiff.mpr ⟨haC, by simp [haA, haR]⟩
  rw [← heq, mem_sdiff] at hm
  exact hm.2 (mem_union_left _ (mem_insert_self a A))

private lemma card_sdiff_union_insert_right_lt [DecidableEq C]
    {𝒞 A R : Finset C} {a : C} (haC : a ∈ 𝒞) (haA : a ∉ A) (haR : a ∉ R) :
    (𝒞 \ (A ∪ insert a R)).card < (𝒞 \ (A ∪ R)).card := by
  rw [union_comm A (insert a R), union_comm A R]
  exact card_sdiff_union_insert_left_lt haC haR haA

private lemma union_insert_inter_eq [DecidableEq C] {S₁ S₂ V_X : Finset C} (a : C)
    (h : S₁ ∩ V_X = S₂ ∩ V_X) :
    insert a S₁ ∩ V_X = insert a S₂ ∩ V_X := by
  ext x
  have hx := Finset.ext_iff.mp h x
  simp only [Finset.mem_inter, Finset.mem_insert] at hx ⊢
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.elim Or.inl (fun hm => Or.inr (hx.mp ⟨hm, h2⟩).1), h2⟩,
         fun ⟨h1, h2⟩ => ⟨h1.elim Or.inl (fun hm => Or.inr (hx.mpr ⟨hm, h2⟩).1), h2⟩⟩

private lemma union_insert_notMem_inter_eq [DecidableEq C] {S V_X : Finset C} {a : C}
    (ha : a ∉ V_X) :
    insert a S ∩ V_X = S ∩ V_X := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_insert]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left (fun heq => ha (heq ▸ h2)), h2⟩,
         fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩

/-- Ordered list of constraints selected by `Tree_{𝒞, c₀}(T)` that are violated by `X`. -/
@[expose] def violTrace [DecidableEq V] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (X : Assignment V Q) (T : Finset C) : List C :=
  (canonicalTrace Φ 𝒞 c₀ T).filter (fun d => Φ.violates d X)

/-- Safe set extracted from an ordered list of violated constraints: nonroot entries `c`
whose distance in `G(𝒞)` to every strictly later entry `d` is `> 2`. -/
@[expose] def safeSetOfList [DecidableEq V] [Fintype C] [DecidableEq C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) : List C → Finset C
  | [] => ∅
  | c :: rest =>
    let tail := safeSetOfList Φ 𝒞 c₀ rest
    if c ≠ c₀ ∧ ∀ d ∈ rest, ¬(sqGraph (Φ.depGraph 𝒞)).Adj c d then
      insert c tail
    else tail

/-- Safe set `𝒜(X, T)` from Section 6.4 (`main.tex:2826-2832`). -/
@[expose] def safeSet [DecidableEq V] [Fintype C] [DecidableEq C] [LinearOrder C]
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

lemma toggleElem_card_parity [DecidableEq C] (T : Finset C) (c : C) :
    Even (toggleElem T c).card ↔ Odd T.card := by
  unfold toggleElem
  by_cases hc : c ∈ T
  · rw [ite_eq_left hc, Finset.card_erase_of_mem hc]
    have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨c, hc⟩
    constructor
    · rintro ⟨m, hm⟩; exact ⟨m, by omega⟩
    · rintro ⟨m, hm⟩; exact ⟨m, by omega⟩
  · rw [ite_eq_right hc, Finset.card_insert_of_notMem hc]
    constructor
    · rintro ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    · rintro ⟨m, hm⟩; exact ⟨m + 1, by omega⟩

private lemma mem_safeSetOfList_iff [DecidableEq V] [Fintype C] [DecidableEq C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    {L : List C} (hnodup : L.Nodup) {c : C} :
    c ∈ safeSetOfList Φ 𝒞 c₀ L ↔
      c ≠ c₀ ∧ ∃ L₁ L₂ : List C, L = L₁ ++ c :: L₂ ∧
        ∀ d ∈ L₂, ¬(sqGraph (Φ.depGraph 𝒞)).Adj c d := by
  induction L with
  | nil => simp [safeSetOfList]
  | cons a rest ih =>
    have ⟨_, hrest_nd⟩ := List.nodup_cons.mp hnodup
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
private lemma safeSetOfList_nonempty_of_head [DecidableEq V] [Fintype C] [DecidableEq C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    {L : List C} (hnodup : L.Nodup) (hhead : L.head? = some c₀) (hex : ∃ d ∈ L, d ≠ c₀) :
    (safeSetOfList Φ 𝒞 c₀ L).Nonempty := by
  cases L with
  | nil => simp at hhead
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst a
    rcases hex with ⟨d, hd, hne⟩
    have hd_rest : d ∈ rest := by
      rcases List.mem_cons.mp hd with rfl | hr
      · exact absurd rfl hne
      · exact hr
    have hrest_ne : rest ≠ [] := fun h => by subst h; simp at hd_rest
    obtain ⟨init, last, hEq⟩ := List.eq_nil_or_concat rest |>.resolve_left hrest_ne
    have hlast_mem : last ∈ rest := by rw [hEq, List.concat_eq_append]; simp
    have hlast_ne : last ≠ c₀ := fun heq => by
      subst heq; exact (List.nodup_cons.mp hnodup).1 hlast_mem
    refine ⟨last, (mem_safeSetOfList_iff Φ 𝒞 c₀ hnodup).mpr ⟨hlast_ne, c₀ :: init, [], ?_, by simp⟩⟩
    rw [hEq, List.concat_eq_append]; simp

private lemma canonicalTreeLoop_revTrace_last [DecidableEq V] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) (𝒞 𝒟 T R : Finset C)
    (rev : List C) (c₀ : C) (hlast : rev.reverse.head? = some c₀) :
    (canonicalTreeLoop Φ 𝒞 𝒟 T R rev).2.2.reverse.head? = some c₀ := by
  have hcons : ∀ a : C, (a :: rev).reverse.head? = some c₀ := fun a => by
    cases hrev : rev.reverse with
    | nil => rw [hrev] at hlast; simp at hlast
    | cons x xs =>
      rw [hrev] at hlast
      simp only [List.head?_cons, Option.some.injEq] at hlast
      simp [List.reverse_cons, hrev, hlast]
  rw [canonicalTreeLoop]
  split_ifs with h1
  · dsimp only
    split_ifs
    · exact canonicalTreeLoop_revTrace_last Φ 𝒞 𝒟
        (insert ((distTwoCandidates Φ 𝒞 T R).min' h1) T) R
        (((distTwoCandidates Φ 𝒞 T R).min' h1) :: rev) c₀ (hcons _)
    · exact canonicalTreeLoop_revTrace_last Φ 𝒞 𝒟 T
        (insert ((distTwoCandidates Φ 𝒞 T R).min' h1) R)
        (((distTwoCandidates Φ 𝒞 T R).min' h1) :: rev) c₀ (hcons _)
  · exact hlast
termination_by (𝒞 \ (T ∪ R)).card
decreasing_by
  · have hcm := (mem_distTwoCandidates_iff Φ 𝒞 T R _).mp (Finset.min'_mem _ h1)
    exact card_sdiff_union_insert_left_lt hcm.1 hcm.2.2.1 hcm.2.1
  · have hcm := (mem_distTwoCandidates_iff Φ 𝒞 T R _).mp (Finset.min'_mem _ h1)
    exact card_sdiff_union_insert_right_lt hcm.1 hcm.2.2.1 hcm.2.1

/-- **Post-flip coupling lemma**: once the flipped constraint `c` has been processed in both
runs (so `A₁ \ {c} = A₂ \ {c}` and `c ∈ A₁ ↔ c ∉ A₂`), and every remaining `y ∈ V_X` outside
`A₁ ∪ R₁` has `dist_{G(𝒞)}(c, y) > 2`, the two runs accept the same remaining constraints and
record the exact same subsequence of `V_X`-elements. -/
private lemma canonicalTreeLoop_post_flip_coupling [DecidableEq V] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) (𝒞 𝒟₁ 𝒟₂ V_X : Finset C) (c : C)
    (hD1 : 𝒟₁ ⊆ V_X) (hD2 : 𝒟₂ ⊆ V_X) (hagree : ∀ x, x ≠ c → (x ∈ 𝒟₁ ↔ x ∈ 𝒟₂))
    (A₁ R₁ A₂ R₂ : Finset C) (rev₁ rev₂ : List C)
    (hA1_sub : A₁ ⊆ 𝒞) (hR1_sub : R₁ ⊆ 𝒞) (hA2_sub : A₂ ⊆ 𝒞) (hR2_sub : R₂ ⊆ 𝒞)
    (hc1 : c ∈ A₁ ∪ R₁) (hc2 : c ∈ A₂ ∪ R₂)
    (hA_eq : A₁.erase c = A₂.erase c)
    (hc_flip : c ∈ A₁ ↔ c ∉ A₂)
    (hVX_eq : (A₁ ∪ R₁) ∩ V_X = (A₂ ∪ R₂) ∩ V_X)
    (hrev_eq : rev₁.filter (fun x => decide (x ∈ V_X)) = rev₂.filter (fun x => decide (x ∈ V_X)))
    (hfar : ∀ y ∈ V_X, y ∉ A₁ ∪ R₁ → ¬(sqGraph (Φ.depGraph 𝒞)).Adj c y) :
    let res₁ := canonicalTreeLoop Φ 𝒞 𝒟₁ A₁ R₁ rev₁
    let res₂ := canonicalTreeLoop Φ 𝒞 𝒟₂ A₂ R₂ rev₂
    res₁.1.erase c = res₂.1.erase c ∧
    (c ∈ res₁.1 ↔ c ∉ res₂.1) ∧
    (res₁.1 ∪ res₁.2.1) ∩ V_X = (res₂.1 ∪ res₂.2.1) ∩ V_X ∧
    res₁.2.2.filter (fun x => decide (x ∈ V_X)) = res₂.2.2.filter (fun x => decide (x ∈ V_X)) := by
  -- Helper: any `y ∈ V_X \ (A₁ ∪ R₁)` is in `distTwoCandidates₁ ↔ distTwoCandidates₂`.
  have hcand_iff : ∀ y ∈ V_X, y ∉ A₁ ∪ R₁ →
      (y ∈ distTwoCandidates Φ 𝒞 A₁ R₁ ↔ y ∈ distTwoCandidates Φ 𝒞 A₂ R₂) := by
    intro y hyV hy1
    have hy2 : y ∉ A₂ ∪ R₂ := by
      intro hmem
      have : y ∈ (A₁ ∪ R₁) ∩ V_X := by rw [hVX_eq]; exact Finset.mem_inter.mpr ⟨hmem, hyV⟩
      exact hy1 (Finset.mem_inter.mp this).1
    have hyne : y ≠ c := fun heq => by subst heq; exact hy1 hc1
    have hfar_y : ¬(sqGraph (Φ.depGraph 𝒞)).Adj c y := hfar y hyV hy1
    have hnot_adj_c : ¬(Φ.depGraph 𝒞).Adj y c := fun hadj =>
      hfar_y ⟨hyne.symm, Or.inl hadj.symm⟩
    have hnot_sq_c : ¬(sqGraph (Φ.depGraph 𝒞)).Adj y c := fun hsq =>
      hfar_y hsq.symm
    rw [mem_distTwoCandidates_iff, mem_distTwoCandidates_iff]
    have hnot1 : y ∉ A₁ ∧ y ∉ R₁ := by simpa [Finset.mem_union, not_or] using hy1
    have hnot2 : y ∉ A₂ ∧ y ∉ R₂ := by simpa [Finset.mem_union, not_or] using hy2
    have hA_mem : ∀ u, u ≠ c → (u ∈ A₁ ↔ u ∈ A₂) := fun u hu => by
      have := Finset.ext_iff.mp hA_eq u
      simpa [Finset.mem_erase, hu] using this
    constructor
    · rintro ⟨hyC, _, _, hno1, ⟨u, huA1, hsq⟩⟩
      refine ⟨hyC, hnot2.2, hnot2.1, ?_, ?_⟩
      · intro v hvA2
        by_cases hvc : v = c
        · subst hvc; exact hnot_adj_c
        · exact hno1 v ((hA_mem v hvc).mpr hvA2)
      · by_cases huc : u = c
        · subst huc; exact absurd hsq hnot_sq_c
        · exact ⟨u, (hA_mem u huc).mp huA1, hsq⟩
    · rintro ⟨hyC, _, _, hno2, ⟨u, huA2, hsq⟩⟩
      refine ⟨hyC, hnot1.2, hnot1.1, ?_, ?_⟩
      · intro v hvA1
        by_cases hvc : v = c
        · subst hvc; exact hnot_adj_c
        · exact hno2 v ((hA_mem v hvc).mp hvA1)
      · by_cases huc : u = c
        · subst huc; exact absurd hsq hnot_sq_c
        · exact ⟨u, (hA_mem u huc).mpr huA2, hsq⟩
  -- Case split on whether Run 1 or Run 2 has a minimum candidate outside `V_X`.
  by_cases h1 : (distTwoCandidates Φ 𝒞 A₁ R₁).Nonempty
  · set a₁ := (distTwoCandidates Φ 𝒞 A₁ R₁).min' h1
    have ha₁_cand : a₁ ∈ distTwoCandidates Φ 𝒞 A₁ R₁ := Finset.min'_mem _ h1
    have ha₁_spec := (mem_distTwoCandidates_iff Φ 𝒞 A₁ R₁ a₁).mp ha₁_cand
    by_cases ha₁V : a₁ ∈ V_X
    · -- `a₁ ∈ V_X`; check Run 2.
      have ha₁_not1 : a₁ ∉ A₁ ∪ R₁ := by simp [ha₁_spec.2.1, ha₁_spec.2.2.1]
      have ha₁_cand2 : a₁ ∈ distTwoCandidates Φ 𝒞 A₂ R₂ :=
        (hcand_iff a₁ ha₁V ha₁_not1).mp ha₁_cand
      have h2 : (distTwoCandidates Φ 𝒞 A₂ R₂).Nonempty := ⟨a₁, ha₁_cand2⟩
      set a₂ := (distTwoCandidates Φ 𝒞 A₂ R₂).min' h2
      have ha₂_cand : a₂ ∈ distTwoCandidates Φ 𝒞 A₂ R₂ := Finset.min'_mem _ h2
      have ha₂_spec := (mem_distTwoCandidates_iff Φ 𝒞 A₂ R₂ a₂).mp ha₂_cand
      by_cases ha₂V : a₂ ∈ V_X
      · -- Both `a₁, a₂ ∈ V_X` ⇒ `a₁ = a₂`! Step both runs simultaneously.
        have ha₂_not2 : a₂ ∉ A₂ ∪ R₂ := by simp [ha₂_spec.2.1, ha₂_spec.2.2.1]
        have ha₂_not1 : a₂ ∉ A₁ ∪ R₁ := fun hm =>
          ha₂_not2 (Finset.mem_inter.mp (hVX_eq ▸ Finset.mem_inter.mpr ⟨hm, ha₂V⟩)).1
        have ha₂_cand1 : a₂ ∈ distTwoCandidates Φ 𝒞 A₁ R₁ :=
          (hcand_iff a₂ ha₂V ha₂_not1).mpr ha₂_cand
        have heq_a : a₁ = a₂ :=
          le_antisymm (Finset.min'_le _ a₂ ha₂_cand1) (Finset.min'_le _ a₁ ha₁_cand2)
        have ha_ne_c : a₁ ≠ c := fun h => by subst h; exact ha₁_not1 hc1
        have hstep1 : canonicalTreeLoop Φ 𝒞 𝒟₁ A₁ R₁ rev₁ =
            if a₁ ∈ 𝒟₁ then canonicalTreeLoop Φ 𝒞 𝒟₁ (insert a₁ A₁) R₁ (a₁ :: rev₁)
            else canonicalTreeLoop Φ 𝒞 𝒟₁ A₁ (insert a₁ R₁) (a₁ :: rev₁) := by
          conv_lhs => rw [canonicalTreeLoop]
          rw [dite_eq_left h1]
        have hstep2 : canonicalTreeLoop Φ 𝒞 𝒟₂ A₂ R₂ rev₂ =
            if a₂ ∈ 𝒟₂ then canonicalTreeLoop Φ 𝒞 𝒟₂ (insert a₂ A₂) R₂ (a₂ :: rev₂)
            else canonicalTreeLoop Φ 𝒞 𝒟₂ A₂ (insert a₂ R₂) (a₂ :: rev₂) := by
          conv_lhs => rw [canonicalTreeLoop]
          rw [dite_eq_left h2]
        rw [hstep1, hstep2, ← heq_a]
        by_cases haD1 : a₁ ∈ 𝒟₁
        · have haD2 : a₁ ∈ 𝒟₂ := (hagree a₁ ha_ne_c).mp haD1
          rw [ite_eq_left haD1, ite_eq_left haD2]
          exact canonicalTreeLoop_post_flip_coupling Φ 𝒞 𝒟₁ 𝒟₂ V_X c hD1 hD2 hagree
            (insert a₁ A₁) R₁ (insert a₁ A₂) R₂ (a₁ :: rev₁) (a₁ :: rev₂)
            (Finset.insert_subset ha₁_spec.1 hA1_sub) hR1_sub
            (Finset.insert_subset ha₁_spec.1 hA2_sub) hR2_sub
            (Finset.union_subset_union_left (Finset.subset_insert _ _) hc1)
            (Finset.union_subset_union_left (Finset.subset_insert _ _) hc2)
            (by
              rw [Finset.erase_insert_of_ne ha_ne_c, Finset.erase_insert_of_ne ha_ne_c, hA_eq])
            (by simp [Finset.mem_insert, ha_ne_c.symm, hc_flip])
            (by
              rw [Finset.insert_union, Finset.insert_union]
              exact union_insert_inter_eq a₁ hVX_eq)
            (by simp [ha₁V, hrev_eq])
            (fun y hyV hy => hfar y hyV fun hm =>
              hy (Finset.union_subset_union_left (Finset.subset_insert _ _) hm))
        · have haD2 : a₁ ∉ 𝒟₂ := fun h => haD1 ((hagree a₁ ha_ne_c).mpr h)
          rw [ite_eq_right haD1, ite_eq_right haD2]
          exact canonicalTreeLoop_post_flip_coupling Φ 𝒞 𝒟₁ 𝒟₂ V_X c hD1 hD2 hagree
            A₁ (insert a₁ R₁) A₂ (insert a₁ R₂) (a₁ :: rev₁) (a₁ :: rev₂)
            hA1_sub (Finset.insert_subset ha₁_spec.1 hR1_sub)
            hA2_sub (Finset.insert_subset ha₁_spec.1 hR2_sub)
            (Finset.union_subset_union_right (Finset.subset_insert _ _) hc1)
            (Finset.union_subset_union_right (Finset.subset_insert _ _) hc2)
            hA_eq hc_flip
            (by
              rw [Finset.union_insert, Finset.union_insert]
              exact union_insert_inter_eq a₁ hVX_eq)
            (by simp [ha₁V, hrev_eq])
            (fun y hyV hy => hfar y hyV fun hm =>
              hy (Finset.union_subset_union_right (Finset.subset_insert _ _) hm))
      · -- `a₂ ∉ V_X`: advance Run 2 alone (rejected since `𝒟₂ ⊆ V_X`).
        have ha₂D2 : a₂ ∉ 𝒟₂ := fun h => ha₂V (hD2 h)
        have hstep2 : canonicalTreeLoop Φ 𝒞 𝒟₂ A₂ R₂ rev₂ =
            canonicalTreeLoop Φ 𝒞 𝒟₂ A₂ (insert a₂ R₂) (a₂ :: rev₂) := by
          conv_lhs => rw [canonicalTreeLoop]
          rw [dite_eq_left h2, ite_eq_right ha₂D2]
        rw [hstep2]
        exact canonicalTreeLoop_post_flip_coupling Φ 𝒞 𝒟₁ 𝒟₂ V_X c hD1 hD2 hagree
          A₁ R₁ A₂ (insert a₂ R₂) rev₁ (a₂ :: rev₂)
          hA1_sub hR1_sub hA2_sub (Finset.insert_subset ha₂_spec.1 hR2_sub)
          hc1 (Finset.union_subset_union_right (Finset.subset_insert _ _) hc2)
          hA_eq hc_flip
          (by rw [Finset.union_insert, union_insert_notMem_inter_eq ha₂V]; exact hVX_eq)
          (by simp [ha₂V, hrev_eq])
          hfar
    · -- `a₁ ∉ V_X`: advance Run 1 alone (rejected since `𝒟₁ ⊆ V_X`).
      have ha₁D1 : a₁ ∉ 𝒟₁ := fun h => ha₁V (hD1 h)
      have hstep1 : canonicalTreeLoop Φ 𝒞 𝒟₁ A₁ R₁ rev₁ =
          canonicalTreeLoop Φ 𝒞 𝒟₁ A₁ (insert a₁ R₁) (a₁ :: rev₁) := by
        conv_lhs => rw [canonicalTreeLoop]
        rw [dite_eq_left h1, ite_eq_right ha₁D1]
      rw [hstep1]
      exact canonicalTreeLoop_post_flip_coupling Φ 𝒞 𝒟₁ 𝒟₂ V_X c hD1 hD2 hagree
        A₁ (insert a₁ R₁) A₂ R₂ (a₁ :: rev₁) rev₂
        hA1_sub (Finset.insert_subset ha₁_spec.1 hR1_sub) hA2_sub hR2_sub
        (Finset.union_subset_union_right (Finset.subset_insert _ _) hc1) hc2
        hA_eq hc_flip
        (by rw [Finset.union_insert, union_insert_notMem_inter_eq ha₁V]; exact hVX_eq)
        (by simp [ha₁V, hrev_eq])
        (fun y hyV hy => hfar y hyV fun hm =>
          hy (Finset.union_subset_union_right (Finset.subset_insert _ _) hm))
  · -- Run 1 has no candidates; check Run 2.
    by_cases h2 : (distTwoCandidates Φ 𝒞 A₂ R₂).Nonempty
    · set a₂ := (distTwoCandidates Φ 𝒞 A₂ R₂).min' h2
      have ha₂_cand : a₂ ∈ distTwoCandidates Φ 𝒞 A₂ R₂ := Finset.min'_mem _ h2
      have ha₂_spec := (mem_distTwoCandidates_iff Φ 𝒞 A₂ R₂ a₂).mp ha₂_cand
      by_cases ha₂V : a₂ ∈ V_X
      · exfalso
        have ha₂_not2 : a₂ ∉ A₂ ∪ R₂ := by simp [ha₂_spec.2.1, ha₂_spec.2.2.1]
        have ha₂_not1 : a₂ ∉ A₁ ∪ R₁ := fun hm =>
          ha₂_not2 (Finset.mem_inter.mp (hVX_eq ▸ Finset.mem_inter.mpr ⟨hm, ha₂V⟩)).1
        exact h1 ⟨a₂, (hcand_iff a₂ ha₂V ha₂_not1).mpr ha₂_cand⟩
      · have ha₂D2 : a₂ ∉ 𝒟₂ := fun h => ha₂V (hD2 h)
        have hstep2 : canonicalTreeLoop Φ 𝒞 𝒟₂ A₂ R₂ rev₂ =
            canonicalTreeLoop Φ 𝒞 𝒟₂ A₂ (insert a₂ R₂) (a₂ :: rev₂) := by
          conv_lhs => rw [canonicalTreeLoop]
          rw [dite_eq_left h2, ite_eq_right ha₂D2]
        rw [hstep2]
        exact canonicalTreeLoop_post_flip_coupling Φ 𝒞 𝒟₁ 𝒟₂ V_X c hD1 hD2 hagree
          A₁ R₁ A₂ (insert a₂ R₂) rev₁ (a₂ :: rev₂)
          hA1_sub hR1_sub hA2_sub (Finset.insert_subset ha₂_spec.1 hR2_sub)
          hc1 (Finset.union_subset_union_right (Finset.subset_insert _ _) hc2)
          hA_eq hc_flip
          (by rw [Finset.union_insert, union_insert_notMem_inter_eq ha₂V]; exact hVX_eq)
          (by simp [ha₂V, hrev_eq])
          hfar
    · -- Both runs terminated!
      have hdone1 : canonicalTreeLoop Φ 𝒞 𝒟₁ A₁ R₁ rev₁ = (A₁, R₁, rev₁) := by
        rw [canonicalTreeLoop, dite_eq_right h1]
      have hdone2 : canonicalTreeLoop Φ 𝒞 𝒟₂ A₂ R₂ rev₂ = (A₂, R₂, rev₂) := by
        rw [canonicalTreeLoop, dite_eq_right h2]
      rw [hdone1, hdone2]
      exact ⟨hA_eq, hc_flip, hVX_eq, hrev_eq⟩
termination_by (𝒞 \ (A₁ ∪ R₁)).card + (𝒞 \ (A₂ ∪ R₂)).card
decreasing_by
  · exact Nat.add_lt_add
      (card_sdiff_union_insert_left_lt ha₁_spec.1 ha₁_spec.2.2.1 ha₁_spec.2.1)
      (by
        have h := card_sdiff_union_insert_left_lt ha₂_spec.1 ha₂_spec.2.2.1 ha₂_spec.2.1
        rwa [← heq_a] at h)
  · exact Nat.add_lt_add
      (card_sdiff_union_insert_right_lt ha₁_spec.1 ha₁_spec.2.2.1 ha₁_spec.2.1)
      (by
        have h := card_sdiff_union_insert_right_lt ha₂_spec.1 ha₂_spec.2.2.1 ha₂_spec.2.1
        rwa [← heq_a] at h)
  · exact Nat.add_lt_add_left
      (card_sdiff_union_insert_right_lt ha₂_spec.1 ha₂_spec.2.2.1 ha₂_spec.2.1) _
  · exact Nat.add_lt_add_right
      (card_sdiff_union_insert_right_lt ha₁_spec.1 ha₁_spec.2.2.1 ha₁_spec.2.1) _
  · exact Nat.add_lt_add_left
      (card_sdiff_union_insert_right_lt ha₂_spec.1 ha₂_spec.2.2.1 ha₂_spec.2.1) _

/-- **Pre-flip coupling lemma**: runs on `𝒟₁ = T` and `𝒟₂ = toggleElem T c` stay identical
until `c` is selected, then hand off to `canonicalTreeLoop_post_flip_coupling`. -/
private lemma canonicalTreeLoop_pre_flip_coupling [DecidableEq V] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) (𝒞 𝒟₁ 𝒟₂ V_X : Finset C) (c : C)
    (hD1 : 𝒟₁ ⊆ V_X) (hD2 : 𝒟₂ ⊆ V_X)
    (hagree : ∀ x, x ≠ c → (x ∈ 𝒟₁ ↔ x ∈ 𝒟₂))
    (hc_flipD : c ∈ 𝒟₁ ↔ c ∉ 𝒟₂)
    (A R : Finset C) (rev : List C)
    (hA_sub : A ⊆ 𝒞) (hR_sub : R ⊆ 𝒞)
    (hc_not : c ∉ A ∪ R)
    (hrev_mem : ∀ x, x ∈ rev ↔ x ∈ A ∪ R)
    (hfar_trace : ∀ y ∈ V_X,
      (∃ L₁ L₂ : List C, (canonicalTreeLoop Φ 𝒞 𝒟₁ A R rev).2.2.reverse = L₁ ++ c :: L₂ ∧ y ∈ L₂) →
      ¬(sqGraph (Φ.depGraph 𝒞)).Adj c y)
    (hc_in_final :
      c ∈ (canonicalTreeLoop Φ 𝒞 𝒟₁ A R rev).1 ∪ (canonicalTreeLoop Φ 𝒞 𝒟₁ A R rev).2.1)
    (hVX_in_final :
      V_X ⊆ (canonicalTreeLoop Φ 𝒞 𝒟₁ A R rev).1 ∪ (canonicalTreeLoop Φ 𝒞 𝒟₁ A R rev).2.1) :
    let res₁ := canonicalTreeLoop Φ 𝒞 𝒟₁ A R rev
    let res₂ := canonicalTreeLoop Φ 𝒞 𝒟₂ A R rev
    res₁.1.erase c = res₂.1.erase c ∧
    (c ∈ res₁.1 ↔ c ∉ res₂.1) ∧
    (res₁.1 ∪ res₁.2.1) ∩ V_X = (res₂.1 ∪ res₂.2.1) ∩ V_X ∧
    res₁.2.2.filter (fun x => decide (x ∈ V_X)) = res₂.2.2.filter (fun x => decide (x ∈ V_X)) := by
  by_cases h1 : (distTwoCandidates Φ 𝒞 A R).Nonempty
  · set a := (distTwoCandidates Φ 𝒞 A R).min' h1
    have ha_spec := (mem_distTwoCandidates_iff Φ 𝒞 A R a).mp (Finset.min'_mem _ h1)
    have hstep1 : canonicalTreeLoop Φ 𝒞 𝒟₁ A R rev =
        if a ∈ 𝒟₁ then canonicalTreeLoop Φ 𝒞 𝒟₁ (insert a A) R (a :: rev)
        else canonicalTreeLoop Φ 𝒞 𝒟₁ A (insert a R) (a :: rev) := by
      conv_lhs => rw [canonicalTreeLoop]
      rw [dite_eq_left h1]
    have hstep2 : canonicalTreeLoop Φ 𝒞 𝒟₂ A R rev =
        if a ∈ 𝒟₂ then canonicalTreeLoop Φ 𝒞 𝒟₂ (insert a A) R (a :: rev)
        else canonicalTreeLoop Φ 𝒞 𝒟₂ A (insert a R) (a :: rev) := by
      conv_lhs => rw [canonicalTreeLoop]
      rw [dite_eq_left h1]
    by_cases hac : a = c
    · -- Flip point! `a = c`.
      subst hac
      -- Every `y ∈ V_X \ (insert a A ∪ R)` appears strictly after `a` in the final trace!
      have hprefix : ∀ (A' R' : Finset C) (rev' : List C),
          (∀ x, x ∈ rev' ↔ x ∈ A' ∪ R') →
          ∃ suf : List C, (canonicalTreeLoop Φ 𝒞 𝒟₁ A' R' rev').2.2.reverse = rev'.reverse ++ suf ∧
            (∀ x, x ∈ (canonicalTreeLoop Φ 𝒞 𝒟₁ A' R' rev').1 ∪
              (canonicalTreeLoop Φ 𝒞 𝒟₁ A' R' rev').2.1 → x ∉ A' ∪ R' → x ∈ suf) := by
        intro A' R' rev' hrm
        suffices hgen : ∀ (n : ℕ) (A'' R'' : Finset C) (rev'' : List C),
            (𝒞 \ (A'' ∪ R'')).card = n → (∀ x, x ∈ rev'' ↔ x ∈ A'' ∪ R'') →
            ∃ suf : List C, (canonicalTreeLoop Φ 𝒞 𝒟₁ A'' R'' rev'').2.2.reverse =
              rev''.reverse ++ suf ∧
              (∀ x, x ∈ (canonicalTreeLoop Φ 𝒞 𝒟₁ A'' R'' rev'').1 ∪
                (canonicalTreeLoop Φ 𝒞 𝒟₁ A'' R'' rev'').2.1 → x ∉ A'' ∪ R'' → x ∈ suf) from
          hgen _ A' R' rev' rfl hrm
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          intro A'' R'' rev'' hn hrm''
          rw [canonicalTreeLoop]
          split_ifs with hne
          · dsimp only
            set b := (distTwoCandidates Φ 𝒞 A'' R'').min' hne
            have hb := (mem_distTwoCandidates_iff Φ 𝒞 A'' R'' b).mp (Finset.min'_mem _ hne)
            split_ifs
            · have hlt : (𝒞 \ (insert b A'' ∪ R'')).card < n := by
                rw [← hn]; exact card_sdiff_union_insert_left_lt hb.1 hb.2.2.1 hb.2.1
              obtain ⟨suf, hrev_suf, hmem_suf⟩ := ih _ hlt (insert b A'') R'' (b :: rev'') rfl
                (fun x => by
                  simp only [List.mem_cons, hrm'', Finset.insert_union, Finset.mem_insert])
              refine ⟨b :: suf, ?_, fun x hx hnot => ?_⟩
              · rw [hrev_suf, List.reverse_cons, List.append_assoc]; rfl
              · by_cases hxb : x = b
                · subst hxb; exact List.mem_cons_self
                · exact List.mem_cons_of_mem b (hmem_suf x hx fun hm => hnot (by
                    rw [Finset.insert_union, Finset.mem_insert] at hm
                    exact hm.resolve_left hxb))
            · have hlt : (𝒞 \ (A'' ∪ insert b R'')).card < n := by
                rw [← hn]; exact card_sdiff_union_insert_right_lt hb.1 hb.2.2.1 hb.2.1
              obtain ⟨suf, hrev_suf, hmem_suf⟩ := ih _ hlt A'' (insert b R'') (b :: rev'') rfl
                (fun x => by
                  simp only [List.mem_cons, hrm'', Finset.union_insert, Finset.mem_insert])
              refine ⟨b :: suf, ?_, fun x hx hnot => ?_⟩
              · rw [hrev_suf, List.reverse_cons, List.append_assoc]; rfl
              · by_cases hxb : x = b
                · subst hxb; exact List.mem_cons_self
                · exact List.mem_cons_of_mem b (hmem_suf x hx fun hm => hnot (by
                    rw [Finset.union_insert, Finset.mem_insert] at hm
                    exact hm.resolve_left hxb))
          · exact ⟨[], by simp, fun x hx hnot => absurd hx hnot⟩
      rw [hstep1, hstep2]
      by_cases haD1 : a ∈ 𝒟₁
      · have haD2 : a ∉ 𝒟₂ := hc_flipD.mp haD1
        rw [ite_eq_left haD1, ite_eq_right haD2]
        obtain ⟨suf, hrev_suf, hmem_suf⟩ := hprefix (insert a A) R (a :: rev)
          (fun x => by simp only [List.mem_cons, hrev_mem, Finset.insert_union, Finset.mem_insert])
        have hfar_post : ∀ y ∈ V_X, y ∉ insert a A ∪ R → ¬(sqGraph (Φ.depGraph 𝒞)).Adj a y := by
          intro y hyV hynot
          have hyfin : y ∈ (canonicalTreeLoop Φ 𝒞 𝒟₁ (insert a A) R (a :: rev)).1 ∪
              (canonicalTreeLoop Φ 𝒞 𝒟₁ (insert a A) R (a :: rev)).2.1 := by
            have := hVX_in_final hyV; rwa [hstep1, ite_eq_left haD1] at this
          refine hfar_trace y hyV ⟨rev.reverse, suf, ?_, hmem_suf y hyfin hynot⟩
          rw [hstep1, ite_eq_left haD1, hrev_suf, List.reverse_cons, List.append_assoc]; rfl
        exact canonicalTreeLoop_post_flip_coupling Φ 𝒞 𝒟₁ 𝒟₂ V_X a hD1 hD2 hagree
          (insert a A) R A (insert a R) (a :: rev) (a :: rev)
          (Finset.insert_subset ha_spec.1 hA_sub) hR_sub
          hA_sub (Finset.insert_subset ha_spec.1 hR_sub)
          (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
          (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
          (by rw [Finset.erase_insert ha_spec.2.2.1, Finset.erase_eq_of_notMem ha_spec.2.2.1])
          (by simp [ha_spec.2.2.1])
          (by rw [Finset.insert_union, Finset.union_insert])
          rfl hfar_post
      · have haD2 : a ∈ 𝒟₂ := not_not.mp (fun h => haD1 (hc_flipD.mpr h))
        rw [ite_eq_right haD1, ite_eq_left haD2]
        obtain ⟨suf, hrev_suf, hmem_suf⟩ := hprefix A (insert a R) (a :: rev)
          (fun x => by simp only [List.mem_cons, hrev_mem, Finset.union_insert, Finset.mem_insert])
        have hfar_post : ∀ y ∈ V_X, y ∉ A ∪ insert a R → ¬(sqGraph (Φ.depGraph 𝒞)).Adj a y := by
          intro y hyV hynot
          have hyfin : y ∈ (canonicalTreeLoop Φ 𝒞 𝒟₁ A (insert a R) (a :: rev)).1 ∪
              (canonicalTreeLoop Φ 𝒞 𝒟₁ A (insert a R) (a :: rev)).2.1 := by
            have := hVX_in_final hyV; rwa [hstep1, ite_eq_right haD1] at this
          refine hfar_trace y hyV ⟨rev.reverse, suf, ?_, hmem_suf y hyfin hynot⟩
          rw [hstep1, ite_eq_right haD1, hrev_suf, List.reverse_cons, List.append_assoc]; rfl
        exact canonicalTreeLoop_post_flip_coupling Φ 𝒞 𝒟₁ 𝒟₂ V_X a hD1 hD2 hagree
          A (insert a R) (insert a A) R (a :: rev) (a :: rev)
          hA_sub (Finset.insert_subset ha_spec.1 hR_sub)
          (Finset.insert_subset ha_spec.1 hA_sub) hR_sub
          (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
          (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
          (by rw [Finset.erase_insert ha_spec.2.2.1, Finset.erase_eq_of_notMem ha_spec.2.2.1])
          (by simp [ha_spec.2.2.1])
          (by rw [Finset.union_insert, Finset.insert_union])
          rfl hfar_post
    · -- `a ≠ c`: both runs take the exact same step!
      rw [hstep1, hstep2]
      by_cases haD1 : a ∈ 𝒟₁
      · have haD2 : a ∈ 𝒟₂ := (hagree a hac).mp haD1
        rw [ite_eq_left haD1, ite_eq_left haD2]
        exact canonicalTreeLoop_pre_flip_coupling Φ 𝒞 𝒟₁ 𝒟₂ V_X c hD1 hD2 hagree hc_flipD
          (insert a A) R (a :: rev)
          (Finset.insert_subset ha_spec.1 hA_sub) hR_sub
          (by
            simp only [Finset.mem_union, Finset.mem_insert, not_or] at hc_not ⊢
            exact ⟨⟨Ne.symm hac, hc_not.1⟩, hc_not.2⟩)
          (fun x => by simp only [List.mem_cons, hrev_mem, Finset.insert_union, Finset.mem_insert])
          (fun y hyV hex => hfar_trace y hyV (by rwa [hstep1, ite_eq_left haD1]))
          (by rwa [hstep1, ite_eq_left haD1] at hc_in_final)
          (by rwa [hstep1, ite_eq_left haD1] at hVX_in_final)
      · have haD2 : a ∉ 𝒟₂ := fun h => haD1 ((hagree a hac).mpr h)
        rw [ite_eq_right haD1, ite_eq_right haD2]
        exact canonicalTreeLoop_pre_flip_coupling Φ 𝒞 𝒟₁ 𝒟₂ V_X c hD1 hD2 hagree hc_flipD
          A (insert a R) (a :: rev)
          hA_sub (Finset.insert_subset ha_spec.1 hR_sub)
          (by
            simp only [Finset.mem_union, Finset.mem_insert, not_or] at hc_not ⊢
            exact ⟨hc_not.1, Ne.symm hac, hc_not.2⟩)
          (fun x => by simp only [List.mem_cons, hrev_mem, Finset.union_insert, Finset.mem_insert])
          (fun y hyV hex => hfar_trace y hyV (by rwa [hstep1, ite_eq_right haD1]))
          (by rwa [hstep1, ite_eq_right haD1] at hc_in_final)
          (by rwa [hstep1, ite_eq_right haD1] at hVX_in_final)
  · -- Contradiction: loop terminated without ever seeing `c`, contradicting `hc_in_final`!
    exfalso
    have hdone : canonicalTreeLoop Φ 𝒞 𝒟₁ A R rev = (A, R, rev) := by
      rw [canonicalTreeLoop, dite_eq_right h1]
    rw [hdone] at hc_in_final
    exact hc_not hc_in_final
termination_by (𝒞 \ (A ∪ R)).card
decreasing_by
  · exact card_sdiff_union_insert_left_lt ha_spec.1 ha_spec.2.2.1 ha_spec.2.1
  · exact card_sdiff_union_insert_right_lt ha_spec.1 ha_spec.2.2.1 ha_spec.2.1

/-- **Key invariance of `Route` (Section 6.4, `main.tex:2875-2892`)**:
for any `T ∈ 𝔗_{𝒞, c₀}`, `X ∈ allViolSet T ∩ solSet (free(T))`, and `c ∈ 𝒜(X, T)`,
setting `T' = T △ {c}` preserves membership in `𝔗_{𝒞, c₀}`, satisfaction/violation support,
the violated trace, and the safe set `𝒜(X, T') = 𝒜(X, T)`. -/
theorem route_flip_invariance [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [∀ v, DecidableEq (Q v)] [Fintype C] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) {𝒞 T : Finset C} {c₀ c : C}
    {X : Assignment V Q}
    (hT : T ∈ Φ.twoTrees 𝒞 c₀)
    (hX : X ∈ Φ.allViolSet T ∩ Φ.solSet (freeConstraints Φ 𝒞 c₀ T))
    (hc : c ∈ safeSet Φ 𝒞 c₀ X T) :
    let T' := toggleElem T c
    T' ∈ Φ.twoTrees 𝒞 c₀ ∧
    X ∈ Φ.allViolSet T' ∩ Φ.solSet (freeConstraints Φ 𝒞 c₀ T') ∧
    safeSet Φ 𝒞 c₀ X T' = safeSet Φ 𝒞 c₀ X T := by
  intro T'
  have hT' := (mem_twoTrees_iff Φ 𝒞 c₀ T).mp hT
  have hc₀C : c₀ ∈ 𝒞 := hT'.1 hT'.2.1
  have hspecT := canonicalTreeState_spec Φ hc₀C hT'.2.1
  have hfixT : canonicalTree Φ 𝒞 c₀ T = T := canonicalTree_fixed_point Φ hT
  let V_X : Finset C := 𝒞.filter (fun d => Φ.violates d X = true)
  have hT_sub_VX : T ⊆ V_X := fun d hd => by
    have hv := (CSPFormula.mem_allViolSet_iff Φ T X).mp (Finset.mem_inter.mp hX).1 d hd
    exact Finset.mem_filter.mpr ⟨hT'.1 hd, by simp [CSPFormula.violates, hv]⟩
  have hVX_sub_TR : V_X ⊆ T ∪ canonicalRejected Φ 𝒞 c₀ T := by
    intro d hd
    have hdsat := (CSPFormula.mem_solSet_iff Φ (freeConstraints Φ 𝒞 c₀ T) X).mp
      (Finset.mem_inter.mp hX).2
    by_contra hnot
    have hdfree : d ∈ freeConstraints Φ 𝒞 c₀ T :=
      Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hd).1, hnot⟩
    have hs := hdsat d hdfree
    have hv := (Finset.mem_filter.mp hd).2
    simp [CSPFormula.violates, hs] at hv
  -- Unpack `c ∈ safeSet Φ 𝒞 c₀ X T`.
  have hvt_nd : (violTrace Φ 𝒞 c₀ X T).Nodup := hspecT.2.2.2.2.2.2.2.2.2.1.filter _
  obtain ⟨hc_ne, L₁, L₂, hvt_eq, hL₂_far⟩ := (mem_safeSetOfList_iff Φ 𝒞 c₀ hvt_nd).mp hc
  have hc_in_vt : c ∈ violTrace Φ 𝒞 c₀ X T := by rw [hvt_eq]; simp
  have hc_in_tr : c ∈ canonicalTrace Φ 𝒞 c₀ T := (List.mem_filter.mp hc_in_vt).1
  have hc_viol : Φ.violates c X = true := (List.mem_filter.mp hc_in_vt).2
  have hc_in_TR : c ∈ T ∪ canonicalRejected Φ 𝒞 c₀ T := by
    have := (hspecT.2.2.2.2.2.2.2.2.2.2 c).mp hc_in_tr
    rwa [hfixT] at this
  have hc_in_C : c ∈ 𝒞 := Finset.union_subset hT'.1 hspecT.2.2.1 hc_in_TR
  have hc_in_VX : c ∈ V_X := Finset.mem_filter.mpr ⟨hc_in_C, hc_viol⟩
  have hT'_sub_VX : T' ⊆ V_X := by
    dsimp [T', toggleElem]
    split_ifs
    · exact (Finset.erase_subset _ _).trans hT_sub_VX
    · exact Finset.insert_subset hc_in_VX hT_sub_VX
  have hc₀_in_T' : c₀ ∈ T' := by
    dsimp [T', toggleElem]; split_ifs
    · exact Finset.mem_erase.mpr ⟨hc_ne.symm, hT'.2.1⟩
    · exact Finset.mem_insert_of_mem hT'.2.1
  have hagree : ∀ x, x ≠ c → (x ∈ T ↔ x ∈ T') := fun x hne => by
    dsimp [T', toggleElem]; split_ifs
    · simp [Finset.mem_erase, hne]
    · simp [Finset.mem_insert, hne]
  have hc_flipD : c ∈ T ↔ c ∉ T' := by
    dsimp [T', toggleElem]; split_ifs with h
    · simp [h]
    · simp [h]
  -- Translate `hL₂_far` from `violTrace` to `canonicalTrace`.
  have hfar_tr : ∀ y ∈ V_X,
      (∃ M₁ M₂ : List C, canonicalTrace Φ 𝒞 c₀ T = M₁ ++ c :: M₂ ∧ y ∈ M₂) →
      ¬(sqGraph (Φ.depGraph 𝒞)).Adj c y := by
    intro y hyV ⟨M₁, M₂, htr_eq, hyM2⟩
    have hfilt : violTrace Φ 𝒞 c₀ X T =
        M₁.filter (fun d => Φ.violates d X) ++ c :: M₂.filter (fun d => Φ.violates d X) := by
      unfold violTrace; rw [htr_eq, List.filter_append, List.filter_cons, ite_eq_left hc_viol]
    -- Since `violTrace` is `Nodup`, `M₂.filter = L₂`!
    have hM2_eq : M₂.filter (fun d => Φ.violates d X) = L₂ := by
      rw [hvt_eq] at hfilt
      have hnd1 := hvt_nd; rw [hvt_eq] at hnd1
      -- Unique splitting at `c` in a `Nodup` list:
      have hc_not_L1 : c ∉ L₁ := by
        intro hm
        have := List.nodup_append.mp hnd1
        exact this.2.2 c hm c List.mem_cons_self rfl
      have hc_not_M1 : c ∉ M₁.filter (fun d => Φ.violates d X) := by
        intro hm
        have hnd2 := hvt_nd; rw [hvt_eq, hfilt] at hnd2
        exact (List.nodup_append.mp hnd2).2.2 c hm c List.mem_cons_self rfl
      have hsplit : ∀ {A B A' B' : List C},
          c ∉ A → c ∉ A' → A ++ c :: B = A' ++ c :: B' → B = B' := by
        intro A B A' B' hA hA' hEq
        induction A generalizing A' with
        | nil =>
          cases A' with
          | nil => exact (List.cons.inj hEq).2
          | cons x xs =>
            have hx : c = x := (List.cons.inj hEq).1
            exact absurd (hx ▸ List.mem_cons_self) hA'
        | cons x xs ih =>
          cases A' with
          | nil =>
            have hx : x = c := (List.cons.inj hEq).1
            exact absurd (hx ▸ List.mem_cons_self) hA
          | cons y ys =>
            exact ih (fun h => hA (List.mem_cons_of_mem _ h))
              (fun h => hA' (List.mem_cons_of_mem _ h)) (List.cons.inj hEq).2
      exact (hsplit hc_not_L1 hc_not_M1 hfilt).symm
    have hyL2 : y ∈ L₂ := by
      rw [← hM2_eq, List.mem_filter]
      exact ⟨hyM2, (Finset.mem_filter.mp hyV).2⟩
    exact hL₂_far y hyL2
  -- Invoke `canonicalTreeLoop_pre_flip_coupling` from `{c₀}, ∅, [c₀]`!
  have hcoup := canonicalTreeLoop_pre_flip_coupling Φ 𝒞 T T' V_X c hT_sub_VX hT'_sub_VX
    hagree hc_flipD {c₀} ∅ [c₀]
    (Finset.singleton_subset_iff.mpr hc₀C) (Finset.empty_subset _)
    (by simp [hc_ne]) (fun x => by simp)
    (fun y hyV hex => hfar_tr y hyV hex)
    (by change c ∈ canonicalTree Φ 𝒞 c₀ T ∪ canonicalRejected Φ 𝒞 c₀ T; rwa [hfixT])
    (by change V_X ⊆ canonicalTree Φ 𝒞 c₀ T ∪ canonicalRejected Φ 𝒞 c₀ T; rwa [hfixT])
  rcases hcoup with ⟨hA_eq, hc_flip_res, hVX_eq, hrev_eq⟩
  -- Deduce `canonicalTree Φ 𝒞 c₀ T' = T'`!
  have hfixT' : canonicalTree Φ 𝒞 c₀ T' = T' := by
    ext x
    by_cases hxc : x = c
    · subst x
      have h1 : c ∈ canonicalTree Φ 𝒞 c₀ T ↔ c ∈ T := by rw [hfixT]
      have h2 : c ∈ canonicalTree Φ 𝒞 c₀ T ↔ c ∉ canonicalTree Φ 𝒞 c₀ T' := hc_flip_res
      tauto
    · have h1 := Finset.ext_iff.mp hA_eq x
      simp only [Finset.mem_erase, hxc, ne_eq, not_false_eq_true, true_and] at h1
      change x ∈ canonicalTree Φ 𝒞 c₀ T ↔ x ∈ canonicalTree Φ 𝒞 c₀ T' at h1
      rw [hfixT] at h1
      rw [← h1, hagree x hxc]
  have hT'_mem : T' ∈ Φ.twoTrees 𝒞 c₀ := by
    have := canonicalTree_mem_twoTrees Φ hc₀C hc₀_in_T'
    rwa [hfixT'] at this
  -- Deduce `X ∈ allViolSet T' ∩ solSet (free T')`.
  have hX' : X ∈ Φ.allViolSet T' ∩ Φ.solSet (freeConstraints Φ 𝒞 c₀ T') := by
    rw [Finset.mem_inter, CSPFormula.mem_allViolSet_iff, CSPFormula.mem_solSet_iff]
    refine ⟨fun d hd => by
      have hv := (Finset.mem_filter.mp (hT'_sub_VX hd)).2
      simpa [CSPFormula.violates] using hv, fun d hd => ?_⟩
    cases hs : Φ.satisfies d X with
    | true => rfl
    | false =>
      exfalso
      have hdV : d ∈ V_X :=
        Finset.mem_filter.mpr ⟨Finset.sdiff_subset hd, by simp [CSPFormula.violates, hs]⟩
      have hdTR1 : d ∈ (canonicalTree Φ 𝒞 c₀ T ∪ canonicalRejected Φ 𝒞 c₀ T) ∩ V_X :=
        Finset.mem_inter.mpr ⟨by rw [hfixT]; exact hVX_sub_TR hdV, hdV⟩
      have hdTR2 : d ∈ (canonicalTree Φ 𝒞 c₀ T' ∪ canonicalRejected Φ 𝒞 c₀ T') ∩ V_X :=
        hVX_eq ▸ hdTR1
      have hdTR2' : d ∈ T' ∪ canonicalRejected Φ 𝒞 c₀ T' := by
        have := (Finset.mem_inter.mp hdTR2).1; rwa [hfixT'] at this
      exact (Finset.mem_sdiff.mp hd).2 hdTR2'
  -- Deduce `violTrace Φ 𝒞 c₀ X T' = violTrace Φ 𝒞 c₀ X T`, hence `safeSet` equal!
  have hvt_eq' : violTrace Φ 𝒞 c₀ X T' = violTrace Φ 𝒞 c₀ X T := by
    have hfilt_agree : ∀ (L : List C), (∀ d ∈ L, d ∈ 𝒞) →
        L.filter (fun d => Φ.violates d X) = L.filter (fun d => decide (d ∈ V_X)) := fun L hL => by
      induction L with
      | nil => rfl
      | cons a tl ih =>
        have haC : a ∈ 𝒞 := hL a List.mem_cons_self
        have htlC : ∀ d ∈ tl, d ∈ 𝒞 := fun d hd => hL d (List.mem_cons_of_mem _ hd)
        have hbool : Φ.violates a X = decide (a ∈ V_X) := by
          cases hv : Φ.violates a X <;> simp [V_X, haC, hv]
        simp [List.filter_cons, hbool, ih htlC]
    have htr1_sub : ∀ d ∈ canonicalTrace Φ 𝒞 c₀ T, d ∈ 𝒞 := fun d hd =>
      Finset.union_subset hspecT.2.1 hspecT.2.2.1 ((hspecT.2.2.2.2.2.2.2.2.2.2 d).mp hd)
    have hspecT' := canonicalTreeState_spec Φ hc₀C hc₀_in_T'
    have htr2_sub : ∀ d ∈ canonicalTrace Φ 𝒞 c₀ T', d ∈ 𝒞 := fun d hd =>
      Finset.union_subset hspecT'.2.1 hspecT'.2.2.1 ((hspecT'.2.2.2.2.2.2.2.2.2.2 d).mp hd)
    unfold violTrace
    rw [hfilt_agree _ htr2_sub, hfilt_agree _ htr1_sub]
    unfold canonicalTrace
    rw [List.filter_reverse, List.filter_reverse]
    exact congrArg List.reverse hrev_eq.symm
  refine ⟨hT'_mem, hX', ?_⟩
  unfold safeSet
  rw [hvt_eq']

/-- **Algorithm 7 (`Route`)**: parity-pairing randomized transport on tree-assignment pairs
`(T, X)`, preserving `X` and flipping a uniformly random `c ∈ 𝒜(X, T)` when nonempty. -/
@[expose] noncomputable def routePMF [DecidableEq V] [Fintype C] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C)
    (T : Finset C) (X : Assignment V Q) : CostedPMF (Finset C × Assignment V Q) :=
  let A := safeSet Φ 𝒞 c₀ X T
  let q := (T ∪ canonicalRejected Φ 𝒞 c₀ T).card
  let t := (Φ.maxWidth 𝒞 + 1) * (Φ.maxDepDeg 𝒞 + 1) ^ 4 * T.card + 1
  if hA : A.Nonempty then
    have : Nonempty {c : C // c ∈ A} := ⟨⟨hA.choose, hA.choose_spec⟩⟩
    (uniformPMF {c : C // c ∈ A}).map fun c => ((toggleElem T c.1, X), q, t)
  else
    PMF.pure ((T, X), q, t)

/-- **Lemma 18 (`lem:samp-parity-pairing`)**:
`routePMF Φ 𝒞 c₀ T X` leaves `X` unchanged, transports `ν_even` exactly to `ν_odd` and
`ν_odd` exactly to `ν_even`, and incurs deterministic oracle cost `≤ (D^2 + 1) |T|`
and time steps `≤ (k + 1) (D + 1)^4 |T| + 1`. -/
theorem routePMF_correctness [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)] [Fintype C] [DecidableEq C] [LinearOrder C]
    (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C}
    {D k : ℕ} (hc₀ : c₀ ∈ 𝒞)
    (hpos : ∀ 𝒟 ⊆ 𝒞, 0 < Φ.partitionFun 𝒟)
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k) :
    (∀ T X s, s ∈ (routePMF Φ 𝒞 c₀ T X).support → s.1.2 = X) ∧
    (∀ T' ∈ Φ.twoTrees 𝒞 c₀, ∀ X : Assignment V Q,
      ∑ T ∈ Φ.twoTrees 𝒞 c₀,
        nuEven Φ 𝒞 c₀ T X * pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.1.1 = T') =
      nuOdd Φ 𝒞 c₀ T' X) ∧
    (∀ T' ∈ Φ.twoTrees 𝒞 c₀, ∀ X : Assignment V Q,
      ∑ T ∈ Φ.twoTrees 𝒞 c₀,
        nuOdd Φ 𝒞 c₀ T X * pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.1.1 = T') =
      nuEven Φ 𝒞 c₀ T' X) ∧
    (∀ T ∈ Φ.twoTrees 𝒞 c₀, ∀ X s, s ∈ (routePMF Φ 𝒞 c₀ T X).support →
      s.2.1 ≤ (D ^ 2 + 1) * T.card ∧
      s.2.2 ≤ (k + 1) * (D + 1) ^ 4 * T.card + 1) := by
  classical
  -- Helper: transition probability `P(T → T' | X)` under `routePMF`.
  have hprob_eq : ∀ T T' : Finset C, ∀ X : Assignment V Q,
      pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.1.1 = T') =
      if hA : (safeSet Φ 𝒞 c₀ X T).Nonempty then
        if ∃ c ∈ safeSet Φ 𝒞 c₀ X T, toggleElem T c = T' then
          ((safeSet Φ 𝒞 c₀ X T).card : ℝ)⁻¹
        else 0
      else if T = T' then 1 else 0 := by
    intro T T' X
    unfold routePMF
    dsimp only
    by_cases hA : (safeSet Φ 𝒞 c₀ X T).Nonempty
    · rw [dite_eq_left hA, dite_eq_left hA]
      have : Nonempty {c : C // c ∈ safeSet Φ 𝒞 c₀ X T} := ⟨⟨hA.choose, hA.choose_spec⟩⟩
      have hmap : pmfProb (PMF.map
            (fun c : {c : C // c ∈ safeSet Φ 𝒞 c₀ X T} =>
              ((toggleElem T c.1, X), (T ∪ canonicalRejected Φ 𝒞 c₀ T).card,
               (Φ.maxWidth 𝒞 + 1) * (Φ.maxDepDeg 𝒞 + 1) ^ 4 * T.card + 1))
            (uniformPMF {c : C // c ∈ safeSet Φ 𝒞 c₀ X T}))
            (fun s => s.1.1 = T') =
          pmfProb (uniformPMF {c : C // c ∈ safeSet Φ 𝒞 c₀ X T})
            (fun c => toggleElem T c.1 = T') := by
        unfold pmfProb
        exact (pmfExp_map_nonneg _ _ (fun _ => by split_ifs <;> norm_num)
          (hasSum_fintype _).summable).2
      rw [hmap, pmfProb_uniformOfFintype, Fintype.card_coe]
      by_cases hex : ∃ c ∈ safeSet Φ 𝒞 c₀ X T, toggleElem T c = T'
      · rw [ite_eq_left hex]
        rcases hex with ⟨c, hcA, hEq⟩
        -- Uniqueness of `c` such that `toggleElem T c = T'`:
        have huniq : Finset.univ.filter (fun x : {c : C // c ∈ safeSet Φ 𝒞 c₀ X T} =>
            toggleElem T x.1 = T') = {⟨c, hcA⟩} := by
          ext ⟨x, hxA⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Subtype.mk.injEq]
          constructor
          · intro hxEq
            by_contra hne
            have h1 : x ∈ toggleElem T x ↔ x ∉ T := by
              unfold toggleElem; split_ifs with h <;> simp [h]
            have h2 : x ∈ toggleElem T c ↔ x ∈ T := by
              unfold toggleElem; split_ifs <;> simp [hne]
            rw [hxEq, ← hEq] at h1; tauto
          · rintro rfl; exact hEq
        rw [huniq, Finset.card_singleton, Nat.cast_one, one_div]
      · rw [ite_eq_right hex]
        have hemp : Finset.univ.filter (fun x : {c : C // c ∈ safeSet Φ 𝒞 c₀ X T} =>
            toggleElem T x.1 = T') = ∅ := by
          ext ⟨x, hxA⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]
          intro h; exact hex ⟨x, hxA, h⟩
        rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    · rw [dite_eq_right hA, dite_eq_right hA]
      unfold pmfProb pmfExp
      rw [tsum_eq_single ((T, X), (T ∪ canonicalRejected Φ 𝒞 c₀ T).card,
        (Φ.maxWidth 𝒞 + 1) * (Φ.maxDepDeg 𝒞 + 1) ^ 4 * T.card + 1)]
      · simp
      · intro s hs; simp [hs]
  -- Helper: singleton `{c₀}` is a 2-tree.
  have hsing_twoTree : ({c₀} : Finset C) ∈ Φ.twoTrees 𝒞 c₀ := by
    rw [mem_twoTrees_iff]
    refine ⟨Finset.singleton_subset_iff.mpr hc₀, Finset.mem_singleton_self c₀,
      Finset.singleton_nonempty c₀, fun u hu v hv => by
        rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
        exact (Φ.depGraph 𝒞).loopless.irrefl _, by
      have : Nonempty {x : C // x ∈ (({c₀} : Finset C) : Set C)} :=
        ⟨⟨c₀, Finset.mem_coe.mpr (Finset.mem_singleton_self c₀)⟩⟩
      exact SimpleGraph.Connected.mk fun a b => by
        have : a = b := Subtype.ext ((Finset.mem_singleton.mp a.2).trans
          (Finset.mem_singleton.mp b.2).symm)
        subst this; exact SimpleGraph.Reachable.refl a⟩
  -- Helper: singleton `X ∈ solSet (𝒞.erase c₀) ∧ violates c₀ X` has `safeSet = ∅`.
  have hsing_safe : ∀ X : Assignment V Q,
      Φ.violates c₀ X = true → X ∈ Φ.solSet (𝒞.erase c₀) →
      safeSet Φ 𝒞 c₀ X {c₀} = ∅ := by
    intro X _ hsat
    have hspec := canonicalTreeState_spec Φ hc₀ (Finset.mem_singleton_self c₀)
    have hnd : (violTrace Φ 𝒞 c₀ X {c₀}).Nodup := hspec.2.2.2.2.2.2.2.2.2.1.filter _
    ext c
    unfold safeSet
    rw [mem_safeSetOfList_iff Φ 𝒞 c₀ hnd]
    simp only [Finset.notMem_empty, iff_false]
    rintro ⟨hne, L₁, L₂, hEq, _⟩
    have hcmem : c ∈ violTrace Φ 𝒞 c₀ X {c₀} := by rw [hEq]; simp
    have hc_tr := (List.mem_filter.mp hcmem).1
    have hc_v := (List.mem_filter.mp hcmem).2
    have hcC : c ∈ 𝒞 :=
      Finset.union_subset hspec.2.1 hspec.2.2.1 ((hspec.2.2.2.2.2.2.2.2.2.2 c).mp hc_tr)
    have hs := (CSPFormula.mem_solSet_iff Φ (𝒞.erase c₀) X).mp hsat c
      (Finset.mem_erase.mpr ⟨hne, hcC⟩)
    simp [CSPFormula.violates, hs] at hc_v
  -- Helper: any non-exceptional `(T, X)` in `allViolSet T ∩ solSet (free T)` has nonempty safe set.
  have hnonempty_safe : ∀ T ∈ Φ.twoTrees 𝒞 c₀, ∀ X : Assignment V Q,
      X ∈ Φ.allViolSet T ∩ Φ.solSet (freeConstraints Φ 𝒞 c₀ T) →
      ¬(T = {c₀} ∧ X ∈ Φ.solSet (𝒞.erase c₀)) →
      (safeSet Φ 𝒞 c₀ X T).Nonempty := by
    intro T hT X hX hnot
    have hT' := (mem_twoTrees_iff Φ 𝒞 c₀ T).mp hT
    have hspec := canonicalTreeState_spec Φ hc₀ hT'.2.1
    have hfix : canonicalTree Φ 𝒞 c₀ T = T := canonicalTree_fixed_point Φ hT
    have hhead_tr : (canonicalTrace Φ 𝒞 c₀ T).head? = some c₀ :=
      canonicalTreeLoop_revTrace_last Φ 𝒞 T {c₀} ∅ [c₀] c₀ rfl
    have hc0_viol : Φ.violates c₀ X = true := by
      have := (CSPFormula.mem_allViolSet_iff Φ T X).mp (Finset.mem_inter.mp hX).1 c₀ hT'.2.1
      simp [CSPFormula.violates, this]
    have hhead_vt : (violTrace Φ 𝒞 c₀ X T).head? = some c₀ := by
      unfold violTrace
      cases htr : canonicalTrace Φ 𝒞 c₀ T with
      | nil => rw [htr] at hhead_tr; simp at hhead_tr
      | cons a rest =>
        rw [htr] at hhead_tr; simp only [List.head?_cons, Option.some.injEq] at hhead_tr
        subst a; simp [hc0_viol]
    have hex : ∃ d ∈ violTrace Φ 𝒞 c₀ X T, d ≠ c₀ := by
      by_cases hT1 : T = {c₀}
      · have hnot_sat : X ∉ Φ.solSet (𝒞.erase c₀) := fun hs => hnot ⟨hT1, hs⟩
        rw [CSPFormula.mem_solSet_iff] at hnot_sat; push Not at hnot_sat
        obtain ⟨d, hd, hds⟩ := hnot_sat
        have hd_viol : Φ.violates d X = true := by
          cases h : Φ.satisfies d X
          · simp [CSPFormula.violates, h]
          · exact absurd h hds
        have hd_free : d ∉ freeConstraints Φ 𝒞 c₀ T := fun hf => by
          have hs := (CSPFormula.mem_solSet_iff Φ _ X).mp (Finset.mem_inter.mp hX).2 d hf
          exact hds hs
        have hd_TR : d ∈ T ∪ canonicalRejected Φ 𝒞 c₀ T := by
          by_contra hn; exact hd_free (Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hd).2, hn⟩)
        have hd_tr : d ∈ canonicalTrace Φ 𝒞 c₀ T := by
          rw [hspec.2.2.2.2.2.2.2.2.2.2, hfix]; exact hd_TR
        exact ⟨d, List.mem_filter.mpr ⟨hd_tr, hd_viol⟩, (Finset.mem_erase.mp hd).1⟩
      · have hne_er : (T.erase c₀).Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          apply hT1; ext x; constructor
          · intro hx; rw [Finset.mem_singleton]; by_contra hne
            have : x ∈ T.erase c₀ := Finset.mem_erase.mpr ⟨hne, hx⟩
            rw [hemp] at this; exact Finset.notMem_empty x this
          · intro hx; rw [Finset.mem_singleton.mp hx]; exact hT'.2.1
        obtain ⟨d, hd⟩ := hne_er
        have hdT : d ∈ T := Finset.mem_of_mem_erase hd
        have hd_tr : d ∈ canonicalTrace Φ 𝒞 c₀ T := by
          rw [hspec.2.2.2.2.2.2.2.2.2.2, hfix]; exact Finset.mem_union_left _ hdT
        have hd_v : Φ.violates d X = true := by
          have := (CSPFormula.mem_allViolSet_iff Φ T X).mp (Finset.mem_inter.mp hX).1 d hdT
          simp [CSPFormula.violates, this]
        exact ⟨d, List.mem_filter.mpr ⟨hd_tr, hd_v⟩, (Finset.mem_erase.mp hd).1⟩
    exact safeSetOfList_nonempty_of_head Φ 𝒞 c₀ (hspec.2.2.2.2.2.2.2.2.2.1.filter _) hhead_vt hex
  -- Helper: symmetric sum over `T' ∈ Φ.twoTrees 𝒞 c₀` when `X ∈ allViolSet T' ∩ solSet (free T')`
  -- and `(safeSet Φ 𝒞 c₀ X T').Nonempty`.
  have htransport_nonempty : ∀ (parity : Bool), ∀ T' ∈ Φ.twoTrees 𝒞 c₀, ∀ X : Assignment V Q,
      X ∈ Φ.allViolSet T' ∩ Φ.solSet (freeConstraints Φ 𝒞 c₀ T') →
      (safeSet Φ 𝒞 c₀ X T').Nonempty →
      (Even T'.card ↔ parity = true) →
      ∑ T ∈ Φ.twoTrees 𝒞 c₀,
        (if (Even T.card ↔ parity = false) then
          treeWeight Φ 𝒞 c₀ T * treeCondMeasure Φ 𝒞 c₀ T X else 0) *
          pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.1.1 = T') =
      (Φ.partitionFun (𝒞.erase c₀) : ℝ)⁻¹ := by
    intro parity T' hT' X hX' hA' hpar'
    set A := safeSet Φ 𝒞 c₀ X T'
    -- Only `T = toggleElem T' c` for `c ∈ A` contribute!
    have hcont : ∀ T ∈ Φ.twoTrees 𝒞 c₀,
        (if (Even T.card ↔ parity = false) then
          treeWeight Φ 𝒞 c₀ T * treeCondMeasure Φ 𝒞 c₀ T X else 0) *
          pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.1.1 = T') =
        if T ∈ A.image (toggleElem T') then
          (Φ.partitionFun (𝒞.erase c₀) : ℝ)⁻¹ * (A.card : ℝ)⁻¹
        else 0 := by
      intro T hT
      by_cases hmem : T ∈ A.image (toggleElem T')
      · rw [ite_eq_left hmem]
        rcases Finset.mem_image.mp hmem with ⟨c, hcA, rfl⟩
        have hinv := route_flip_invariance Φ hT' hX' hcA
        have hparT : Even (toggleElem T' c).card ↔ parity = false := by
          rw [toggleElem_card_parity, ← Nat.not_even_iff_odd, hpar']
          cases parity <;> simp
        rw [ite_eq_left hparT, treeWeight_mul_treeCondMeasure Φ hinv.1 hpos X,
          ite_eq_left hinv.2.1, hprob_eq, hinv.2.2, dite_eq_left hA']
        have hex : ∃ c' ∈ A, toggleElem (toggleElem T' c) c' = T' :=
          ⟨c, hcA, toggleElem_involutive T' c⟩
        rw [ite_eq_left hex]
      · rw [ite_eq_right hmem]
        by_cases hparT : Even T.card ↔ parity = false
        · rw [ite_eq_left hparT, treeWeight_mul_treeCondMeasure Φ hT hpos X]
          by_cases hXT : X ∈ Φ.allViolSet T ∩ Φ.solSet (freeConstraints Φ 𝒞 c₀ T)
          · rw [ite_eq_left hXT, hprob_eq]
            split_ifs with hAT hex hTeq
            · exfalso
              rcases hex with ⟨c, hcAT, rfl⟩
              have hinv := route_flip_invariance Φ hT hXT hcAT
              have hcA : c ∈ A := by
                change c ∈ safeSet Φ 𝒞 c₀ X (toggleElem T c)
                rw [hinv.2.2]; exact hcAT
              exact hmem (Finset.mem_image.mpr ⟨c, hcA, toggleElem_involutive T c⟩)
            · simp
            · subst hTeq; rw [hpar'] at hparT; cases parity <;> simp at hparT
            · simp
          · rw [ite_eq_right hXT, zero_mul]
        · rw [ite_eq_right hparT, zero_mul]
    rw [Finset.sum_congr rfl hcont, ← Finset.sum_filter]
    have hsub : A.image (toggleElem T') ⊆ Φ.twoTrees 𝒞 c₀ := by
      intro T hT
      rcases Finset.mem_image.mp hT with ⟨c, hcA, rfl⟩
      exact (route_flip_invariance Φ hT' hX' hcA).1
    have hfilt : (Φ.twoTrees 𝒞 c₀).filter (fun T => T ∈ A.image (toggleElem T')) =
        A.image (toggleElem T') := by
      ext T; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hsub h
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    have hinj : Set.InjOn (toggleElem T') (A : Set C) := by
      intro c₁ _ c₂ _ hEq
      by_contra hne
      have h1 : c₁ ∈ toggleElem T' c₁ ↔ c₁ ∉ T' := by
        unfold toggleElem; split_ifs with h <;> simp [h]
      have h2 : c₁ ∈ toggleElem T' c₂ ↔ c₁ ∈ T' := by
        unfold toggleElem; split_ifs <;> simp [hne]
      rw [hEq] at h1; tauto
    rw [Finset.card_image_of_injOn hinj]
    have hAne : (A.card : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt (Finset.card_pos.mpr hA')
    field_simp [hAne]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. `X`-preservation.
    intro T X s hs
    unfold routePMF at hs
    dsimp only at hs
    split_ifs at hs with hA
    · obtain ⟨c, _, hc⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
      rw [← hc]
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hs; rw [hs]
  · -- 2. `nuEven → nuOdd`.
    intro T' hT' X
    -- Separate the exceptional singleton `X ∈ solSet (𝒞.erase c₀) ∧ violates c₀ X`.
    by_cases hexcept : Φ.violates c₀ X = true ∧ X ∈ Φ.solSet (𝒞.erase c₀)
    · -- Every even tree has `w_T ν_T(X) = 0` (since `X` only violates `c₀`),
      -- and `nuEven {c₀} X = 1/Z`.
      have hno_even : ∀ T ∈ Φ.twoTrees 𝒞 c₀, Even T.card →
          treeWeight Φ 𝒞 c₀ T * treeCondMeasure Φ 𝒞 c₀ T X = 0 := by
        intro T hT hev
        rw [treeWeight_mul_treeCondMeasure Φ hT hpos X, ite_eq_right]
        intro hXT
        have hTm := (mem_twoTrees_iff Φ 𝒞 c₀ T).mp hT
        have hT2 : 2 ≤ T.card := by
          have h1 : 1 ≤ T.card := Finset.card_pos.mpr ⟨c₀, hTm.2.1⟩
          rcases hev with ⟨m, hm⟩; omega
        have hpos_er : 0 < (T.erase c₀).card := by
          rw [Finset.card_erase_of_mem hTm.2.1]; omega
        obtain ⟨d, hd⟩ := Finset.card_pos.mp hpos_er
        have hsat := (CSPFormula.mem_solSet_iff Φ (𝒞.erase c₀) X).mp hexcept.2 d
          (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hd).1,
            hTm.1 (Finset.mem_of_mem_erase hd)⟩)
        have hviol := (CSPFormula.mem_allViolSet_iff Φ T X).mp (Finset.mem_inter.mp hXT).1 d
          (Finset.mem_of_mem_erase hd)
        simp [hsat] at hviol
      have hsum_eq : ∑ T ∈ Φ.twoTrees 𝒞 c₀,
            nuEven Φ 𝒞 c₀ T X * pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.1.1 = T') =
          Φ.solMeasure (𝒞.erase c₀) X * pmfProb (routePMF Φ 𝒞 c₀ {c₀} X) (fun s => s.1.1 = T') := by
        rw [Finset.sum_eq_single {c₀}]
        · simp [nuEven, hexcept.1]
        · intro T hT hne
          unfold nuEven
          simp only [hne, false_and, ↓reduceIte, add_zero]
          split_ifs with h
          · rw [hno_even T hT h.2, zero_mul]
          · simp
        · intro h; exact absurd hsing_twoTree h
      rw [hsum_eq, hprob_eq, hsing_safe X hexcept.1 hexcept.2, dite_eq_right (by simp)]
      by_cases hT'1 : T' = {c₀}
      · subst hT'1
        rw [ite_eq_left rfl, mul_one]
        unfold nuOdd CSPFormula.solMeasure
        have hodd1 : Odd ({c₀} : Finset C).card := by simp
        rw [ite_eq_left hexcept.2, ite_eq_left ⟨hsing_twoTree, hodd1⟩, one_div,
          treeWeight_mul_treeCondMeasure Φ hsing_twoTree hpos X, ite_eq_left]
        refine Finset.mem_inter.mpr ⟨?_, ?_⟩
        · rw [CSPFormula.mem_allViolSet_iff]
          intro c hc; rw [Finset.mem_singleton.mp hc]
          simpa [CSPFormula.violates] using hexcept.1
        · rw [CSPFormula.mem_solSet_iff]
          intro c hc
          have hcE : c ∈ 𝒞.erase c₀ := Finset.mem_erase.mpr
            ⟨fun h => by
              subst c
              exact (Finset.mem_sdiff.mp hc).2
                (Finset.mem_union_left _ (Finset.mem_singleton_self c₀)),
              Finset.sdiff_subset hc⟩
          exact (CSPFormula.mem_solSet_iff Φ _ X).mp hexcept.2 c hcE
      · rw [ite_eq_right (Ne.symm hT'1), mul_zero]
        unfold nuOdd
        split_ifs with hodd
        · rw [treeWeight_mul_treeCondMeasure Φ hT' hpos X, ite_eq_right]
          intro hXT'
          have hT'm := (mem_twoTrees_iff Φ 𝒞 c₀ T').mp hT'
          have hne_er : (T'.erase c₀).Nonempty := by
            by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
            apply hT'1; ext x; constructor
            · intro hx; rw [Finset.mem_singleton]; by_contra hne
              have : x ∈ T'.erase c₀ := Finset.mem_erase.mpr ⟨hne, hx⟩
              rw [hemp] at this; exact Finset.notMem_empty x this
            · intro hx; rw [Finset.mem_singleton.mp hx]; exact hT'm.2.1
          obtain ⟨d, hd⟩ := hne_er
          have hsat := (CSPFormula.mem_solSet_iff Φ (𝒞.erase c₀) X).mp hexcept.2 d
            (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hd).1,
              hT'm.1 (Finset.mem_of_mem_erase hd)⟩)
          have hviol := (CSPFormula.mem_allViolSet_iff Φ T' X).mp (Finset.mem_inter.mp hXT').1 d
            (Finset.mem_of_mem_erase hd)
          simp [hsat] at hviol
        · rfl
    · -- Non-exceptional `X`: the singleton term of `nuEven` is `0`!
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
            rw [ite_eq_right (fun hs => hexcept ⟨h.2, hs⟩)]
          · rfl
        rw [hsing0, add_zero]
        simp [hT]
      have hsum_eq : ∑ T ∈ Φ.twoTrees 𝒞 c₀,
            nuEven Φ 𝒞 c₀ T X * pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.1.1 = T') =
          ∑ T ∈ Φ.twoTrees 𝒞 c₀,
            (if (Even T.card ↔ false = false) then
              treeWeight Φ 𝒞 c₀ T * treeCondMeasure Φ 𝒞 c₀ T X else 0) *
              pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.1.1 = T') :=
        Finset.sum_congr rfl fun T hT => by rw [hnuEven_eq T hT]
      rw [hsum_eq]
      by_cases hodd' : Odd T'.card
      · by_cases hX' : X ∈ Φ.allViolSet T' ∩ Φ.solSet (freeConstraints Φ 𝒞 c₀ T')
        · have hnot_ex : ¬(T' = {c₀} ∧ X ∈ Φ.solSet (𝒞.erase c₀)) := by
            rintro ⟨rfl, hs⟩
            have hv : Φ.violates c₀ X = true := by
              have := (CSPFormula.mem_allViolSet_iff Φ {c₀} X).mp (Finset.mem_inter.mp hX').1 c₀
                (Finset.mem_singleton_self c₀)
              simp [CSPFormula.violates, this]
            exact hexcept ⟨hv, hs⟩
          have hA' := hnonempty_safe T' hT' X hX' hnot_ex
          have ht := htransport_nonempty false T' hT' X hX' hA' (by
            simp [Nat.not_even_iff_odd.mpr hodd'])
          rw [ht]
          unfold nuOdd
          rw [ite_eq_left ⟨hT', hodd'⟩, treeWeight_mul_treeCondMeasure Φ hT' hpos X,
            ite_eq_left hX']
        · -- `X ∉ allViolSet T' ∩ solSet (free T')`: both sides are `0`!
          unfold nuOdd
          rw [ite_eq_left ⟨hT', hodd'⟩, treeWeight_mul_treeCondMeasure Φ hT' hpos X,
            ite_eq_right hX']
          refine Finset.sum_eq_zero fun T hT => ?_
          by_cases hpar : Even T.card ↔ false = false
          · rw [ite_eq_left hpar, treeWeight_mul_treeCondMeasure Φ hT hpos X]
            by_cases hXT : X ∈ Φ.allViolSet T ∩ Φ.solSet (freeConstraints Φ 𝒞 c₀ T)
            · rw [ite_eq_left hXT, hprob_eq]
              split_ifs with hAT hex hTeq
              · exfalso
                rcases hex with ⟨c, hcAT, rfl⟩
                exact hX' (route_flip_invariance Φ hT hXT hcAT).2.1
              · simp
              · subst hTeq; exact absurd hXT hX'
              · simp
            · rw [ite_eq_right hXT, zero_mul]
          · rw [ite_eq_right hpar, zero_mul]
      · -- `¬Odd T'.card`, i.e., `Even T'.card`: both sides are `0`!
        unfold nuOdd
        rw [ite_eq_right (fun h => hodd' h.2)]
        refine Finset.sum_eq_zero fun T hT => ?_
        by_cases hpar : Even T.card ↔ false = false
        · have hevT : Even T.card := by simpa using hpar
          rw [ite_eq_left hpar, treeWeight_mul_treeCondMeasure Φ hT hpos X]
          by_cases hXT : X ∈ Φ.allViolSet T ∩ Φ.solSet (freeConstraints Φ 𝒞 c₀ T)
          · rw [ite_eq_left hXT, hprob_eq]
            split_ifs with hAT hex hTeq
            · exfalso
              rcases hex with ⟨c, _, rfl⟩
              -- `Even T.card` ⇒ `Odd (toggleElem T c).card`, contradicting `¬Odd T'.card`!
              have hodd_tog : Odd (toggleElem T c).card := by
                rw [← Nat.not_even_iff_odd, toggleElem_card_parity, ← Nat.not_even_iff_odd]
                exact not_not.mpr hevT
              exact hodd' hodd_tog
            · simp
            · exfalso
              have hnot_ex : ¬(T = {c₀} ∧ X ∈ Φ.solSet (𝒞.erase c₀)) := by
                rintro ⟨rfl, _⟩; simp at hevT
              exact hAT (hnonempty_safe T hT X hXT hnot_ex)
            · simp
          · rw [ite_eq_right hXT, zero_mul]
        · rw [ite_eq_right hpar, zero_mul]
  · -- 3. `nuOdd → nuEven`.
    intro T' hT' X
    by_cases hexcept : Φ.violates c₀ X = true ∧ X ∈ Φ.solSet (𝒞.erase c₀)
    · -- Only `T = {c₀}` has nonzero `nuOdd`!
      have hno_other : ∀ T ∈ Φ.twoTrees 𝒞 c₀, T ≠ {c₀} →
          treeWeight Φ 𝒞 c₀ T * treeCondMeasure Φ 𝒞 c₀ T X = 0 := by
        intro T hT hne
        rw [treeWeight_mul_treeCondMeasure Φ hT hpos X, ite_eq_right]
        intro hXT
        have hTm := (mem_twoTrees_iff Φ 𝒞 c₀ T).mp hT
        have hne_er : (T.erase c₀).Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          apply hne; ext x; constructor
          · intro hx; rw [Finset.mem_singleton]; by_contra hne'
            have : x ∈ T.erase c₀ := Finset.mem_erase.mpr ⟨hne', hx⟩
            rw [hemp] at this; exact Finset.notMem_empty x this
          · intro hx; rw [Finset.mem_singleton.mp hx]; exact hTm.2.1
        obtain ⟨d, hd⟩ := hne_er
        have hsat := (CSPFormula.mem_solSet_iff Φ (𝒞.erase c₀) X).mp hexcept.2 d
          (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hd).1,
            hTm.1 (Finset.mem_of_mem_erase hd)⟩)
        have hviol := (CSPFormula.mem_allViolSet_iff Φ T X).mp (Finset.mem_inter.mp hXT).1 d
          (Finset.mem_of_mem_erase hd)
        simp [hsat] at hviol
      have hsum_eq : ∑ T ∈ Φ.twoTrees 𝒞 c₀,
            nuOdd Φ 𝒞 c₀ T X * pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.1.1 = T') =
          (Φ.partitionFun (𝒞.erase c₀) : ℝ)⁻¹ *
            pmfProb (routePMF Φ 𝒞 c₀ {c₀} X) (fun s => s.1.1 = T') := by
        rw [Finset.sum_eq_single {c₀}]
        · unfold nuOdd
          rw [ite_eq_left ⟨hsing_twoTree, by simp⟩,
            treeWeight_mul_treeCondMeasure Φ hsing_twoTree hpos X, ite_eq_left]
          refine Finset.mem_inter.mpr ⟨?_, ?_⟩
          · rw [CSPFormula.mem_allViolSet_iff]
            intro c hc; rw [Finset.mem_singleton.mp hc]
            simpa [CSPFormula.violates] using hexcept.1
          · rw [CSPFormula.mem_solSet_iff]
            intro c hc
            exact (CSPFormula.mem_solSet_iff Φ _ X).mp hexcept.2 c
              (Finset.mem_erase.mpr ⟨fun h => by
                subst c; exact (Finset.mem_sdiff.mp hc).2
                  (Finset.mem_union_left _ (Finset.mem_singleton_self c₀)), Finset.sdiff_subset hc⟩)
        · intro T hT hne
          unfold nuOdd; split_ifs with h
          · rw [hno_other T hT hne, zero_mul]
          · simp
        · intro h; exact absurd hsing_twoTree h
      rw [hsum_eq, hprob_eq, hsing_safe X hexcept.1 hexcept.2, dite_eq_right (by simp)]
      by_cases hT'1 : T' = {c₀}
      · subst hT'1
        rw [ite_eq_left rfl, mul_one]
        unfold nuEven CSPFormula.solMeasure
        simp [hexcept.1, hexcept.2, one_div]
      · rw [ite_eq_right (Ne.symm hT'1), mul_zero]
        unfold nuEven
        simp only [hT'1, false_and, ↓reduceIte, add_zero]
        split_ifs with h
        · exact (hno_other T' hT' hT'1).symm
        · rfl
    · -- Non-exceptional `X`: source is ODD (`parity = true`), target is EVEN (`parity = true`)!
      have hnuOdd_eq : ∀ T ∈ Φ.twoTrees 𝒞 c₀,
          nuOdd Φ 𝒞 c₀ T X =
            if (Even T.card ↔ true = false) then
              treeWeight Φ 𝒞 c₀ T * treeCondMeasure Φ 𝒞 c₀ T X else 0 := by
        intro T hT
        unfold nuOdd
        simp [hT, Nat.not_even_iff_odd]
      have hsum_eq : ∑ T ∈ Φ.twoTrees 𝒞 c₀,
            nuOdd Φ 𝒞 c₀ T X * pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.1.1 = T') =
          ∑ T ∈ Φ.twoTrees 𝒞 c₀,
            (if (Even T.card ↔ true = false) then
              treeWeight Φ 𝒞 c₀ T * treeCondMeasure Φ 𝒞 c₀ T X else 0) *
              pmfProb (routePMF Φ 𝒞 c₀ T X) (fun s => s.1.1 = T') :=
        Finset.sum_congr rfl fun T hT => by rw [hnuOdd_eq T hT]
      rw [hsum_eq]
      have hsing0 :
          (if T' = {c₀} ∧ Φ.violates c₀ X = true then Φ.solMeasure (𝒞.erase c₀) X else 0) = 0 := by
        split_ifs with h
        · unfold CSPFormula.solMeasure; rw [ite_eq_right (fun hs => hexcept ⟨h.2, hs⟩)]
        · rfl
      by_cases hev' : Even T'.card
      · by_cases hX' : X ∈ Φ.allViolSet T' ∩ Φ.solSet (freeConstraints Φ 𝒞 c₀ T')
        · have hnot_ex : ¬(T' = {c₀} ∧ X ∈ Φ.solSet (𝒞.erase c₀)) := by
            rintro ⟨rfl, _⟩; simp at hev'
          have hA' := hnonempty_safe T' hT' X hX' hnot_ex
          rw [htransport_nonempty true T' hT' X hX' hA' (by simp [hev'])]
          unfold nuEven
          rw [ite_eq_left ⟨hT', hev'⟩, hsing0, add_zero,
            treeWeight_mul_treeCondMeasure Φ hT' hpos X, ite_eq_left hX']
        · unfold nuEven
          rw [ite_eq_left ⟨hT', hev'⟩, hsing0, add_zero,
            treeWeight_mul_treeCondMeasure Φ hT' hpos X, ite_eq_right hX']
          refine Finset.sum_eq_zero fun T hT => ?_
          by_cases hpar : Even T.card ↔ true = false
          · rw [ite_eq_left hpar, treeWeight_mul_treeCondMeasure Φ hT hpos X]
            by_cases hXT : X ∈ Φ.allViolSet T ∩ Φ.solSet (freeConstraints Φ 𝒞 c₀ T)
            · rw [ite_eq_left hXT, hprob_eq]
              split_ifs with hAT hex hTeq
              · exfalso
                rcases hex with ⟨c, hcAT, rfl⟩
                exact hX' (route_flip_invariance Φ hT hXT hcAT).2.1
              · simp
              · subst hTeq; exact absurd hXT hX'
              · simp
            · rw [ite_eq_right hXT, zero_mul]
          · rw [ite_eq_right hpar, zero_mul]
      · unfold nuEven
        rw [ite_eq_right (fun h => hev' h.2), hsing0, add_zero]
        refine Finset.sum_eq_zero fun T hT => ?_
        by_cases hpar : Even T.card ↔ true = false
        · have hoddT : Odd T.card := Nat.not_even_iff_odd.mp (by simpa using hpar)
          rw [ite_eq_left hpar, treeWeight_mul_treeCondMeasure Φ hT hpos X]
          by_cases hXT : X ∈ Φ.allViolSet T ∩ Φ.solSet (freeConstraints Φ 𝒞 c₀ T)
          · rw [ite_eq_left hXT, hprob_eq]
            split_ifs with hAT hex hTeq
            · exfalso
              rcases hex with ⟨c, _, rfl⟩
              exact hev' ((toggleElem_card_parity T c).mpr hoddT)
            · simp
            · exfalso
              have hnot_ex : ¬(T = {c₀} ∧ X ∈ Φ.solSet (𝒞.erase c₀)) := by
                rintro ⟨rfl, hs⟩
                have hv : Φ.violates c₀ X = true := by
                  have := (CSPFormula.mem_allViolSet_iff Φ {c₀} X).mp (Finset.mem_inter.mp hXT).1 c₀
                    (Finset.mem_singleton_self c₀)
                  simp [CSPFormula.violates, this]
                exact hexcept ⟨hv, hs⟩
              exact hAT (hnonempty_safe T hT X hXT hnot_ex)
            · simp
          · rw [ite_eq_right hXT, zero_mul]
        · rw [ite_eq_right hpar, zero_mul]
  · -- 4. Oracle cost and time step bounds.
    intro T hT X s hs
    have hq_eq : s.2.1 = (T ∪ canonicalRejected Φ 𝒞 c₀ T).card ∧
        s.2.2 = (Φ.maxWidth 𝒞 + 1) * (Φ.maxDepDeg 𝒞 + 1) ^ 4 * T.card + 1 := by
      unfold routePMF at hs
      dsimp only at hs
      split_ifs at hs with hA
      · obtain ⟨c, _, hc⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
        rw [← hc]; exact ⟨rfl, rfl⟩
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hs; rw [hs]; exact ⟨rfl, rfl⟩
    rw [hq_eq.1, hq_eq.2]
    have hR := card_canonicalRejected_le Φ hD hT
    have hW : Φ.maxWidth 𝒞 ≤ k := Finset.sup_le fun c hc => hk c hc
    have hM : Φ.maxDepDeg 𝒞 ≤ D := Finset.sup_le fun c hc => hD c hc
    refine ⟨?_, ?_⟩
    · calc (T ∪ canonicalRejected Φ 𝒞 c₀ T).card
          ≤ T.card + (canonicalRejected Φ 𝒞 c₀ T).card := Finset.card_union_le _ _
        _ ≤ T.card + D ^ 2 * T.card := Nat.add_le_add_left hR _
        _ = (D ^ 2 + 1) * T.card := by ring
    · have h1 : Φ.maxWidth 𝒞 + 1 ≤ k + 1 := Nat.add_le_add_right hW 1
      have h2 : (Φ.maxDepDeg 𝒞 + 1) ^ 4 ≤ (D + 1) ^ 4 :=
        Nat.pow_le_pow_left (Nat.add_le_add_right hM 1) 4
      exact Nat.add_le_add_right (Nat.mul_le_mul_right T.card (Nat.mul_le_mul h1 h2)) 1

end ParityRouting

end Papers.arxiv_2608_08616
