/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Unweighted.Hall
public import Papers.arxiv_2608_30945.Weighted.Contraction
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Chain
import Papers.arxiv_2608_30945.Weighted.RoundingEssential

/-!
# Rounding a Hall-deficient terminal set (Lemmas 5.6 and 5.8)

Formalization of Lemmas 5.6 and 5.8 of Section 5.2 of arXiv:2608.30945v1, analyzing
`RoundAndRemove` (Algorithm 5):

* `exists_minimalHallDeficient_of_no_matching`: if no matching from `PT(G, T)` to `T` saturates
  `T`, then there exists an inclusion-minimal Hall-deficient set `S ⊆ T`.
* `roundedPart`, `RoundedPartsValid`, `lemma_5_6_of_minimalHallDeficient`, `lemma_5_6`: the
  rounded parts `V_{t_S} = {t_S}` and `V_t = {t, M(t)}` (`t ∈ S \ {t_S}`) partition
  `S ∪ PT(G, S)`, are connected to their terminals, and satisfy the weighted capacity bound.
* `restrictSplitAssignmentSet`, `lemma_5_8_witness`, `lemma_5_8`, `extendRoundedPartition`,
  `lemma_5_8_partition`: restricting a flow-essential split-assignment to `G ∖ (S ∪ PT(G, S))`
  preserves the Flow-Essential Split-Assignment Condition (using `lemma_5_7` from
  `Weighted.RoundingEssential`), and combining a valid weighted partition of the remaining instance
  with the rounded parts yields a valid weighted partition of `(G, T, c, w)`.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

variable {V : Type*}

/-! ### Existence of a minimal Hall-deficient set -/

/-- If no matching from `PT(G, T)` to `T` saturates `T`, then there is an inclusion-minimal
Hall-deficient set `S ⊆ T`. -/
theorem exists_minimalHallDeficient_of_no_matching [Finite V] {G : Digraph V} {T : Finset V}
    (hno : ¬ ∃ f : {t // t ∈ T} → V, IsPreTerminalMatching G T f) :
    ∃ S, IsMinimalHallDeficient G T S := by
  have : Fintype V := Fintype.ofFinite V
  classical
  let N : {t // t ∈ T} → Finset V :=
    fun t => Finset.univ.filter fun p => p ∉ T ∧ G.Adj p t.1
  have hnot_hall : ¬ ∀ s : Finset {t // t ∈ T}, s.card ≤ (s.biUnion N).card := by
    rw [Finset.all_card_le_biUnion_card_iff_exists_injective N]
    rintro ⟨f, hfinj, hfN⟩
    refine hno ⟨f, hfinj, fun t => ?_, fun t => (Finset.mem_filter.mp (hfN t)).right.right⟩
    have hmem := (Finset.mem_filter.mp (hfN t)).right
    exact ⟨hmem.left, t.1, t.2, hmem.right⟩
  push Not at hnot_hall
  obtain ⟨s, hs⟩ := hnot_hall
  have hS₀sub : s.image Subtype.val ⊆ T := fun x hx => by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx; exact u.2
  have hcoe : ((s.biUnion N : Finset V) : Set V) = preTerminals G T (s.image Subtype.val) := by
    ext p
    simp only [Finset.mem_coe, Finset.mem_biUnion, N, Finset.mem_filter, Finset.mem_univ,
      true_and, preTerminals, Set.mem_ofPred_eq, Finset.mem_image, Subtype.exists]
    exact ⟨fun ⟨u, hu, hus, hpT, hadj⟩ => ⟨hpT, u, ⟨u, hu, hus, rfl⟩, hadj⟩,
      fun ⟨hpT, u, ⟨_, hu, hus, rfl⟩, hadj⟩ => ⟨u, hu, hus, hpT, hadj⟩⟩
  have hS₀def : (preTerminals G T (s.image Subtype.val)).ncard < (s.image Subtype.val).card := by
    rw [Finset.card_image_of_injective s Subtype.val_injective, ← hcoe, Set.ncard_coe_finset]
    exact hs
  let D : Finset (Finset V) :=
    T.powerset.filter fun S => (preTerminals G T S).ncard < S.card
  have hDne : D.Nonempty :=
    ⟨s.image Subtype.val, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS₀sub, hS₀def⟩⟩
  obtain ⟨S, hSm, hSmin⟩ := Finset.exists_min_image D Finset.card hDne
  obtain ⟨hSpow, hSdef⟩ := Finset.mem_filter.mp hSm
  refine ⟨S, Finset.mem_powerset.mp hSpow, hSdef, fun S' hssub => ?_⟩
  by_contra hlt
  push Not at hlt
  have hS'_mem : S' ∈ D := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hssub.subset.trans (Finset.mem_powerset.mp hSpow)), hlt⟩
  have hle : S.card ≤ S'.card := hSmin S' hS'_mem
  have hlt_card : S'.card < S.card := Finset.card_lt_card hssub
  omega

/-! ### Lemma 5.6: Rounded parts are valid -/

/-- The rounded part `V_t` completed by `RoundAndRemove` (Algorithm 5) for a terminal `t ∈ S`:
`V_{tS} = {tS}` and `V_t = {t, e(t)}` for `t ∈ S \ {tS}`. -/
@[expose] def roundedPart [DecidableEq V] {G : Digraph V} {T S : Finset V} {tS : V}
    (e : {u // u ∈ S.erase tS} ≃ {p // p ∈ preTerminals G T S}) (t : V) : Finset V :=
  if h : t ∈ S.erase tS then {t, (e ⟨t, h⟩).1} else {t}

/-- Validity of the rounded parts produced by `RoundAndRemove` for a minimal Hall-deficient set
`S ⊆ T` (Lemma 5.6). -/
structure RoundedPartsValid [Fintype V] [DecidableEq V] (G : Digraph V) (T S : Finset V)
    (c w : V → ℕ) (partOfS : V → Finset V) : Prop where
  /-- Each terminal `t ∈ S` belongs to its own part. -/
  self_mem : ∀ t ∈ S, t ∈ partOfS t
  /-- Distinct terminals in `S` have disjoint parts. -/
  disjoint : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → Disjoint (partOfS t₁) (partOfS t₂)
  /-- The union of the rounded parts is precisely `S ∪ PT(G, S)`. -/
  cover : ∀ v : V, (∃ t ∈ S, v ∈ partOfS t) ↔ v ∈ (S : Set V) ∪ preTerminals G T S
  /-- Each rounded part `V_t` is connected to `t` in `G`. -/
  connected : ∀ t ∈ S, IsConnectedTo G (partOfS t : Set V) t
  /-- Each rounded part satisfies `∑_{v ∈ V_t \ T} w_v ≤ c_t + w_max - 1`. -/
  weight_le : ∀ t ∈ S, ∑ v ∈ (partOfS t).filter (· ∉ T), w v ≤ c t + maxWeight T w - 1

private theorem roundedPart_of_mem_erase [DecidableEq V] {G : Digraph V} {T S : Finset V} {tS t : V}
    (e : {u // u ∈ S.erase tS} ≃ {p // p ∈ preTerminals G T S}) (h : t ∈ S.erase tS) :
    roundedPart e t = {t, (e ⟨t, h⟩).1} := by
  simp only [roundedPart, dite_eq_left_of_eq_true (eq_true h)]

private theorem roundedPart_self [DecidableEq V] {G : Digraph V} {T S : Finset V} {tS : V}
    (e : {u // u ∈ S.erase tS} ≃ {p // p ∈ preTerminals G T S}) :
    roundedPart e tS = {tS} := by
  simp only [roundedPart, dite_eq_right_of_eq_false (eq_false (Finset.notMem_erase tS S))]

private theorem eq_of_not_mem_erase [DecidableEq V] {S : Finset V} {tS t : V}
    (ht : t ∈ S) (h : t ∉ S.erase tS) : t = tS := by
  by_contra hne
  exact h (Finset.mem_erase.mpr ⟨hne, ht⟩)

private theorem roundedPart_disjoint [DecidableEq V] {G : Digraph V} {T S : Finset V} {tS : V}
    (hSsub : S ⊆ T) (e : {u // u ∈ S.erase tS} ≃ {p // p ∈ preTerminals G T S})
    {t₁ t₂ : V} (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S) (hne : t₁ ≠ t₂) :
    Disjoint (roundedPart e t₁) (roundedPart e t₂) := by
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
  by_cases h1 : t₁ ∈ S.erase tS <;> by_cases h2 : t₂ ∈ S.erase tS
  · rw [roundedPart_of_mem_erase e h1, Finset.mem_insert, Finset.mem_singleton] at hx₁
    rw [roundedPart_of_mem_erase e h2, Finset.mem_insert, Finset.mem_singleton] at hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with hEq | hEq
    · exact hne hEq
    · exact (e ⟨t₂, h2⟩).2.left (hEq ▸ hSsub ht₁)
    · exact (e ⟨t₁, h1⟩).2.left (by rw [hEq]; exact hSsub ht₂)
    · exact hne (congrArg Subtype.val (e.injective (Subtype.ext hEq)))
  · rw [roundedPart_of_mem_erase e h1, Finset.mem_insert, Finset.mem_singleton] at hx₁
    have ht₂_eq := eq_of_not_mem_erase ht₂ h2
    rw [ht₂_eq, roundedPart_self, Finset.mem_singleton] at hx₂
    rcases hx₁ with rfl | rfl
    · exact hne (hx₂.trans ht₂_eq.symm)
    · exact (e ⟨t₁, h1⟩).2.left (by rw [hx₂, ← ht₂_eq]; exact hSsub ht₂)
  · have ht₁_eq := eq_of_not_mem_erase ht₁ h1
    rw [ht₁_eq, roundedPart_self, Finset.mem_singleton] at hx₁
    rw [roundedPart_of_mem_erase e h2, Finset.mem_insert, Finset.mem_singleton] at hx₂
    rcases hx₂ with hEq | hEq
    · exact hne (ht₁_eq.trans (hx₁.symm.trans hEq))
    · exact (e ⟨t₂, h2⟩).2.left (hEq ▸ hx₁.symm ▸ ht₁_eq ▸ hSsub ht₁)
  · exact hne ((eq_of_not_mem_erase ht₁ h1).trans (eq_of_not_mem_erase ht₂ h2).symm)

private theorem roundedPart_connected [DecidableEq V] {G : Digraph V} {T S : Finset V} {tS : V}
    (hSsub : S ⊆ T) (e : {u // u ∈ S.erase tS} ≃ {p // p ∈ preTerminals G T S})
    (he_adj : ∀ u, G.Adj (e u).1 u.1) {t : V} (ht : t ∈ S) :
    IsConnectedTo G (roundedPart e t : Set V) t := by
  intro u hu
  rw [Finset.mem_coe] at hu
  by_cases h : t ∈ S.erase tS
  · rw [roundedPart_of_mem_erase e h, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · refine ⟨[u], ⟨List.nodup_singleton u, rfl, rfl, List.isChain_singleton u⟩, ?_⟩
      intro x hx
      rw [List.mem_singleton] at hx
      rw [hx, Finset.mem_coe, roundedPart_of_mem_erase e h]
      exact Finset.mem_insert_self u _
    · have hne : (e ⟨t, h⟩).1 ≠ t := fun hEq =>
        (e ⟨t, h⟩).2.left (by rw [hEq]; exact hSsub ht)
      refine ⟨[(e ⟨t, h⟩).1, t], ⟨?_, rfl, rfl, List.isChain_pair.mpr (he_adj ⟨t, h⟩)⟩, ?_⟩
      · rw [List.nodup_cons, List.mem_singleton]
        exact ⟨hne, List.nodup_singleton t⟩
      · intro x hx
        rw [List.mem_cons, List.mem_singleton] at hx
        rw [Finset.mem_coe, roundedPart_of_mem_erase e h, Finset.mem_insert, Finset.mem_singleton]
        exact hx.symm
  · have ht_eq := eq_of_not_mem_erase ht h
    rw [ht_eq, roundedPart_self, Finset.mem_singleton] at hu
    rw [hu, ht_eq]
    refine ⟨[tS], ⟨List.nodup_singleton tS, rfl, rfl, List.isChain_singleton tS⟩, ?_⟩
    intro x hx
    rw [List.mem_singleton] at hx
    rw [hx, Finset.mem_coe, roundedPart_self]
    exact Finset.mem_singleton_self tS

private theorem roundedPart_weight_le [Fintype V] [DecidableEq V] {G : Digraph V} {T S : Finset V}
    {c w : V → ℕ} {tS : V} (hSsub : S ⊆ T) (hc : ∀ t ∈ S, 0 < c t)
    (e : {u // u ∈ S.erase tS} ≃ {p // p ∈ preTerminals G T S}) {t : V} (ht : t ∈ S) :
    ∑ v ∈ (roundedPart e t).filter (· ∉ T), w v ≤ c t + maxWeight T w - 1 := by
  have htT : t ∈ T := hSsub ht
  by_cases h : t ∈ S.erase tS
  · have hpT : (e ⟨t, h⟩).1 ∉ T := (e ⟨t, h⟩).2.left
    have hfilt : (roundedPart e t).filter (· ∉ T) = {(e ⟨t, h⟩).1} := by
      ext x
      rw [roundedPart_of_mem_erase e h, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hx, hxT⟩ => hx.elim (fun hEq => absurd (hEq ▸ htT) hxT) id,
        fun hEq => ⟨Or.inr hEq, hEq ▸ hpT⟩⟩
    rw [hfilt, Finset.sum_singleton]
    have hw_le : w (e ⟨t, h⟩).1 ≤ maxWeight T w :=
      Finset.le_sup (f := w) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpT⟩)
    have hct : 0 < c t := hc t ht
    omega
  · have ht_eq := eq_of_not_mem_erase ht h
    have hfilt : (roundedPart e t).filter (· ∉ T) = ∅ := by
      ext x
      rw [ht_eq, roundedPart_self, Finset.mem_filter, Finset.mem_singleton]
      simp only [Finset.notMem_empty, iff_false, not_and, not_not]
      exact fun hEq => hEq ▸ ht_eq ▸ htT
    rw [hfilt, Finset.sum_empty]
    exact Nat.zero_le _

/-- **Lemma 5.6** (explicit form for a chosen minimal Hall-deficient set `S`, terminal `tS ∈ S`,
and saturating matching `e` between `S \ {tS}` and `PT(G, S)`): the rounded parts `roundedPart e`
partition `S ∪ PT(G, S)`, are connected to their terminals, and satisfy the weighted bound. -/
theorem lemma_5_6_of_minimalHallDeficient [Fintype V] [DecidableEq V]
    (G : Digraph V) (T S : Finset V) (c w : V → ℕ) {tS : V}
    (hS : IsMinimalHallDeficient G T S) (hc : ∀ t ∈ S, 0 < c t)
    (e : {u // u ∈ S.erase tS} ≃ {p // p ∈ preTerminals G T S})
    (he_adj : ∀ u, G.Adj (e u).1 u.1) :
    RoundedPartsValid G T S c w (roundedPart e) := by
  refine ⟨?_, fun t₁ ht₁ t₂ ht₂ hne => roundedPart_disjoint hS.subset e ht₁ ht₂ hne, ?_,
    fun t ht => roundedPart_connected hS.subset e he_adj ht,
    fun t ht => roundedPart_weight_le hS.subset hc e ht⟩
  · intro t ht
    by_cases h : t ∈ S.erase tS
    · rw [roundedPart_of_mem_erase e h]; exact Finset.mem_insert_self t _
    · rw [eq_of_not_mem_erase ht h, roundedPart_self]; exact Finset.mem_singleton_self tS
  · intro v
    constructor
    · rintro ⟨t, ht, hv⟩
      by_cases h : t ∈ S.erase tS
      · rw [roundedPart_of_mem_erase e h, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Or.inl ht
        · exact Or.inr (e ⟨t, h⟩).2
      · have ht_eq := eq_of_not_mem_erase ht h
        rw [ht_eq, roundedPart_self, Finset.mem_singleton] at hv
        exact Or.inl (hv ▸ ht_eq ▸ ht)
    · rintro (hvS | hvPT)
      · refine ⟨v, hvS, ?_⟩
        by_cases h : v ∈ S.erase tS
        · rw [roundedPart_of_mem_erase e h]; exact Finset.mem_insert_self v _
        · rw [eq_of_not_mem_erase hvS h, roundedPart_self]; exact Finset.mem_singleton_self tS
      · let u := e.symm ⟨v, hvPT⟩
        refine ⟨u.1, Finset.mem_of_mem_erase u.2, ?_⟩
        rw [roundedPart_of_mem_erase e u.2, Finset.mem_insert, Finset.mem_singleton]
        exact Or.inr (congrArg Subtype.val (e.apply_symm_apply ⟨v, hvPT⟩)).symm

/-- **Lemma 5.6** (Section 5.2, Rounded parts are valid):
If every terminal has positive capacity and no matching from `PT(G, T)` to `T` saturates `T`,
then there exist an inclusion-minimal Hall-deficient set `S ⊆ T`, a terminal `tS ∈ S`, and a
saturating matching `e` between `S \ {tS}` and `PT(G, S)` whose rounded parts `roundedPart e`
are connected, partition `S ∪ PT(G, S)`, and satisfy the weighted capacity bound. -/
theorem lemma_5_6 [Fintype V] [DecidableEq V]
    (G : Digraph V) (T : Finset V) (c w : V → ℕ)
    (hc : ∀ t ∈ T, 0 < c t)
    (hno : ¬ ∃ f : {t // t ∈ T} → V, IsPreTerminalMatching G T f) :
    ∃ (S : Finset V) (tS : V)
      (e : {u // u ∈ S.erase tS} ≃ {p // p ∈ preTerminals G T S}),
      IsMinimalHallDeficient G T S ∧ tS ∈ S ∧ (∀ u, G.Adj (e u).1 u.1) ∧
        RoundedPartsValid G T S c w (roundedPart e) := by
  obtain ⟨S, hS⟩ := exists_minimalHallDeficient_of_no_matching hno
  have hSne : S.Nonempty := Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hS.deficient)
  obtain ⟨tS, htS⟩ := hSne
  obtain ⟨e, he_adj⟩ := (lemma_4_6 G T S hS).exists_matching tS htS
  exact ⟨S, tS, e, hS, htS, he_adj,
    lemma_5_6_of_minimalHallDeficient G T S c w hS (fun t ht => hc t (hS.subset ht)) e he_adj⟩

/-! ### Lemma 5.8: Preservation after rounding -/

/-- The restriction of a split-assignment `α` to `{y // y ∉ X}`. -/
@[expose] def restrictSplitAssignmentSet (α : V → V → ℕ) (X : Set V) :
    {y // y ∉ X} → {y // y ∉ X} → ℕ :=
  fun v t => α v.1 t.1

/-- Image of `(T \ S).subtype (· ∉ S ∪ PT(G, S))` under `Subtype.val` is `T \ S`. -/
private theorem subtype_sdiff_map_val [DecidableEq V] {G : Digraph V} {T S : Finset V}
    [DecidablePred (· ∉ ((S : Set V) ∪ preTerminals G T S))] :
    ((T \ S).subtype (· ∉ ((S : Set V) ∪ preTerminals G T S))).map
      ⟨Subtype.val, Subtype.val_injective⟩ = T \ S := by
  ext x
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_subtype,
    Finset.mem_sdiff, Subtype.exists]
  exact ⟨fun ⟨_, _, ⟨hxT, hxS⟩, hEq⟩ => hEq ▸ ⟨hxT, hxS⟩, fun ⟨hxT, hxS⟩ =>
    ⟨x, fun hxX => hxX.elim hxS (fun hPT => hPT.left hxT), ⟨hxT, hxS⟩, rfl⟩⟩

/-- In a minimal Hall-deficient set `S`, a non-terminal outside `S ∪ PT(G, S)` assigns all its
weight to terminals in `T \ S` (using Lemma 4.7). -/
private theorem lemma_5_8_row_sum [Fintype V] [DecidableEq V]
    {G : Digraph V} {T S : Finset V} {c w : V → ℕ} {α : V → V → ℕ}
    [DecidablePred (· ∉ ((S : Set V) ∪ preTerminals G T S))]
    (hα : IsSplitAssignmentWitness G T c w α) (hS : IsMinimalHallDeficient G T S)
    {v : {y // y ∉ ((S : Set V) ∪ preTerminals G T S)}}
    (hv : v ∉ (T \ S).subtype (· ∉ ((S : Set V) ∪ preTerminals G T S))) :
    ∑ u ∈ (T \ S).subtype (· ∉ ((S : Set V) ∪ preTerminals G T S)),
      restrictSplitAssignmentSet α ((S : Set V) ∪ preTerminals G T S) v u = w v.1 := by
  have hvT : v.1 ∉ T := fun h => hv (Finset.mem_subtype.mpr
    (Finset.mem_sdiff.mpr ⟨h, fun hS' => v.2 (Or.inl hS')⟩))
  have hvPT : v.1 ∉ preTerminals G T S := fun h => v.2 (Or.inr h)
  have hsum_map : ∑ u ∈ (T \ S).subtype (· ∉ ((S : Set V) ∪ preTerminals G T S)), α v.1 u.1 =
      ∑ u ∈ T \ S, α v.1 u := by
    calc
      ∑ u ∈ (T \ S).subtype (· ∉ ((S : Set V) ∪ preTerminals G T S)), α v.1 u.1
          = ∑ u ∈ ((T \ S).subtype (· ∉ ((S : Set V) ∪ preTerminals G T S))).map
              ⟨Subtype.val, Subtype.val_injective⟩, α v.1 u := by
            rw [Finset.sum_map]; rfl
      _ = ∑ u ∈ T \ S, α v.1 u := by rw [subtype_sdiff_map_val]
  dsimp only [restrictSplitAssignmentSet]
  rw [hsum_map, ← hα.isSplitAssignment v.1 hvT]
  refine Finset.sum_subset Finset.sdiff_subset fun s hsT hsNot => ?_
  have hsS : s ∈ S := by by_contra h; exact hsNot (Finset.mem_sdiff.mpr ⟨hsT, h⟩)
  by_contra hnz
  exact lemma_4_7 G T S hS hsS hvT hvPT (hα.isEssential v.1 hvT s hsT (Nat.pos_of_ne_zero hnz))

/-- **Lemma 5.8 (witness form)**: For a minimal Hall-deficient set `S ⊆ T`, restricting a
flow-essential split-assignment witness `α` to `G ∖ (S ∪ PT(G, S))` witnesses the Flow-Essential
Split-Assignment Condition on the remaining instance. -/
theorem lemma_5_8_witness [Fintype V] [DecidableEq V]
    (G : Digraph V) (T S : Finset V) (c w : V → ℕ) (α : V → V → ℕ)
    [DecidablePred (· ∉ ((S : Set V) ∪ preTerminals G T S))]
    (hα : IsSplitAssignmentWitness G T c w α) (hS : IsMinimalHallDeficient G T S) :
    IsSplitAssignmentWitness (deleteSet G ((S : Set V) ∪ preTerminals G T S))
      ((T \ S).subtype (· ∉ ((S : Set V) ∪ preTerminals G T S)))
      (fun x => c x.1) (fun x => w x.1)
      (restrictSplitAssignmentSet α ((S : Set V) ∪ preTerminals G T S)) := by
  let X : Set V := (S : Set V) ∪ preTerminals G T S
  let T' : Finset {y // y ∉ X} := (T \ S).subtype (· ∉ X)
  refine ⟨fun _ hv => lemma_5_8_row_sum hα hS hv, ?_, ?_⟩
  · intro v hv u hu hpos
    have hvT : v.1 ∉ T := fun h => hv (Finset.mem_subtype.mpr
      (Finset.mem_sdiff.mpr ⟨h, fun hS' => v.2 (Or.inl hS')⟩))
    have huT : u.1 ∈ T := (Finset.mem_sdiff.mp (Finset.mem_subtype.mp hu)).left
    exact lemma_5_7 G T S hS (hα.isEssential v.1 hvT u.1 huT hpos)
  · intro u hu
    have huT : u.1 ∈ T := (Finset.mem_sdiff.mp (Finset.mem_subtype.mp hu)).left
    let A := (Finset.univ : Finset {y // y ∉ X}).filter (· ∉ T')
    have hA_sub : A.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ Finset.univ.filter (· ∉ T) := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      have haT : a.1 ∉ T := fun h => (Finset.mem_filter.mp ha).right
        (Finset.mem_subtype.mpr (Finset.mem_sdiff.mpr ⟨h, fun hS' => a.2 (Or.inl hS')⟩))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, haT⟩
    dsimp only [restrictSplitAssignmentSet]
    calc
      ∑ v ∈ A, α v.1 u.1 = ∑ v ∈ A.map ⟨Subtype.val, Subtype.val_injective⟩, α v u.1 := by
        rw [Finset.sum_map]; rfl
      _ ≤ ∑ v ∈ Finset.univ.filter (· ∉ T), α v u.1 := Finset.sum_le_sum_of_subset hA_sub
      _ ≤ c u.1 := hα.sum_le u.1 huT

/-- **Lemma 5.8** (Section 5.2, Preservation after rounding):
If `(G, T, c, w)` satisfies the Flow-Essential Split-Assignment Condition and `S ⊆ T` is
inclusion-minimal subject to `|S| > |PT(G, S)|`, then removing `S ∪ PT(G, S)` from `G` and `S`
from `T` preserves the Flow-Essential Split-Assignment Condition. -/
theorem lemma_5_8 [Fintype V] [DecidableEq V]
    (G : Digraph V) (T S : Finset V) (c w : V → ℕ)
    [DecidablePred (· ∉ ((S : Set V) ∪ preTerminals G T S))]
    (hcond : SatisfiesSplitAssignmentCondition G T c w) (hS : IsMinimalHallDeficient G T S) :
    SatisfiesSplitAssignmentCondition (deleteSet G ((S : Set V) ∪ preTerminals G T S))
      ((T \ S).subtype (· ∉ ((S : Set V) ∪ preTerminals G T S)))
      (fun x => c x.1) (fun x => w x.1) := by
  obtain ⟨α, hα⟩ := hcond
  exact ⟨restrictSplitAssignmentSet α ((S : Set V) ∪ preTerminals G T S),
    lemma_5_8_witness G T S c w α hα hS⟩

/-! ### Extending a weighted partition across `RoundAndRemove` -/

/-- Combining a partition `part'` of `G ∖ (S ∪ PT(G, S))` with the rounded parts on `S ∪ PT(G, S)`
determined by the saturating matching `e : S \ {tS} ≃ PT(G, S)`. -/
@[expose] noncomputable def extendRoundedPartition [DecidableEq V] {G : Digraph V}
    {T S : Finset V} {tS : V} (e : {u // u ∈ S.erase tS} ≃ {p // p ∈ preTerminals G T S})
    (part' : {y // y ∉ ((S : Set V) ∪ preTerminals G T S)} →
      {y // y ∉ ((S : Set V) ∪ preTerminals G T S)}) (v : V) : V :=
  letI := Classical.dec (v ∈ preTerminals G T S)
  if hvS : v ∈ S then v
  else if hvPT : v ∈ preTerminals G T S then (e.symm ⟨v, hvPT⟩).1
  else (part' ⟨v, fun h => h.elim hvS hvPT⟩).1

private theorem extendRoundedPartition_of_mem_S [DecidableEq V] {G : Digraph V}
    {T S : Finset V} {tS : V} (e : {u // u ∈ S.erase tS} ≃ {p // p ∈ preTerminals G T S})
    (part' : {y // y ∉ ((S : Set V) ∪ preTerminals G T S)} →
      {y // y ∉ ((S : Set V) ∪ preTerminals G T S)}) {v : V} (hvS : v ∈ S) :
    extendRoundedPartition e part' v = v := by
  simp only [extendRoundedPartition, dite_eq_left_of_eq_true (eq_true hvS)]

private theorem extendRoundedPartition_of_mem_PT [DecidableEq V] {G : Digraph V}
    {T S : Finset V} {tS : V} (hSsub : S ⊆ T)
    (e : {u // u ∈ S.erase tS} ≃ {p // p ∈ preTerminals G T S})
    (part' : {y // y ∉ ((S : Set V) ∪ preTerminals G T S)} →
      {y // y ∉ ((S : Set V) ∪ preTerminals G T S)}) {v : V} (hvPT : v ∈ preTerminals G T S) :
    extendRoundedPartition e part' v = (e.symm ⟨v, hvPT⟩).1 := by
  have hvS : v ∉ S := fun h => hvPT.left (hSsub h)
  simp only [extendRoundedPartition, dite_eq_right_of_eq_false (eq_false hvS),
    dite_eq_left_of_eq_true (eq_true hvPT)]

private theorem extendRoundedPartition_of_not_mem [DecidableEq V] {G : Digraph V}
    {T S : Finset V} {tS : V} (e : {u // u ∈ S.erase tS} ≃ {p // p ∈ preTerminals G T S})
    (part' : {y // y ∉ ((S : Set V) ∪ preTerminals G T S)} →
      {y // y ∉ ((S : Set V) ∪ preTerminals G T S)})
    {v : V} (hvX : v ∉ ((S : Set V) ∪ preTerminals G T S)) :
    extendRoundedPartition e part' v = (part' ⟨v, hvX⟩).1 := by
  have hvS : v ∉ S := fun h => hvX (Or.inl h)
  have hvPT : v ∉ preTerminals G T S := fun h => hvX (Or.inr h)
  simp only [extendRoundedPartition, dite_eq_right_of_eq_false (eq_false hvS),
    dite_eq_right_of_eq_false (eq_false hvPT)]

private theorem partOf_extendRoundedPartition_of_mem_S [Fintype V] [DecidableEq V]
    {G : Digraph V} {T S : Finset V} {tS : V}
    [DecidablePred (· ∉ ((S : Set V) ∪ preTerminals G T S))]
    (hSsub : S ⊆ T) (e : {u // u ∈ S.erase tS} ≃ {p // p ∈ preTerminals G T S})
    {part' : {y // y ∉ ((S : Set V) ∪ preTerminals G T S)} →
      {y // y ∉ ((S : Set V) ∪ preTerminals G T S)}}
    (hconn' : IsConnectedPartition (deleteSet G ((S : Set V) ∪ preTerminals G T S))
      ((T \ S).subtype (· ∉ ((S : Set V) ∪ preTerminals G T S))) part')
    {u : V} (huS : u ∈ S) :
    partOf (extendRoundedPartition e part') u = roundedPart e u := by
  ext v
  simp only [partOf, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hvS : v ∈ S
  · rw [extendRoundedPartition_of_mem_S e part' hvS]
    by_cases h : u ∈ S.erase tS
    · rw [roundedPart_of_mem_erase e h, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨Or.inl, fun hvu => hvu.elim id (fun hEq => absurd (hEq ▸ hSsub hvS) (e ⟨u, h⟩).2.left)⟩
    · rw [eq_of_not_mem_erase huS h, roundedPart_self, Finset.mem_singleton]
  · by_cases hvPT : v ∈ preTerminals G T S
    · rw [extendRoundedPartition_of_mem_PT hSsub e part' hvPT]
      by_cases h : u ∈ S.erase tS
      · rw [roundedPart_of_mem_erase e h, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hEq
          have hsub : e.symm ⟨v, hvPT⟩ = ⟨u, h⟩ := Subtype.ext hEq
          exact Or.inr (congrArg Subtype.val (e.symm_apply_eq.mp hsub))
        · rintro (rfl | hEq)
          · exact absurd (hSsub huS) hvPT.left
          · have hsub : (⟨v, hvPT⟩ : {p // p ∈ preTerminals G T S}) = e ⟨u, h⟩ := Subtype.ext hEq
            exact congrArg Subtype.val (e.symm_apply_eq.mpr hsub)
      · have hu_eq := eq_of_not_mem_erase huS h
        rw [hu_eq, roundedPart_self, Finset.mem_singleton]
        exact ⟨fun hEq => absurd hEq (Finset.mem_erase.mp (e.symm ⟨v, hvPT⟩).2).left,
          fun hEq => absurd (hEq ▸ hSsub (hu_eq ▸ huS)) hvPT.left⟩
    · have hvX : v ∉ ((S : Set V) ∪ preTerminals G T S) := fun h => h.elim hvS hvPT
      rw [extendRoundedPartition_of_not_mem e part' hvX]
      have hmem' := Finset.mem_sdiff.mp (Finset.mem_subtype.mp (hconn'.mem ⟨v, hvX⟩))
      refine ⟨fun hEq => absurd (hEq ▸ huS) hmem'.right, fun hv_rp => ?_⟩
      by_cases h : u ∈ S.erase tS
      · rw [roundedPart_of_mem_erase e h, Finset.mem_insert, Finset.mem_singleton] at hv_rp
        exact hv_rp.elim (fun hEq => absurd (hEq ▸ huS) hvS)
          (fun hEq => absurd (hEq ▸ (e ⟨u, h⟩).2) hvPT)
      · have hu_eq := eq_of_not_mem_erase huS h
        rw [hu_eq, roundedPart_self, Finset.mem_singleton] at hv_rp
        exact absurd (hv_rp ▸ hu_eq ▸ huS) hvS

/-- Connectivity of parts for `u ∈ T \ S` in `extendRoundedPartition`. -/
private theorem isConnectedTo_extendRoundedPartition_outside [DecidableEq V]
    {G : Digraph V} {T S : Finset V} {tS : V}
    [DecidablePred (· ∉ ((S : Set V) ∪ preTerminals G T S))]
    (hSsub : S ⊆ T) (e : {u // u ∈ S.erase tS} ≃ {p // p ∈ preTerminals G T S})
    {part' : {y // y ∉ ((S : Set V) ∪ preTerminals G T S)} →
      {y // y ∉ ((S : Set V) ∪ preTerminals G T S)}}
    (hconn' : IsConnectedPartition (deleteSet G ((S : Set V) ∪ preTerminals G T S))
      ((T \ S).subtype (· ∉ ((S : Set V) ∪ preTerminals G T S))) part')
    {u : V} (hu : u ∈ T) (huS : u ∉ S) :
    IsConnectedTo G {v | extendRoundedPartition e part' v = u} u := by
  have huX : u ∉ ((S : Set V) ∪ preTerminals G T S) := fun h => h.elim huS (fun hPT => hPT.left hu)
  intro v hv
  simp only [Set.mem_ofPred_eq] at hv
  have hvX : v ∉ ((S : Set V) ∪ preTerminals G T S) := by
    rintro (hvS | hvPT)
    · rw [extendRoundedPartition_of_mem_S e part' hvS] at hv; exact huS (hv ▸ hvS)
    · rw [extendRoundedPartition_of_mem_PT hSsub e part' hvPT] at hv
      exact huS (hv ▸ Finset.mem_of_mem_erase (e.symm ⟨v, hvPT⟩).2)
  rw [extendRoundedPartition_of_not_mem e part' hvX] at hv
  obtain ⟨q, hq_dip, hq_in⟩ := hconn'.connected ⟨u, huX⟩
    (Finset.mem_subtype.mpr (Finset.mem_sdiff.mpr ⟨hu, huS⟩)) ⟨v, hvX⟩ (Subtype.ext hv)
  refine ⟨q.map Subtype.val, ⟨hq_dip.left.map Subtype.val_injective,
    by rw [List.head?_map, hq_dip.right.left]; rfl,
    by rw [List.getLast?_map, hq_dip.right.right.left]; rfl,
    by rw [List.isChain_map]; exact hq_dip.right.right.right⟩, ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  rw [Set.mem_ofPred_eq, extendRoundedPartition_of_not_mem e part' x.2]
  exact congrArg Subtype.val (hq_in x hx)

/-- Weight bound of parts for `u ∈ T \ S` in `extendRoundedPartition`. -/
private theorem partWeight_extendRoundedPartition_outside [Fintype V] [DecidableEq V]
    {G : Digraph V} {T S : Finset V} {c w : V → ℕ} {tS : V}
    [DecidablePred (· ∉ ((S : Set V) ∪ preTerminals G T S))]
    (hSsub : S ⊆ T) (e : {u // u ∈ S.erase tS} ≃ {p // p ∈ preTerminals G T S})
    {part' : {y // y ∉ ((S : Set V) ∪ preTerminals G T S)} →
      {y // y ∉ ((S : Set V) ∪ preTerminals G T S)}}
    (hpart' : IsWeightedGLPartition (deleteSet G ((S : Set V) ∪ preTerminals G T S))
      ((T \ S).subtype (· ∉ ((S : Set V) ∪ preTerminals G T S)))
      (fun x => c x.1) (fun x => w x.1) part')
    {u : V} (hu : u ∈ T) (huS : u ∉ S) :
    partWeight T w (extendRoundedPartition e part') u ≤ c u + maxWeight T w - 1 := by
  let X : Set V := (S : Set V) ∪ preTerminals G T S
  let T' : Finset {y // y ∉ X} := (T \ S).subtype (· ∉ X)
  have huX : u ∉ X := fun h => h.elim huS (fun hPT => hPT.left hu)
  have hmax_le : maxWeight T' (fun x => w x.1) ≤ maxWeight T w := by
    unfold maxWeight
    refine Finset.sup_le fun x hx => ?_
    have hxT : x.1 ∉ T := fun h => (Finset.mem_filter.mp hx).right
      (Finset.mem_subtype.mpr (Finset.mem_sdiff.mpr ⟨h, fun hS' => x.2 (Or.inl hS')⟩))
    exact Finset.le_sup (f := w) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxT⟩)
  have hmap : ((partOf part' ⟨u, huX⟩).filter (· ∉ T')).map
      ⟨Subtype.val, Subtype.val_injective⟩ =
      (partOf (extendRoundedPartition e part') u).filter (· ∉ T) := by
    ext v
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, partOf, Finset.mem_filter,
      Finset.mem_univ, true_and, T', Finset.mem_subtype, Finset.mem_sdiff, Subtype.exists]
    constructor
    · rintro ⟨a, haX, ⟨hpa, haT⟩, rfl⟩
      refine ⟨by rw [extendRoundedPartition_of_not_mem e part' haX]; exact congrArg Subtype.val hpa,
        fun hvT => haT ⟨hvT, fun h => haX (Or.inl h)⟩⟩
    · rintro ⟨hpv, hvT⟩
      have hvX : v ∉ X := by
        rintro (hvS | hvPT)
        · exact hvT (hSsub hvS)
        · rw [extendRoundedPartition_of_mem_PT hSsub e part' hvPT] at hpv
          exact huS (hpv ▸ Finset.mem_of_mem_erase (e.symm ⟨v, hvPT⟩).2)
      rw [extendRoundedPartition_of_not_mem e part' hvX] at hpv
      exact ⟨v, hvX, ⟨Subtype.ext hpv, fun ⟨h, _⟩ => hvT h⟩, rfl⟩
  have hpw : partWeight T w (extendRoundedPartition e part') u =
      partWeight T' (fun x => w x.1) part' ⟨u, huX⟩ := by
    unfold partWeight; rw [← hmap, Finset.sum_map]; rfl
  have hbound := hpart'.right ⟨u, huX⟩ (Finset.mem_subtype.mpr (Finset.mem_sdiff.mpr ⟨hu, huS⟩))
  rw [hpw]
  exact le_trans hbound (Nat.sub_le_sub_right (Nat.add_le_add_left hmax_le (c u)) 1)

/-- Combining a valid weighted partition of `G ∖ (S ∪ PT(G, S))` with the rounded parts from
`RoundAndRemove` yields a valid weighted partition of `(G, T, c, w)`. -/
theorem lemma_5_8_partition [Fintype V] [DecidableEq V]
    (G : Digraph V) (T S : Finset V) (c w : V → ℕ) {tS : V}
    [DecidablePred (· ∉ ((S : Set V) ∪ preTerminals G T S))]
    (hS : IsMinimalHallDeficient G T S) (hc : ∀ t ∈ S, 0 < c t)
    (e : {u // u ∈ S.erase tS} ≃ {p // p ∈ preTerminals G T S})
    (he_adj : ∀ u, G.Adj (e u).1 u.1)
    {part' : {y // y ∉ ((S : Set V) ∪ preTerminals G T S)} →
      {y // y ∉ ((S : Set V) ∪ preTerminals G T S)}}
    (hpart' : IsWeightedGLPartition (deleteSet G ((S : Set V) ∪ preTerminals G T S))
      ((T \ S).subtype (· ∉ ((S : Set V) ∪ preTerminals G T S)))
      (fun x => c x.1) (fun x => w x.1) part') :
    IsWeightedGLPartition G T c w (extendRoundedPartition e part') := by
  have hvalid := lemma_5_6_of_minimalHallDeficient G T S c w hS hc e he_adj
  have hconn' := hpart'.left
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro v
    by_cases hvS : v ∈ S
    · rw [extendRoundedPartition_of_mem_S e part' hvS]; exact hS.subset hvS
    · by_cases hvPT : v ∈ preTerminals G T S
      · rw [extendRoundedPartition_of_mem_PT hS.subset e part' hvPT]
        exact hS.subset (Finset.mem_of_mem_erase (e.symm ⟨v, hvPT⟩).2)
      · have hvX : v ∉ ((S : Set V) ∪ preTerminals G T S) := fun h => h.elim hvS hvPT
        rw [extendRoundedPartition_of_not_mem e part' hvX]
        exact (Finset.mem_sdiff.mp (Finset.mem_subtype.mp (hconn'.mem ⟨v, hvX⟩))).left
  · intro u hu
    by_cases huS : u ∈ S
    · exact extendRoundedPartition_of_mem_S e part' huS
    · have huX : u ∉ ((S : Set V) ∪ preTerminals G T S) :=
        fun h => h.elim huS (fun hPT => hPT.left hu)
      rw [extendRoundedPartition_of_not_mem e part' huX]
      exact congrArg Subtype.val
        (hconn'.self ⟨u, huX⟩ (Finset.mem_subtype.mpr (Finset.mem_sdiff.mpr ⟨hu, huS⟩)))
  · intro u hu
    by_cases huS : u ∈ S
    · have hset : {v | extendRoundedPartition e part' v = u} = (roundedPart e u : Set V) := by
        ext v
        have hmem := Finset.ext_iff.mp
          (partOf_extendRoundedPartition_of_mem_S hS.subset e hconn' huS) v
        simpa only [partOf, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
          Finset.mem_coe] using hmem
      rw [hset]
      exact hvalid.connected u huS
    · exact isConnectedTo_extendRoundedPartition_outside hS.subset e hconn' hu huS
  · intro u hu
    by_cases huS : u ∈ S
    · unfold partWeight
      rw [partOf_extendRoundedPartition_of_mem_S hS.subset e hconn' huS]
      exact hvalid.weight_le u huS
    · exact partWeight_extendRoundedPartition_outside hS.subset e hpart' hu huS

end Papers.arxiv_2608_30945

end
