/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Cuts.Menger
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-!
# Union, intersection, and the tightest minimum cut (Section 2.1)

Formalizes Definitions 2.5 and 2.8, Lemma 2.6, Corollary 2.7, and Lemma 2.9 of Section 2.1 of the
paper:

* `Cut.union`, `Cut.inter`: union `C₁ ∪ C₂` and intersection `C₁ ∩ C₂` of cuts (Definition 2.5).
* `lemma_2_6`: union and intersection preserve separation and satisfy the modular size identity
  `|C₁| + |C₂| = |C₁ ∪ C₂| + |C₁ ∩ C₂|`.
* `corollary_2_7`: minimum cuts separating `v` from `T` are closed under intersection and union.
* `tightestMinCut`: the tightest minimum cut separating `v` from `T` (Definition 2.8), proved to
  be the intersection of all minimum cuts and itself a minimum cut (`tightestMinCut_isMinCut`).
* `lemma_2_9`: containment relations `L(C) ⊆ L(C')` and `R(C') ⊆ R(C)` and their three numbered
  consequences.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

variable {V : Type*}

/-! ### Definition 2.5: Union and intersection of cuts -/

/-- The union `C₁ ∪ C₂` of two cuts (Definition 2.5): left side `L(C₁) ∪ L(C₂)`, right side
`R(C₁) ∩ R(C₂)`, and separator all remaining vertices. -/
@[expose] def Cut.union [Fintype V] [DecidableEq V] (C₁ C₂ : Cut V) : Cut V where
  L := C₁.L ∪ C₂.L
  S := Finset.univ \ ((C₁.L ∪ C₂.L) ∪ (C₁.R ∩ C₂.R))
  R := C₁.R ∩ C₂.R

/-- The intersection `C₁ ∩ C₂` of two cuts (Definition 2.5): left side `L(C₁) ∩ L(C₂)`, right side
`R(C₁) ∪ R(C₂)`, and separator all remaining vertices. -/
@[expose] def Cut.inter [Fintype V] [DecidableEq V] (C₁ C₂ : Cut V) : Cut V where
  L := C₁.L ∩ C₂.L
  S := Finset.univ \ ((C₁.L ∩ C₂.L) ∪ (C₁.R ∪ C₂.R))
  R := C₁.R ∪ C₂.R

/-- The conclusion of Lemma 2.6: for two cuts separating `v` from `T`, their union and
intersection both separate `v` from `T`, and their sizes satisfy the modular equation
`|C₁| + |C₂| = |C₁ ∪ C₂| + |C₁ ∩ C₂|`. -/
structure CutUnionInterSpec [Fintype V] [DecidableEq V] (G : Digraph V) (T : Finset V) (v : V)
    (C₁ C₂ : Cut V) : Prop where
  /-- `C₁ ∪ C₂` separates `v` from `T`. -/
  union_separates : (C₁.union C₂).Separates G T v
  /-- `C₁ ∩ C₂` separates `v` from `T`. -/
  inter_separates : (C₁.inter C₂).Separates G T v
  /-- Modularity: `|C₁| + |C₂| = |C₁ ∪ C₂| + |C₁ ∩ C₂|`. -/
  size_eq : C₁.size + C₂.size = (C₁.union C₂).size + (C₁.inter C₂).size

/-- `C₁ ∪ C₂` separates `v` from `T` whenever `C₁` and `C₂` do. -/
theorem Cut.Separates.union [Fintype V] [DecidableEq V] {G : Digraph V} {T : Finset V} {v : V}
    {C₁ C₂ : Cut V} (h₁ : C₁.Separates G T v) (h₂ : C₂.Separates G T v) :
    (C₁.union C₂).Separates G T v := by
  have hdisj_LR : Disjoint (C₁.L ∪ C₂.L) (C₁.R ∩ C₂.R) := by
    refine Finset.disjoint_left.mpr fun x hxL hxR => ?_
    rw [Finset.mem_inter] at hxR
    rw [Finset.mem_union] at hxL
    rcases hxL with hxL₁ | hxL₂
    · exact Finset.disjoint_left.mp h₁.disjoint_LR hxL₁ hxR.left
    · exact Finset.disjoint_left.mp h₂.disjoint_LR hxL₂ hxR.right
  refine ⟨?_, hdisj_LR, ?_, ?_, Finset.mem_inter.mpr ⟨h₁.mem_R, h₂.mem_R⟩, ?_, ?_⟩
  · exact Finset.disjoint_right.mpr fun _ hxS hxL =>
      (Finset.mem_sdiff.mp hxS).right (Finset.mem_union_left _ hxL)
  · exact Finset.disjoint_left.mpr fun _ hxS hxR =>
      (Finset.mem_sdiff.mp hxS).right (Finset.mem_union_right _ hxR)
  · intro x
    by_cases hxL : x ∈ C₁.L ∪ C₂.L
    · exact Or.inl hxL
    · by_cases hxR : x ∈ C₁.R ∩ C₂.R
      · exact Or.inr (Or.inr hxR)
      · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
          by simp only [Finset.mem_union, hxL, hxR, or_self, not_false_eq_true]⟩))
  · exact Finset.disjoint_left.mpr fun t htT htR =>
      Finset.disjoint_left.mp h₁.disjoint_T_R htT (Finset.mem_inter.mp htR).left
  · intro x hxR y hyL hxy
    rw [Cut.union, Finset.mem_inter] at hxR
    rw [Cut.union, Finset.mem_union] at hyL
    rcases hyL with hyL₁ | hyL₂
    · exact h₁.no_edge x hxR.left y hyL₁ hxy
    · exact h₂.no_edge x hxR.right y hyL₂ hxy

/-- `C₁ ∩ C₂` separates `v` from `T` whenever `C₁` and `C₂` do. -/
theorem Cut.Separates.inter [Fintype V] [DecidableEq V] {G : Digraph V} {T : Finset V} {v : V}
    {C₁ C₂ : Cut V} (h₁ : C₁.Separates G T v) (h₂ : C₂.Separates G T v) :
    (C₁.inter C₂).Separates G T v := by
  have hdisj_LR : Disjoint (C₁.L ∩ C₂.L) (C₁.R ∪ C₂.R) := by
    refine Finset.disjoint_left.mpr fun x hxL hxR => ?_
    rw [Finset.mem_inter] at hxL
    rw [Finset.mem_union] at hxR
    rcases hxR with hxR₁ | hxR₂
    · exact Finset.disjoint_left.mp h₁.disjoint_LR hxL.left hxR₁
    · exact Finset.disjoint_left.mp h₂.disjoint_LR hxL.right hxR₂
  refine ⟨?_, hdisj_LR, ?_, ?_, Finset.mem_union_left _ h₁.mem_R, ?_, ?_⟩
  · exact Finset.disjoint_right.mpr fun _ hxS hxL =>
      (Finset.mem_sdiff.mp hxS).right (Finset.mem_union_left _ hxL)
  · exact Finset.disjoint_left.mpr fun _ hxS hxR =>
      (Finset.mem_sdiff.mp hxS).right (Finset.mem_union_right _ hxR)
  · intro x
    by_cases hxL : x ∈ C₁.L ∩ C₂.L
    · exact Or.inl hxL
    · by_cases hxR : x ∈ C₁.R ∪ C₂.R
      · exact Or.inr (Or.inr hxR)
      · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
          by simp only [Finset.mem_union, hxL, hxR, or_self, not_false_eq_true]⟩))
  · exact Finset.disjoint_left.mpr fun t htT htR => by
      rw [Cut.inter, Finset.mem_union] at htR
      rcases htR with htR₁ | htR₂
      · exact Finset.disjoint_left.mp h₁.disjoint_T_R htT htR₁
      · exact Finset.disjoint_left.mp h₂.disjoint_T_R htT htR₂
  · intro x hxR y hyL hxy
    rw [Cut.inter, Finset.mem_union] at hxR
    rw [Cut.inter, Finset.mem_inter] at hyL
    rcases hxR with hxR₁ | hxR₂
    · exact h₁.no_edge x hxR₁ y hyL.left hxy
    · exact h₂.no_edge x hxR₂ y hyL.right hxy

/-- Pointwise vertex contribution when `x ∈ S(C₁)` (middle row of Table 1). -/
private theorem indicator_add_indicator_of_mem_S [Fintype V] [DecidableEq V] {G : Digraph V}
    {T : Finset V} {v : V} {C₁ C₂ : Cut V} (h₁ : C₁.Separates G T v) (h₂ : C₂.Separates G T v)
    {x : V} (h1S : x ∈ C₁.S) :
    (if x ∈ C₁.S then (1 : ℕ) else 0) + (if x ∈ C₂.S then 1 else 0) =
      (if x ∈ (C₁.union C₂).S then 1 else 0) + (if x ∈ (C₁.inter C₂).S then 1 else 0) := by
  have hU : x ∈ (C₁.union C₂).S ↔ (x ∉ C₁.L ∧ x ∉ C₂.L) ∧ ¬(x ∈ C₁.R ∧ x ∈ C₂.R) := by
    simp only [Cut.union, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_inter, not_or]
  have hI : x ∈ (C₁.inter C₂).S ↔ ¬(x ∈ C₁.L ∧ x ∈ C₂.L) ∧ (x ∉ C₁.R ∧ x ∉ C₂.R) := by
    simp only [Cut.inter, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_inter, not_or]
  obtain ⟨h1nL, h1nR⟩ := h₁.mem_S_iff.mp h1S
  rcases h₂.cover x with h2L | h2S | h2R
  · obtain ⟨h2nS, h2nR⟩ := h₂.mem_L_iff.mp h2L
    simp only [h1S, h2nS, hU, hI, h1nL, h1nR, h2L, h2nR, not_true_eq_false, not_false_eq_true,
      and_false, false_and, and_self, ↓reduceIte]
  · obtain ⟨h2nL, h2nR⟩ := h₂.mem_S_iff.mp h2S
    simp only [h1S, h2S, hU, hI, h1nL, h1nR, h2nL, h2nR, not_false_eq_true, and_self, ↓reduceIte]
  · obtain ⟨h2nL, h2nS⟩ := h₂.mem_R_iff.mp h2R
    simp only [h1S, h2nS, hU, hI, h1nL, h1nR, h2nL, h2R, not_true_eq_false, not_false_eq_true,
      and_false, false_and, and_self, ↓reduceIte]

/-- Pointwise vertex contribution to `|C₁| + |C₂| = |C₁ ∪ C₂| + |C₁ ∩ C₂|` (Table 1). -/
private theorem indicator_add_indicator_eq [Fintype V] [DecidableEq V] {G : Digraph V}
    {T : Finset V} {v : V} {C₁ C₂ : Cut V} (h₁ : C₁.Separates G T v) (h₂ : C₂.Separates G T v)
    (x : V) :
    (if x ∈ C₁.S then (1 : ℕ) else 0) + (if x ∈ C₂.S then 1 else 0) =
      (if x ∈ (C₁.union C₂).S then 1 else 0) + (if x ∈ (C₁.inter C₂).S then 1 else 0) := by
  have hU : x ∈ (C₁.union C₂).S ↔ (x ∉ C₁.L ∧ x ∉ C₂.L) ∧ ¬(x ∈ C₁.R ∧ x ∈ C₂.R) := by
    simp only [Cut.union, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_inter, not_or]
  have hI : x ∈ (C₁.inter C₂).S ↔ ¬(x ∈ C₁.L ∧ x ∈ C₂.L) ∧ (x ∉ C₁.R ∧ x ∉ C₂.R) := by
    simp only [Cut.inter, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_inter, not_or]
  rcases h₁.cover x with h1L | h1S | h1R
  · obtain ⟨h1nS, h1nR⟩ := h₁.mem_L_iff.mp h1L
    rcases h₂.cover x with h2L | h2S | h2R
    · have h2nS := (h₂.mem_L_iff.mp h2L).left
      simp only [h1nS, h2nS, hU, hI, h1L, h2L, not_true_eq_false, false_and, and_true, ↓reduceIte]
    · obtain ⟨h2nL, h2nR⟩ := h₂.mem_S_iff.mp h2S
      simp only [h1nS, h2S, hU, hI, h1L, h1nR, h2nL, h2nR, not_true_eq_false, not_false_eq_true,
        and_false, false_and, and_self, ↓reduceIte]
    · have h2nS := (h₂.mem_R_iff.mp h2R).right
      simp only [h1nS, h2nS, hU, hI, h1L, h2R, not_true_eq_false, false_and, and_false, ↓reduceIte]
  · exact indicator_add_indicator_of_mem_S h₁ h₂ h1S
  · obtain ⟨h1nL, h1nS⟩ := h₁.mem_R_iff.mp h1R
    rcases h₂.cover x with h2L | h2S | h2R
    · have h2nS := (h₂.mem_L_iff.mp h2L).left
      simp only [h1nS, h2nS, hU, hI, h1R, h2L, not_true_eq_false, and_false, false_and, ↓reduceIte]
    · obtain ⟨h2nL, h2nR⟩ := h₂.mem_S_iff.mp h2S
      simp only [h1nS, h2S, hU, hI, h1nL, h1R, h2nL, h2nR, not_true_eq_false, not_false_eq_true,
        and_false, false_and, and_self, ↓reduceIte]
    · have h2nS := (h₂.mem_R_iff.mp h2R).right
      simp only [h1nS, h2nS, hU, hI, h1R, h2R, not_true_eq_false, and_true, and_false, ↓reduceIte]

/-- The cardinality of a finite set equals the sum of its indicator function over `V`. -/
private theorem card_eq_sum_indicator [Fintype V] [DecidableEq V] (A : Finset V) :
    A.card = ∑ x : V, if x ∈ A then (1 : ℕ) else 0 := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_eq_sum_ones]

/-- Modular size equation for cuts: `|C₁| + |C₂| = |C₁ ∪ C₂| + |C₁ ∩ C₂|`. -/
theorem Cut.Separates.size_add_size_eq [Fintype V] [DecidableEq V] {G : Digraph V} {T : Finset V}
    {v : V} {C₁ C₂ : Cut V} (h₁ : C₁.Separates G T v) (h₂ : C₂.Separates G T v) :
    C₁.size + C₂.size = (C₁.union C₂).size + (C₁.inter C₂).size := by
  simp only [Cut.size, card_eq_sum_indicator, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => indicator_add_indicator_eq h₁ h₂ x

/-- **Lemma 2.6** (Section 2.1): if `C₁` and `C₂` are cuts separating `v` from `T`, then both
`C₁ ∪ C₂` and `C₁ ∩ C₂` are cuts separating `v` from `T`, and
`|C₁| + |C₂| = |C₁ ∪ C₂| + |C₁ ∩ C₂|`. -/
theorem lemma_2_6 [Fintype V] [DecidableEq V] {G : Digraph V} {T : Finset V} {v : V}
    {C₁ C₂ : Cut V} (h₁ : C₁.Separates G T v) (h₂ : C₂.Separates G T v) :
    CutUnionInterSpec G T v C₁ C₂ :=
  ⟨h₁.union h₂, h₁.inter h₂, h₁.size_add_size_eq h₂⟩

/-- **Corollary 2.7** (Section 2.1): if `C₁` and `C₂` are minimum cuts separating `v` from `T`,
then both `C₁ ∩ C₂` and `C₁ ∪ C₂` are minimum cuts separating `v` from `T`. -/
theorem corollary_2_7 [Fintype V] [DecidableEq V] {G : Digraph V} {T : Finset V} {v : V}
    {C₁ C₂ : Cut V} (h₁ : C₁.IsMinCut G T v) (h₂ : C₂.IsMinCut G T v) :
    (C₁.inter C₂).IsMinCut G T v ∧ (C₁.union C₂).IsMinCut G T v := by
  have hspec := lemma_2_6 h₁.left h₂.left
  have hU_ge : terminalConnectivity G T v ≤ (C₁.union C₂).size :=
    terminalConnectivity_le_cut_size hspec.union_separates
  have hI_ge : terminalConnectivity G T v ≤ (C₁.inter C₂).size :=
    terminalConnectivity_le_cut_size hspec.inter_separates
  have hsum : terminalConnectivity G T v + terminalConnectivity G T v =
      (C₁.union C₂).size + (C₁.inter C₂).size := by
    have h := hspec.size_eq
    rw [h₁.right, h₂.right] at h
    exact h
  exact ⟨⟨hspec.inter_separates, by omega⟩, ⟨hspec.union_separates, by omega⟩⟩

/-! ### Definition 2.8 and Lemma 2.9: The tightest minimum cut -/

/-- The intersection of a finite family `ℱ` of cuts: left side `⋂ C ∈ ℱ, L(C)`, right side
`⋃ C ∈ ℱ, R(C)`, and separator all remaining vertices. -/
private noncomputable def cutInterFinset [Fintype V] [DecidableEq V] (ℱ : Finset (Cut V)) :
    Cut V where
  L :=
    letI := Classical.decPred fun x : V => ∀ C ∈ ℱ, x ∈ C.L
    Finset.univ.filter fun x => ∀ C ∈ ℱ, x ∈ C.L
  S :=
    letI := Classical.decPred fun x : V => ∀ C ∈ ℱ, x ∈ C.L
    letI := Classical.decPred fun x : V => ∃ C ∈ ℱ, x ∈ C.R
    Finset.univ \
      ((Finset.univ.filter fun x => ∀ C ∈ ℱ, x ∈ C.L) ∪
        (Finset.univ.filter fun x => ∃ C ∈ ℱ, x ∈ C.R))
  R :=
    letI := Classical.decPred fun x : V => ∃ C ∈ ℱ, x ∈ C.R
    Finset.univ.filter fun x => ∃ C ∈ ℱ, x ∈ C.R

/-- The tightest minimum cut separating `v` from `T` (Definition 2.8): the intersection of all
minimum cuts separating `v` from `T`. -/
noncomputable def tightestMinCut [Fintype V] [DecidableEq V] (G : Digraph V) (T : Finset V)
    (v : V) : Cut V where
  L :=
    letI := Classical.decPred fun x : V => ∀ C : Cut V, C.IsMinCut G T v → x ∈ C.L
    Finset.univ.filter fun x => ∀ C : Cut V, C.IsMinCut G T v → x ∈ C.L
  S :=
    letI := Classical.decPred fun x : V => ∀ C : Cut V, C.IsMinCut G T v → x ∈ C.L
    letI := Classical.decPred fun x : V => ∃ C : Cut V, C.IsMinCut G T v ∧ x ∈ C.R
    Finset.univ \
      ((Finset.univ.filter fun x => ∀ C : Cut V, C.IsMinCut G T v → x ∈ C.L) ∪
        (Finset.univ.filter fun x => ∃ C : Cut V, C.IsMinCut G T v ∧ x ∈ C.R))
  R :=
    letI := Classical.decPred fun x : V => ∃ C : Cut V, C.IsMinCut G T v ∧ x ∈ C.R
    Finset.univ.filter fun x => ∃ C : Cut V, C.IsMinCut G T v ∧ x ∈ C.R

private theorem cutInterFinset_singleton [Fintype V] [DecidableEq V] {G : Digraph V} {T : Finset V}
    {v : V} {C : Cut V} (hC : C.Separates G T v) : cutInterFinset {C} = C := by
  ext x
  · simp only [cutInterFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, forall_eq]
  · simp only [cutInterFinset, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_filter, Finset.mem_singleton, forall_eq, exists_eq_left, not_or, hC.mem_S_iff]
  · simp only [cutInterFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, exists_eq_left]

private theorem cutInterFinset_insert [Fintype V] [DecidableEq V] (C : Cut V)
    (ℱ : Finset (Cut V)) : cutInterFinset (insert C ℱ) = C.inter (cutInterFinset ℱ) := by
  ext x
  · simp only [cutInterFinset, Cut.inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, forall_eq_or_imp, Finset.mem_inter]
  · simp only [cutInterFinset, Cut.inter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp, exists_eq_or_imp,
      Finset.mem_inter]
  · simp only [cutInterFinset, Cut.inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, exists_eq_or_imp, Finset.mem_union]

private theorem cutInterFinset_isMinCut [Fintype V] [DecidableEq V] {G : Digraph V} {T : Finset V}
    {v : V} {ℱ : Finset (Cut V)} (hne : ℱ.Nonempty) (hmin : ∀ C ∈ ℱ, C.IsMinCut G T v) :
    (cutInterFinset ℱ).IsMinCut G T v := by
  refine Finset.Nonempty.cons_induction ?_ ?_ hne hmin
  · intro C hC
    have hCmin : C.IsMinCut G T v := hC C (Finset.mem_singleton_self C)
    rwa [cutInterFinset_singleton hCmin.left]
  · intro C ℱ' hCnot hne' ih hmin'
    have hCmin : C.IsMinCut G T v := hmin' C (Finset.mem_cons_self C ℱ')
    have hℱ'min : (cutInterFinset ℱ').IsMinCut G T v :=
      ih fun C' hC' => hmin' C' (Finset.mem_cons_of_mem hC')
    rw [Finset.cons_eq_insert, cutInterFinset_insert]
    exact (corollary_2_7 hCmin hℱ'min).left

@[instance_reducible] private def fintypeCut [Fintype V] : Fintype (Cut V) :=
  Fintype.ofEquiv (Finset V × Finset V × Finset V)
    { toFun := fun (L, S, R) => ⟨L, S, R⟩
      invFun := fun C => (C.L, C.S, C.R)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- The tightest minimum cut equals `cutInterFinset` over the finset of all minimum cuts. -/
private theorem tightestMinCut_eq_cutInterFinset [Fintype V] [DecidableEq V] (G : Digraph V)
    (T : Finset V) (v : V) :
    letI := fintypeCut (V := V)
    letI := Classical.decPred fun C : Cut V => C.IsMinCut G T v
    tightestMinCut G T v =
      cutInterFinset (Finset.univ.filter fun C : Cut V => C.IsMinCut G T v) := by
  let _ := fintypeCut (V := V)
  let _ := Classical.decPred fun C : Cut V => C.IsMinCut G T v
  ext x
  · simp only [tightestMinCut, cutInterFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  · simp only [tightestMinCut, cutInterFinset, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_filter]
  · simp only [tightestMinCut, cutInterFinset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The tightest minimum cut separating `v ∉ T` from `T` is a valid minimum cut (Definition 2.8). -/
theorem tightestMinCut_isMinCut [Fintype V] [DecidableEq V] (G : Digraph V) (T : Finset V) {v : V}
    (hv : v ∉ T) : (tightestMinCut G T v).IsMinCut G T v := by
  let _ := fintypeCut (V := V)
  let _ := Classical.decPred fun C : Cut V => C.IsMinCut G T v
  rw [tightestMinCut_eq_cutInterFinset]
  obtain ⟨C₀, hC₀⟩ := exists_minCut G T hv
  have hne : (Finset.univ.filter fun C : Cut V => C.IsMinCut G T v).Nonempty :=
    ⟨C₀, Finset.mem_filter.mpr ⟨Finset.mem_univ C₀, hC₀⟩⟩
  exact cutInterFinset_isMinCut hne fun C hC => (Finset.mem_filter.mp hC).right

/-- Intersecting the tightest minimum cut with any minimum cut leaves it unchanged. -/
theorem tightestMinCut_inter_eq [Fintype V] [DecidableEq V] {G : Digraph V} {T : Finset V} {v : V}
    {C' : Cut V} (hC' : C'.IsMinCut G T v) :
    (tightestMinCut G T v).inter C' = tightestMinCut G T v := by
  ext x
  · simp only [Cut.inter, tightestMinCut, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
      true_and, and_iff_left_iff_imp]
    exact fun h => h C' hC'
  · simp only [Cut.inter, tightestMinCut, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro h (hL | ⟨C, hC, hxR⟩)
      · exact h (Or.inl ⟨hL, hL C' hC'⟩)
      · exact h (Or.inr (Or.inl ⟨C, hC, hxR⟩))
    · rintro h (⟨hL, _⟩ | (hR | hxR'))
      · exact h (Or.inl hL)
      · exact h (Or.inr hR)
      · exact h (Or.inr ⟨C', hC', hxR'⟩)
  · simp only [Cut.inter, tightestMinCut, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, or_iff_left_iff_imp]
    exact fun hx => ⟨C', hC', hx⟩

/-- The containment properties of the tightest minimum cut `C` (Lemma 2.9): `L(C) ⊆ L(C')` and
`R(C') ⊆ R(C)` for every minimum cut `C'`, together with the three numbered consequences. -/
structure TightestMinCutProperties (G : Digraph V) (T : Finset V) (v : V) (C : Cut V) :
    Prop where
  /-- `L(C) ⊆ L(C')` for every minimum cut `C'`. -/
  left_subset : ∀ C' : Cut V, C'.IsMinCut G T v → C.L ⊆ C'.L
  /-- `R(C') ⊆ R(C)` for every minimum cut `C'`. -/
  right_subset : ∀ C' : Cut V, C'.IsMinCut G T v → C'.R ⊆ C.R
  /-- Item (1): every vertex in `L(C)` lies in `L(C')` for every minimum cut `C'`. -/
  mem_left : ∀ {u : V}, u ∈ C.L → ∀ C' : Cut V, C'.IsMinCut G T v → u ∈ C'.L
  /-- Item (2): every vertex in the separator of some minimum cut lies in `S(C) ∪ R(C)`. -/
  mem_sep_or_right : ∀ {u : V}, (∃ C' : Cut V, C'.IsMinCut G T v ∧ u ∈ C'.S) →
    u ∈ C.S ∨ u ∈ C.R
  /-- Item (3): every terminal in the separator of some minimum cut lies in `S(C)`. -/
  mem_sep_terminal : ∀ {t : V}, t ∈ T → (∃ C' : Cut V, C'.IsMinCut G T v ∧ t ∈ C'.S) →
    t ∈ C.S

/-- **Lemma 2.9** (Section 2.1): let `C` be the tightest minimum cut separating `v` from `T`.
Then `L(C) ⊆ L(C')` and `R(C') ⊆ R(C)` for every minimum cut `C'`, and consequently:
1. If `u ∈ L(C)`, then `u ∈ L(C')` for every minimum cut `C'`.
2. If `u ∈ S(C')` for some minimum cut `C'`, then `u ∈ S(C) ∪ R(C)`.
3. If `t ∈ T` satisfies `t ∈ S(C')` for some minimum cut `C'`, then `t ∈ S(C)`. -/
theorem lemma_2_9 [Fintype V] [DecidableEq V] (G : Digraph V) (T : Finset V) {v : V}
    (hv : v ∉ T) : TightestMinCutProperties G T v (tightestMinCut G T v) := by
  have hC : (tightestMinCut G T v).Separates G T v := (tightestMinCut_isMinCut G T hv).left
  have hL : ∀ C' : Cut V, C'.IsMinCut G T v → (tightestMinCut G T v).L ⊆ C'.L := by
    intro C' hC' x hx
    have heq : ((tightestMinCut G T v).inter C').L = (tightestMinCut G T v).L :=
      congrArg Cut.L (tightestMinCut_inter_eq hC')
    rw [← heq] at hx
    exact (Finset.mem_inter.mp hx).right
  have hR : ∀ C' : Cut V, C'.IsMinCut G T v → C'.R ⊆ (tightestMinCut G T v).R := by
    intro C' hC' x hx
    have heq : ((tightestMinCut G T v).inter C').R = (tightestMinCut G T v).R :=
      congrArg Cut.R (tightestMinCut_inter_eq hC')
    rw [← heq]
    exact Finset.mem_union_right _ hx
  have h2 : ∀ {u : V}, (∃ C' : Cut V, C'.IsMinCut G T v ∧ u ∈ C'.S) →
      u ∈ (tightestMinCut G T v).S ∨ u ∈ (tightestMinCut G T v).R := by
    rintro u ⟨C', hC', huS⟩
    have hu_not_L : u ∉ (tightestMinCut G T v).L := fun huL =>
      (hC'.left.mem_S_iff.mp huS).left (hL C' hC' huL)
    rcases hC.cover u with huL | huS' | huR'
    · exact absurd huL hu_not_L
    · exact Or.inl huS'
    · exact Or.inr huR'
  refine ⟨hL, hR, fun hu C' hC' => hL C' hC' hu, h2, fun htT hex => ?_⟩
  rcases h2 hex with htS | htR
  · exact htS
  · exact absurd htR (Finset.disjoint_left.mp hC.disjoint_T_R htT)

/-- Characterization of the tightest minimum cut: any minimum cut `C` with `L(C) ⊆ L(C')` and
`R(C') ⊆ R(C)` for every minimum cut `C'` equals `tightestMinCut G T v`. -/
theorem eq_tightestMinCut_of_subset [Fintype V] [DecidableEq V] {G : Digraph V} {T : Finset V}
    {v : V} {C : Cut V} (hC : C.IsMinCut G T v)
    (hL : ∀ C' : Cut V, C'.IsMinCut G T v → C.L ⊆ C'.L)
    (hR : ∀ C' : Cut V, C'.IsMinCut G T v → C'.R ⊆ C.R) :
    C = tightestMinCut G T v := by
  have hT : (tightestMinCut G T v).IsMinCut G T v :=
    tightestMinCut_isMinCut G T hC.left.not_mem_T
  have hprops := lemma_2_9 G T hC.left.not_mem_T
  exact hC.left.ext_LR hT.left
    (Finset.Subset.antisymm (hL _ hT) (hprops.left_subset C hC))
    (Finset.Subset.antisymm (hprops.right_subset C hC) (hR _ hT))

end Papers.arxiv_2608_30945

end
