/-
Copyright (c) 2026 WEIWENLAN. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WEIWENLAN
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abisek Dewan, "A Short Combinatorial Proof
   of the Eventown Theorem", arXiv:2612.16887 (v1), https://arxiv.org/abs/2612.16887. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2612_16887.Defs
public import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.SymmDiff

/-!
# The upper bound in the Eventown theorem

The combinatorial argument of Section 2 of arXiv:2612.16887v1:

1. `exists_isInclusionMinimalDistinguishing`: since the whole ground set distinguishes
   `ℱ`, there is an inclusion-minimal distinguishing set `S`.
2. `card_inter_symmDiff_add`: the displayed identity
   `|C ∩ D| = |C ∩ A| + |C ∩ B| - 2|C ∩ A ∩ B|` for `D = A △ B` (stated additively).
3. `distinguishes_erase`: if `S` distinguishes `ℱ` and `D ⊆ S` meets every member of `ℱ`
   in an even number of elements, then `S \ {x}` still distinguishes `ℱ` for `x ∈ D`.
4. `distinguishes_compl`: the complement `T = [n] \ S` also distinguishes `ℱ`.
5. `card_le_two_pow_min` / `card_le_two_pow_half`: counting traces on the smaller part.
-/

public section

namespace Papers.arxiv_2612_16887

open Finset

variable {α : Type*} [DecidableEq α]

/-- A set distinguishing `ℱ` gives an injection `A ↦ A ∩ S` of `ℱ` into the power set of
`S`, hence `|ℱ| ≤ 2 ^ |S|`. -/
theorem card_le_two_pow_of_distinguishes {ℱ : Finset (Finset α)} {S : Finset α}
    (hS : Distinguishes ℱ S) : ℱ.card ≤ 2 ^ S.card := by
  rw [← card_powerset]
  refine card_le_card_of_injOn (fun A => A ∩ S) (fun A _ => ?_) (fun A hA B hB h => ?_)
  · exact mem_powerset.mpr inter_subset_right
  · exact hS A hA B hB h

/-- The whole ground set distinguishes every family. -/
theorem distinguishes_univ [Fintype α] (ℱ : Finset (Finset α)) :
    Distinguishes ℱ (univ : Finset α) := by
  intro A _ B _ h
  rwa [trace_eq, trace_eq, inter_univ, inter_univ] at h

/-- Section 2: if `S₀` distinguishes `ℱ`, then some `S ⊆ S₀` is an inclusion-minimal set
distinguishing `ℱ`. (The paper applies this with `S₀ = [n]`, see `distinguishes_univ`.) -/
theorem exists_isInclusionMinimalDistinguishing {ℱ : Finset (Finset α)} {S₀ : Finset α}
    (hS₀ : Distinguishes ℱ S₀) : ∃ S ⊆ S₀, IsInclusionMinimalDistinguishing ℱ S := by
  classical
  obtain ⟨S, hS, hmin⟩ := exists_min_image (S₀.powerset.filter (Distinguishes ℱ)) card
    ⟨S₀, mem_filter.mpr ⟨mem_powerset_self S₀, hS₀⟩⟩
  obtain ⟨hSS₀, hSd⟩ := mem_filter.mp hS
  refine ⟨S, mem_powerset.mp hSS₀, hSd, fun S' hS' hd => ?_⟩
  have hS'S₀ : S' ∈ S₀.powerset :=
    mem_powerset.mpr (hS'.subset.trans (mem_powerset.mp hSS₀))
  have hle := hmin S' (mem_filter.mpr ⟨hS'S₀, hd⟩)
  exact absurd (card_lt_card hS') (not_lt.mpr hle)

/-- The displayed identity of Section 2, written without truncated subtraction:
`|C ∩ (A △ B)| + 2 |C ∩ A ∩ B| = |C ∩ A| + |C ∩ B|`. -/
theorem card_inter_symmDiff_add (A B C : Finset α) :
    (C ∩ symmDiff A B).card + 2 * (C ∩ A ∩ B).card = (C ∩ A).card + (C ∩ B).card := by
  have hunion : (C ∩ A ∪ C ∩ B).card + (C ∩ A ∩ (C ∩ B)).card =
      (C ∩ A).card + (C ∩ B).card := card_union_add_card_inter _ _
  have hinter : C ∩ A ∩ (C ∩ B) = C ∩ A ∩ B := by
    ext x
    simp only [mem_inter]
    tauto
  have hsplit : (C ∩ symmDiff A B).card + (C ∩ A ∩ B).card = (C ∩ A ∪ C ∩ B).card := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext x
      simp only [mem_union, mem_inter, mem_symmDiff]
      tauto
    · rw [disjoint_left]
      intro x hx hx'
      simp only [mem_inter, mem_symmDiff] at hx hx'
      tauto
  rw [hinter] at hunion
  omega

/-- Section 2: if `|A ∩ B|` is even for all `A, B ∈ ℱ`, then for `A, B ∈ ℱ` the set
`D = A △ B` meets every member of `ℱ` in an even number of elements. -/
theorem even_card_inter_symmDiff {ℱ : Finset (Finset α)}
    (hℱ : ∀ A ∈ ℱ, ∀ B ∈ ℱ, Even (A ∩ B).card) {A B C : Finset α} (hA : A ∈ ℱ)
    (hB : B ∈ ℱ) (hC : C ∈ ℱ) : Even (C ∩ symmDiff A B).card := by
  have hid := card_inter_symmDiff_add A B C
  obtain ⟨a, ha⟩ := hℱ C hC A hA
  obtain ⟨b, hb⟩ := hℱ C hC B hB
  refine ⟨a + b - (C ∩ A ∩ B).card, ?_⟩
  omega

/-- Removing `x ∈ D` from `D`: `|C ∩ D| = |C ∩ (D \ {x})| + [x ∈ C]`. -/
theorem card_inter_eq_card_inter_erase_add {C D : Finset α} {x : α} (hx : x ∈ D) :
    (C ∩ D).card = (C ∩ D.erase x).card + if x ∈ C then 1 else 0 := by
  rw [inter_erase]
  split_ifs with hxC
  · exact (card_erase_add_one (mem_inter.mpr ⟨hxC, hx⟩)).symm
  · rw [erase_eq_of_notMem (fun h => hxC (mem_of_mem_inter_left h)), add_zero]

/-- Section 2: if `S` distinguishes `ℱ`, `D ⊆ S`, every member of `ℱ` meets `D` in an even
number of elements, and `x ∈ D`, then `S \ {x}` still distinguishes `ℱ`. -/
theorem distinguishes_erase {ℱ : Finset (Finset α)} {S D : Finset α} {x : α}
    (hS : Distinguishes ℱ S) (hDS : D ⊆ S) (hx : x ∈ D)
    (heven : ∀ C ∈ ℱ, Even (C ∩ D).card) : Distinguishes ℱ (S.erase x) := by
  intro C hC C' hC' h
  rw [trace_eq, trace_eq] at h
  have hagree : ∀ y ∈ S.erase x, (y ∈ C ↔ y ∈ C') := fun y hy => by
    constructor
    · intro hyC
      exact mem_of_mem_inter_left (h ▸ mem_inter.mpr ⟨hyC, hy⟩)
    · intro hyC'
      exact mem_of_mem_inter_left (h.symm ▸ mem_inter.mpr ⟨hyC', hy⟩)
  have hD : C ∩ D.erase x = C' ∩ D.erase x := by
    ext y
    simp only [mem_inter]
    constructor
    · rintro ⟨hyC, hy⟩
      exact ⟨(hagree y (erase_subset_erase x hDS hy)).mp hyC, hy⟩
    · rintro ⟨hyC', hy⟩
      exact ⟨(hagree y (erase_subset_erase x hDS hy)).mpr hyC', hy⟩
  have hxx : x ∈ C ↔ x ∈ C' := by
    have e := card_inter_eq_card_inter_erase_add (C := C) hx
    have e' := card_inter_eq_card_inter_erase_add (C := C') hx
    rw [hD] at e
    obtain ⟨k, hk⟩ := heven C hC
    obtain ⟨k', hk'⟩ := heven C' hC'
    by_cases hxC : x ∈ C <;> by_cases hxC' : x ∈ C' <;>
      simp only [hxC, hxC', ↓reduceIte] at e e' <;> first | tauto | omega
  apply hS C hC C' hC'
  rw [trace_eq, trace_eq]
  ext y
  simp only [mem_inter]
  by_cases hyx : y = x
  · subst hyx
    exact and_congr_left fun _ => hxx
  · exact and_congr_left fun hy => hagree y (mem_erase.mpr ⟨hyx, hy⟩)

/-- Section 2 (the claim): if `|A ∩ B|` is even for all `A, B ∈ ℱ` and `S` is an
inclusion-minimal set distinguishing `ℱ`, then `T = [n] \ S` also distinguishes `ℱ`. -/
theorem distinguishes_compl [Fintype α] {ℱ : Finset (Finset α)}
    (hℱ : ∀ A ∈ ℱ, ∀ B ∈ ℱ, Even (A ∩ B).card) {S : Finset α}
    (hS : IsInclusionMinimalDistinguishing ℱ S) : Distinguishes ℱ (univ \ S) := by
  intro A hA B hB h
  by_contra hAB
  rw [trace_eq, trace_eq] at h
  have hDS : symmDiff A B ⊆ S := by
    intro y hy
    by_contra hyS
    have hyT : y ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ y, hyS⟩
    have hiff : y ∈ A ↔ y ∈ B := by
      constructor
      · intro hyA
        exact mem_of_mem_inter_left (h ▸ mem_inter.mpr ⟨hyA, hyT⟩)
      · intro hyB
        exact mem_of_mem_inter_left (h.symm ▸ mem_inter.mpr ⟨hyB, hyT⟩)
    rw [mem_symmDiff] at hy
    tauto
  obtain ⟨x, hx⟩ := symmDiff_nonempty.mpr hAB
  have hdist := distinguishes_erase hS.distinguishes hDS hx
    (fun C hC => even_card_inter_symmDiff hℱ hA hB hC)
  exact hS.minimal _ (erase_ssubset (hDS hx)) hdist

/-- Section 2: counting traces on the smaller of `S` and `T = [n] \ S` gives
`|ℱ| ≤ 2 ^ min (|S|, n - |S|)`. -/
theorem card_le_two_pow_min [Fintype α] {ℱ : Finset (Finset α)}
    (hℱ : ∀ A ∈ ℱ, ∀ B ∈ ℱ, Even (A ∩ B).card) {S : Finset α}
    (hS : IsInclusionMinimalDistinguishing ℱ S) :
    ℱ.card ≤ 2 ^ min S.card (Fintype.card α - S.card) := by
  have h₁ := card_le_two_pow_of_distinguishes hS.distinguishes
  have h₂ := card_le_two_pow_of_distinguishes (distinguishes_compl hℱ hS)
  rw [card_univ_sdiff] at h₂
  rcases min_choice S.card (Fintype.card α - S.card) with hmin | hmin <;> rw [hmin]
  · exact h₁
  · exact h₂

/-- The upper bound of the Eventown theorem over an arbitrary finite ground set:
`|ℱ| ≤ 2 ^ ⌊|α| / 2⌋`. -/
theorem card_le_two_pow_half [Fintype α] {ℱ : Finset (Finset α)}
    (hℱ : ∀ A ∈ ℱ, ∀ B ∈ ℱ, Even (A ∩ B).card) :
    ℱ.card ≤ 2 ^ (Fintype.card α / 2) := by
  obtain ⟨S, -, hS⟩ := exists_isInclusionMinimalDistinguishing (distinguishes_univ ℱ)
  refine (card_le_two_pow_min hℱ hS).trans (Nat.pow_le_pow_right Nat.zero_lt_two ?_)
  omega

end Papers.arxiv_2612_16887
