module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.CoreCells
public import Papers.arxiv_2611_05981.SupportCombine
public import Papers.arxiv_2611_05981.NeighborhoodPoisson

/-!
# Finite partner profiles and a nested comparison rule
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

open PoissonSupport SoftField Augmentation

/-- The capped number of clauses whose partners lie in each test set. -/
structure Row (n : ℕ) where
  /-- Only zero, one and at least two need to be distinguished. -/
  degree : Finset (Fin n) → Fin 3
  /-- The counts are nested under restriction. -/
  mono : Monotone degree

instance (n : ℕ) : Fintype (Row n) :=
  Fintype.ofInjective Row.degree (by rintro ⟨f, _⟩ ⟨g, _⟩ h; congr)

variable {n d k : ℕ} {U V T H : Finset (Fin n)} {v : Fin n}
  {r : Fin n → Row n}

/-- Truncate at two. -/
@[expose] def cap (j : ℕ) : Fin 3 := ⟨min j 2, by omega⟩

theorem cap_zero (j : ℕ) : cap j = 0 ↔ j = 0 := by
  rw [Fin.ext_iff]
  change min j 2 = 0 ↔ _
  omega

theorem cap_one (j : ℕ) : cap j = 1 ↔ j = 1 := by
  rw [Fin.ext_iff]
  change min j 2 = 1 ↔ _
  omega

theorem cap_two (j : ℕ) : cap j = 2 ↔ 2 ≤ j := by
  rw [Fin.ext_iff]
  change min j 2 = 2 ↔ _
  omega

/-- The part of a partner bag lying in U. Multiplicities are retained. -/
@[expose] def inside (U : Finset (Fin n)) (s : Multiset (Partners d v)) :=
  s.filter fun e ↦ e.val ⊆ U

theorem inside_inside (s : Multiset (Partners d v)) (h : U ⊆ V) :
    inside U (inside V s) = inside U s := by
  rw [inside, inside, inside, Multiset.filter_filter]
  exact Multiset.filter_congr fun e _ ↦ ⟨And.left, fun he ↦ ⟨he, he.trans h⟩⟩

/-- Finite information read from one independent list of partners. -/
@[expose] def profile (s : Multiset (Partners d v)) : Row n where
  degree U := cap (inside U s).card
  mono := by
    intro U V h
    have hm : inside U s ≤ inside V s := by
      rw [← inside_inside s h]
      exact Multiset.filter_le _ _
    exact min_le_min (Multiset.card_le_card hm) le_rfl

/-- All rows of the Poisson sample. -/
@[expose] def profiles (ω : Sample n d) : Fin n → Row n :=
  fun v ↦ profile (bag (rows ω v).2)

/-- The actual core rule. The root of a row is excluded from its partners. -/
@[expose] def actual (n : ℕ) : Rule n (Row n) where
  count U i a := a.degree (U.erase i)
  mono h i a := a.mono (erase_subset_erase i h)

/-- Canonical nested partner sets, chosen without looking at any random row. -/
@[expose] def segment (v : Fin n) (c : ℕ) :=
  (((univ.erase v).sort).take c).toFinset

theorem segment_sub (v : Fin n) (c : ℕ) : segment v c ⊆ univ.erase v := by
  intro i hi
  exact (mem_sort _).mp (List.mem_of_mem_take (List.mem_toFinset.mp hi))

theorem segment_card (v : Fin n) {c : ℕ} (hc : c ≤ n - 1) :
    (segment v c).card = c := by
  rw [segment, List.toFinset_card_of_nodup ((List.take_sublist _ _).nodup (sort_nodup _ _)),
    List.length_take, length_sort, card_erase_of_mem (mem_univ _), card_fin, min_eq_left hc]

theorem segment_mono (v : Fin n) : Monotone (segment v) := by
  intro a b h i hi
  have ht := List.mem_toFinset.mp hi
  rw [← min_eq_left h, ← List.take_take] at ht
  exact List.mem_toFinset.mpr (List.mem_of_mem_take ht)

/-- In the comparison rule only the size of U matters. -/
@[expose] def nested (n : ℕ) : Rule n (Row n) where
  count U i a := a.degree (segment i (U.card - 1))
  mono h i a := a.mono (segment_mono i (Nat.sub_le_sub_right (card_le_card h) 1))

end

end

end Papers.arxiv_2611_05981.CoreLaw
