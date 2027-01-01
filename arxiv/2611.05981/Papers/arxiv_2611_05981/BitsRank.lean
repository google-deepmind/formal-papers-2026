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

public import Papers.arxiv_2611_05981.BitsBalanced

/-!
# A total rank decoder for variable scopes
-/

namespace Papers.arxiv_2611_05981.FairBits

public section

section

open Finset

variable {n k m t r : ℕ}

/-- One independent fixed-width key for each variable. -/
abbrev Keys (n r : ℕ) := Fin n → Fin r → Bool

/-- Ordering by bit string, breaking ties deterministically by variable number. -/
@[expose] def priority (q : Keys n r) (i : Fin n) :=
  toLex (List.ofFn (q i), i)

theorem priority_inj (q : Keys n r) : Function.Injective (priority q) :=
  fun _ _ he ↦ congrArg (fun a ↦ (ofLex a).2) he

/-- Count preceding labels. The index tie-break works even for a constant string. -/
@[expose] def rank (q : Keys n r) (i : Fin n) : Fin n :=
  ⟨#{u | priority q u < priority q i}, by
    refine lt_of_lt_of_eq ?_ (Fintype.card_fin n)
    exact card_lt_univ_of_notMem (x := i) (by simp)⟩

theorem rank_strict {q : Keys n r} {i j : Fin n} (h : priority q i < priority q j) :
    rank q i < rank q j := by
  unfold rank
  apply Fin.mk_lt_mk.mpr
  apply card_lt_card
  refine ⟨fun u hu ↦ mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp hu).2 h⟩, ?_⟩
  intro hh
  exact lt_irrefl _ (mem_filter.mp (hh (mem_filter.mpr ⟨mem_univ i, h⟩))).2

theorem rank_bij (q : Keys n r) : Function.Bijective (rank q) := by
  refine Finite.injective_iff_bijective.mp ?_
  intro i j h
  rcases lt_trichotomy (priority q i) (priority q j) with ht | ht | ht
  · exact ((rank_strict ht).ne h).elim
  · exact priority_inj q ht
  · exact ((rank_strict ht).ne h.symm).elim

/-- The first k labels in order form a valid scope on every bit string. -/
@[expose] def pick (hk : k ≤ n) (q : Keys n r) : Scope n k :=
  ⟨univ.filter fun i ↦ (rank q i).val < k, mem_powersetCard.mpr ⟨subset_univ _, by
    refine Eq.trans ?_ (card_fin k)
    refine card_bij (fun i hi ↦ ⟨(rank q i).val, (mem_filter.mp hi).2⟩)
      (fun _ _ ↦ mem_univ _) ?_ ?_
    · intro i _ j _ he
      have ht := congrArg Fin.val he
      exact (rank_bij q).1 (Fin.ext ht)
    · intro j _
      obtain ⟨i, hi⟩ := (rank_bij q).2 (Fin.castLE hk j)
      refine ⟨i, mem_filter.mpr ⟨mem_univ _, by rw [hi]; exact j.isLt⟩, ?_⟩
      have ht := congrArg Fin.val hi
      exact Fin.ext ht⟩⟩

theorem pick_mem {hk : k ≤ n} {q : Keys n r} {i : Fin n} :
    i ∈ (pick hk q).val ↔ (rank q i).val < k :=
  mem_filter.trans (and_iff_right (mem_univ _))

/-- The update coordinate uses the same ranking rule with one selected label. -/
@[expose] def chooseOne (hn : 0 < n) (q : Keys n r) :=
  (pick (k := 1) hn q).val.min' (card_pos.mp
    ((mem_powersetCard.mp (pick (k := 1) hn q).property).2.symm ▸ Nat.zero_lt_one))

theorem pick_one (hn : 0 < n) (q : Keys n r) :
    (pick (k := 1) hn q).val = {chooseOne hn q} := by
  symm
  exact eq_of_subset_of_card_le (singleton_subset_iff.mpr (min'_mem _ _))
    (by rw [card_singleton, (mem_powersetCard.mp (pick (k := 1) hn q).property).2])

end

end

end Papers.arxiv_2611_05981.FairBits
