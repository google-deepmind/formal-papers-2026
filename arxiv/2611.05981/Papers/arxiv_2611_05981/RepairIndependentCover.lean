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

public import Papers.arxiv_2611_05981.RepairIndependentRoots

/-!
# A common set of sufficient events for all augmentations
-/

namespace Papers.arxiv_2611_05981.LocalRepair.Independent

public section

noncomputable section

open Finset Filter Augmentation Connectivity ConnectEvents Spread

variable {n k m j : ℕ} {z : Assignment n} {ρ : ℝ}

variable {d : FormulaDraw n k j} {I : Finset (Fin j)}
  {P : Multiset (RandomClause n k)} {S : Multiset (Tagged n k)}

/-- Bound both link counts by the single combined sample, including additional
forcing clauses not counted as part of the planted formula. -/
theorem link_count (hp : bag d ≤ P) (z : Assignment n) (B : Finset (Fin n)) :
    let F := drawFormula d
    ((links F z (forcing F I z) B).card : ℝ) + 2 * (links F z (multi F z) B).card ≤
      (P.map (linkScore z B)).sum := by
  obtain ⟨e, he⟩ := embedding_of_bag_le (hp.trans (bag_indexed P).ge)
  have hu := view_links z z z P B
  rw [view_self] at hu
  refine le_trans (add_le_add (Nat.cast_le.mpr (card_le_card_of_injOn e ?_ e.injective.injOn))
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (card_le_card_of_injOn e ?_ e.injective.injOn)) (by norm_num))) hu
  · intro i hi
    obtain ⟨hi, hh⟩ := mem_filter.mp hi
    have hf := (mem_filter.mp hi).2
    have hn := card_pos.mp (show 0 < (sat (drawFormula d i) z).card by omega)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩, ?_⟩
    · simpa only [drawFormula, he] using hn
    · simpa only [drawFormula, he] using hf
    · simpa only [drawFormula, he] using hh
  · intro i hi
    obtain ⟨hi, hh⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · simpa only [drawFormula, he] using (mem_filter.mp hi).2
    · simpa only [drawFormula, he] using hh

/-- The only four events to be excluded in the tagged sample. -/
@[expose] def fault (ρ : ℝ) (z : Assignment n) (S : Multiset (Tagged n k)) :=
  scarceTrees ρ z (first S) ∨ blocked ρ z S ∨
    excessForcing ρ z (first S) ∨ excessLinks ρ z (plain S)

theorem good_of_no_fault (ht : ¬fault ρ z S) : Good z ρ (accept z (first S)) (extra S) := by
  intro j d I he hp
  have h : bag d ≤ plain S :=
    hp.trans ((add_le_add_left (Multiset.filter_le _ _) _).trans_eq (combined S))
  refine ⟨?_, ?_, ?_⟩
  · intro B hb
    refine lt_of_le_of_lt (Nat.cast_le.mpr (blocked_count he h B)) (lt_of_not_ge fun hl ↦ ?_)
    have hu : ((unavailable z B (first S)).card : ℝ) ≤ (n : ℝ) / 2 :=
      le_of_not_gt fun hv ↦ ht (.inl ⟨B, hb, hv⟩)
    exact ht (.inr (.inl ⟨B, hb, hu, hl⟩))
  · intro B hl hu
    refine (Nat.cast_le.mpr (forcing_count he B)).trans (le_of_not_gt fun hf ↦ ?_)
    exact ht (.inr (.inr (.inl ⟨B, hl, hu, hf⟩)))
  · intro B hl hu
    refine lt_of_le_of_lt (link_count h z B) (lt_of_not_ge fun hf ↦ ?_)
    exact ht (.inr (.inr (.inr ⟨B, hl, hu, hf⟩)))

end

end

end Papers.arxiv_2611_05981.LocalRepair.Independent
