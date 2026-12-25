/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The lower bound theorem for cubical polytopes.
   arXiv:2612.40165v1, 24 December 2026.
   https://arxiv.org/abs/2612.40165v1
   The author retains copyright in the paper.
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.arxiv_2612_40165.Equality.BlindLabels

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Incidence totals in the elementary family

The choice of free directions is independent of the two removed words.
Both examples have the same totals in every rank.
-/

open Finset
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace Cubical.ConeSeven.ElementaryFive

open ElementaryData

variable (D : Data 5) (A : Finset (Index 5))

/-- The face test already implies admissibility of the underlying vertex label. -/
def fixedEquiv : {v : Label D // Fixed D.visible v.val A} ≃
    {s : Word 5 // Fixed D.visible s A} where
  toFun v := ⟨v.val.val, v.property⟩
  invFun s := ⟨⟨s.val, by
    obtain ⟨⟨i, hi, _, hv⟩, j, _, hj⟩ := s.property
    exact ⟨⟨i, hi, notMem_empty _, hv⟩, j, notMem_empty _, hj⟩⟩, s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem fixed_card (hd : 5 ≤ D.visible.card) (hA : A.card < 6) :
    Fintype.card {v : Label D // Fixed D.visible v.val A} = 64 - 2 * 2 ^ A.card := by
  rw [Fintype.card_congr (fixedEquiv D A)]
  have he := failed_card D A hd hA
  have ht := Finset.card_filter_add_card_filter_not (s := univ)
    (fun s : Word 5 => Fixed D.visible s A)
  have hc : Fintype.card (Word 5) = 64 := by simp [Word, Bits, Index]
  rw [Fintype.card_subtype] at he ⊢
  rw [card_univ, hc] at ht
  omega

theorem incidence_total (hd : 5 ≤ D.visible.card) (k : ℕ) (hk : k < 5) :
    ∑ A ∈ (univ : Finset (Index 5)).powersetCard k,
        Fintype.card {v : Label D // Fixed D.visible v.val A} =
      Nat.choose 6 k * (64 - 2 * 2 ^ k) := by
  have he : ((univ : Finset (Index 5)).powersetCard k).card = Nat.choose 6 k := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [← he, ← smul_eq_mul, ← Finset.sum_const]
  refine sum_congr rfl fun A ha => ?_
  have hA := (mem_powersetCard.mp ha).2
  rw [fixed_card D A hd (by omega), hA]

end Cubical.ConeSeven.ElementaryFive

end
end Papers.arxiv_2612_40165
