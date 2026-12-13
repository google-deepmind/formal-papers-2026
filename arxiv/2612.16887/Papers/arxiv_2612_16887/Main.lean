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
public import PaperLib.Data.ZMod.BinarySpace.ParityOrthogonality
import Papers.arxiv_2612_16887.Bound

/-!
# The Eventown theorem

Main result of arXiv:2612.16887v1 (A. Dewan, *A Short Combinatorial Proof of the Eventown
Theorem*), Section 2: if `ℱ` is a family of subsets of `[n]` such that `|A ∩ B|` is even
for all `A, B ∈ ℱ` (including `A = B`), then `|ℱ| ≤ 2 ^ ⌊n/2⌋`, and this bound is sharp.

The ground set `[n] = {1, …, n}` is modelled by `Fin n`, and `⌊n/2⌋` by the natural-number
division `n / 2`.

The upper bound is proved by the paper's combinatorial argument (see
`Papers.arxiv_2612_16887.card_le_two_pow_half`); it does not use the linear-algebraic
`PaperLib.ZMod2Space.eventown_card_le`. Sharpness reuses the construction of Section 1
(all unions of the `⌊n/2⌋` disjoint pairs `{2k, 2k + 1}`), which is available in PaperLib as
`PaperLib.ZMod2Space.exists_eventown_card_eq`.
-/

public section

namespace Papers.arxiv_2612_16887

open Finset

/-- **Eventown theorem** (Section 2). Let `ℱ` be a family of subsets of `[n]` such that
`|A ∩ B|` is even for all `A, B ∈ ℱ`, including `A = B`. Then `|ℱ| ≤ 2 ^ ⌊n/2⌋`, and this
bound is sharp: some such family has exactly `2 ^ ⌊n/2⌋` members. -/
theorem eventown_theorem (n : ℕ) :
    (∀ ℱ : Finset (Finset (Fin n)),
      (∀ A ∈ ℱ, ∀ B ∈ ℱ, Even (A ∩ B).card) → ℱ.card ≤ 2 ^ (n / 2)) ∧
    ∃ ℱ : Finset (Finset (Fin n)),
      (∀ A ∈ ℱ, ∀ B ∈ ℱ, Even (A ∩ B).card) ∧ ℱ.card = 2 ^ (n / 2) := by
  refine ⟨fun ℱ hℱ => ?_, ?_⟩
  · simpa only [Fintype.card_fin] using card_le_two_pow_half hℱ
  · obtain ⟨ℱ, hℱ, hcard⟩ := PaperLib.ZMod2Space.exists_eventown_card_eq n
    exact ⟨ℱ, PaperLib.ZMod2Space.isEventown_iff.mp hℱ, hcard⟩

/-- Section 1 (the Eventown bound of Berlekamp and Graver, in the form used in Section 1):
if every member of `ℱ` has even size and distinct members of `ℱ` meet in an even number of
elements, then `|ℱ| ≤ 2 ^ ⌊n/2⌋`. Proved via `eventown_theorem`. -/
theorem card_le_of_even_card_of_even_card_inter {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hcard : ∀ A ∈ ℱ, Even A.card)
    (hinter : ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → Even (A ∩ B).card) : ℱ.card ≤ 2 ^ (n / 2) := by
  obtain ⟨hbound, -⟩ := eventown_theorem n
  exact hbound ℱ (PaperLib.ZMod2Space.isEventown_iff.mp
    (PaperLib.ZMod2Space.isEventown_iff_even_card_and_pairwise.mpr ⟨hcard, hinter⟩))

/-- Non-vacuity of the hypothesis of `eventown_theorem`: for `n = 5` it is satisfied by a
family with `4 = 2 ^ ⌊5/2⌋` members, including distinct nonempty sets. -/
example : ∃ ℱ : Finset (Finset (Fin 5)),
    (∀ A ∈ ℱ, ∀ B ∈ ℱ, Even (A ∩ B).card) ∧ ℱ.card = 4 ∧ {0, 1} ∈ ℱ ∧ {0, 1, 2, 3} ∈ ℱ := by
  refine ⟨{∅, {0, 1}, {2, 3}, {0, 1, 2, 3}}, ?_, ?_, ?_, ?_⟩ <;> decide

end Papers.arxiv_2612_16887
