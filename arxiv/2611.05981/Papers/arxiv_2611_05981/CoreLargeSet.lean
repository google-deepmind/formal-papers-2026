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

public import Papers.arxiv_2611_05981.CoreGrid

/-!
# Uniform control of maximal sets, including cycles
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

open ForcingDrift Filter

variable {n d k : ℕ} {U V T H : Finset (Fin n)} {v : Fin n}
  {r : Fin n → Row n}
  {A B L S : Finset (Fin n)}
  {p : Fin n → Dist (Row n)} {J : Finset (Fin n)}
  {s : ℕ}

variable (hk : Large k) (hn : 2 * k ≤ n) (hg : Bounds k U H)
  (h : Meetings p U (k - 1)) (hh : H ⊆ U)
  (hc : (n + 1 : ℝ) ^ 2 * exp (-floorSize n k) ≤ slack n k)

/-- The size threshold holds also when A is smaller than n/k^24. -/
@[expose] def Enlarged (k : ℕ) (U H : Finset (Fin n)) (r : Fin n → Row n) :=
  ∃ A ⊆ U, 2 * (k : ℝ) ^ 4 * cutoffSize n k A.card ≤ (basin U H A r).card

/-- One entry in the union over starting sets and final sizes. -/
@[expose] def LargeEntry (k : ℕ) (U H A : Finset (Fin n)) (s : ℕ) (r : Fin n → Row n) :=
  A ⊆ U ∧ 2 * (k : ℝ) ^ 4 * cutoffSize n k A.card ≤ s ∧ AtSize U H A ∅ s r

include hk hn hg h hh in
theorem large_entry (A : Finset (Fin n)) (s : ℕ) :
    (n.choose A.card : ℝ) * (draw p).pr (LargeEntry k U H A s) ≤
      (draw p).pr (Cell (actual n) U H) * exp (-floorSize n k) := by
  have hr := (draw p).nonneg (Cell (actual n) U H)
  by_cases he : ∃ r, LargeEntry k U H A s r
  · obtain ⟨r, ha, hs, _⟩ := he
    have hx := size_tail hk hn hg h hh ha (le_trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) hs)
    have hy := ((draw p).mono (P := LargeEntry k U H A s)
      (fun _ he ↦ he.2.2)).trans hx
    refine (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (many_choices hk _ _ _ hs) hr
  · rw [Dist.zero (not_exists.mp he), mul_zero]
    positivity

include hk hn hg h hh hc in
theorem enlarged_le :
    (draw p).pr (fun r ↦ Enlarged k U H r ∧ Cell (actual n) U H r) ≤
      (draw p).pr (Cell (actual n) U H) * slack n k := by
  refine (grid (draw p) (LargeEntry k U H) ?_ (large_entry hk hn hg h hh)).trans ?_
  · rintro r ⟨⟨A, ha, he⟩, he'⟩
    exact ⟨A, _, (card_le_univ _).trans_eq (Fintype.card_fin _), ha, he, he', rfl, by simp⟩
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hc (Dist.nonneg _ _)

/-- On the good event every set closed under the single-row constraints,
including all vertices reachable backwards from A, obeys the reach bound. -/
theorem reach (he : ¬Enlarged k U H r) (ha : A ⊆ U) (hs : floorSize n k ≤ A.card)
    (ht : Admissible U H A r T) : (T.card : ℝ) < 2 * (k : ℝ) ^ 4 * A.card := by
  have hm : (basin U H A r).card < 2 * (k : ℝ) ^ 4 * cutoffSize n k A.card :=
    lt_of_not_ge fun hu ↦ he ⟨A, ha, hu⟩
  rw [cutoffSize, max_eq_left hs] at hm
  exact lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card ht.sub)) hm

end

end

end Papers.arxiv_2611_05981.CoreLaw
