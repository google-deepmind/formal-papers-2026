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

public import Papers.arxiv_2611_05981.CoreHeavy

/-!
# The flippable-set gap under independent partner choices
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

include hk in
theorem heavy_cover (he : Intermediate k U r) (he' : ¬Enlarged k U H r)
    (hv : Cell (actual n) U H r) :
    ∃ A, ∃ s ≤ n, HeavyEntry k U H A s r := by
  obtain ⟨S, hs, hu, hu'⟩ := he
  let A := S \ H
  have ha : A ⊆ U \ H := sdiff_subset_sdiff hs.1 (Subset.refl H)
  have hb : A ⊆ U := ha.trans sdiff_subset
  have ht := hs.in_basin (show S \ H ⊆ A from Subset.refl _)
  have hd : ((basin U H A r).card : ℝ) < 2 * (k : ℝ) ^ 4 * cutoffSize n k A.card :=
    lt_of_not_ge fun h ↦ he' ⟨A, hb, h⟩
  have hf := not_tiny hk hu ((Nat.cast_le.mpr (card_le_card ht)).trans_lt hd)
  rw [cutoffSize, max_eq_left hf] at hd
  exact ⟨A, _, (card_le_univ _).trans_eq (Fintype.card_fin _), ha, hf,
    (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans hu', hd.le, hv, rfl,
    fun i hi ↦ (hs.2 i (sdiff_subset hi)).mono ht⟩

include hk hn hg h hh hc in
theorem heavy_le :
    (draw p).pr (fun r ↦ (Intermediate k U r ∧ ¬Enlarged k U H r) ∧ Cell (actual n) U H r) ≤
      (draw p).pr (Cell (actual n) U H) * slack n k := by
  refine (grid (draw p) (HeavyEntry k U H) (fun _ he ↦ heavy_cover hk he.1.1 he.1.2 he.2)
    (heavy_entry hk hn hg h hh)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hc (Dist.nonneg _ _)

include hk hn hg h hh hc in
/-- A bound multiplied by the mass of the specified core, requiring
no division by a possibly zero conditioning probability. -/
theorem gap_cell :
    (draw p).pr (fun r ↦ Intermediate k U r ∧ Cell (actual n) U H r) ≤
      (draw p).pr (Cell (actual n) U H) * (2 * slack n k) := by
  rw [two_mul, mul_add, (draw p).split _ (Enlarged k U H)]
  exact add_le_add (((draw p).mono (fun _ h ↦ ⟨h.2, h.1.2⟩)).trans
    (enlarged_le hk hn hg h hh hc)) (((draw p).mono (fun _ h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩)).trans
    (heavy_le hk hn hg h hh hc))

open scoped NNReal in
/-- Sum over the random core and the random set of single vertices. -/
theorem gap_mass (hk : Large k) (hn : 2 * k ≤ n)
    (hc : (n + 1 : ℝ) ^ 2 * exp (-floorSize n k) ≤ slack n k)
    (hd : k - 1 + 1 ≤ n) (a : ℝ≥0) :
    (draw (source hd a)).pr (fun r ↦ Bounds k (core (actual n) r) (single (actual n) r) ∧
      Intermediate k (core (actual n) r) r) ≤ 2 * slack n k := by
  let p := source hd a
  let q := fun r ↦ Bounds k (core (actual n) r) (single (actual n) r) ∧
    Intermediate k (core (actual n) r) r
  rw [cells p (actual n), ← one_mul (2 * slack n k), ← cells_sum p (actual n), sum_mul]
  refine sum_le_sum fun U _ ↦ ?_
  rw [sum_mul]
  refine sum_le_sum fun H _ ↦ ?_
  by_cases he : ∃ r, q r ∧ Cell (actual n) U H r
  · obtain ⟨r, hr, hu⟩ := he
    have hg : Bounds k U H := by rw [← hu.1, ← hu.2]; exact hr.1
    have hm := source_meetings hd a (hg.degree hk hn)
    refine le_trans ((draw p).mono ?_) (gap_cell hk hn hg hm hu.sub hc)
    exact fun _ h ↦ ⟨h.2.1 ▸ h.1.2, h.2⟩
  · rw [Dist.zero (not_exists.mp he)]
    exact mul_nonneg (Dist.nonneg _ _) (by unfold slack; positivity)

end

end

end Papers.arxiv_2611_05981.CoreLaw
