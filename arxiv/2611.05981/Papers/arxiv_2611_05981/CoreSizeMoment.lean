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

public import Papers.arxiv_2611_05981.CorePattern
import Mathlib.Tactic.FieldSimp

/-!
# Summing the probabilities at a given size
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

variable {n d k : ℕ} {U V T H : Finset (Fin n)} {v : Fin n}
  {r : Fin n → Row n}
  {A B L S : Finset (Fin n)}
  {p : Fin n → Dist (Row n)} {J : Finset (Fin n)}

/-- Condition on the core, specify the size of the maximal set, and
test the extra rows in L against this set. -/
@[expose] def AtSize (U H A L : Finset (Fin n)) (s : ℕ) (r : Fin n → Row n) :=
  Cell (actual n) U H r ∧ (basin U H A r).card = s ∧
    ∀ i ∈ L, Meets U (basin U H A r) i (r i)

theorem cover_size (p : Fin n → Dist (Row n)) (U H A L : Finset (Fin n)) (s : ℕ) :
    (draw p).pr (AtSize U H A L s) ≤
      ∑ B ∈ (H \ A).powerset with (A ∪ B).card = s,
        (draw p).pr (Pattern U H A (A ∪ B) L) := by
  refine (draw p).cover _ (fun B ↦ Pattern U H A (A ∪ B) L) ?_
  rintro r ⟨hc, hs, hl⟩
  have ht : A ∪ (basin U H A r \ A) = basin U H A r :=
    union_sdiff_of_subset (start_sub _ _ _ _)
  refine ⟨basin U H A r \ A,
    mem_filter.mpr ⟨mem_powerset.mpr (basin_extra _ _ _ _), by rwa [ht]⟩, ?_⟩
  rw [ht]
  exact ⟨hc, rfl, hl⟩

theorem size_moment (h : Meetings p U d) (hh : H ⊆ U) (ha : A ⊆ U)
    (hl : L ⊆ U \ H) (s : ℕ) (z : ℝ) :
    let u := meetProb (U.card - 1) d s
    (draw p).pr (AtSize U H A L s) ≤ (draw p).pr (Cell (actual n) U H) *
      (u ^ 2) ^ L.card * exp (-z * (s - A.card)) *
        (u * exp z + (1 - u)) ^ (H \ A).card := by
  intro u
  have hu : 0 ≤ u := meet_nonneg _ _ _
  have hu' : 0 ≤ 1 - u := sub_nonneg.mpr (meet_le_one h.width _)
  have hc := (draw p).nonneg (Cell (actual n) U H)
  rw [← subset_moment, mul_sum]
  refine (cover_size _ _ _ _ _ _).trans ((sum_le_sum ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ ?_)))
  · intro B hm
    obtain ⟨hb, hs⟩ := mem_filter.mp hm
    have ht := mem_powerset.mp hb
    have he := pattern_le h hh ha ht hl (T := A ∪ B) rfl
    dsimp only at he
    rw [hs] at he
    refine he.trans_eq ?_
    have hg : Disjoint A B := disjoint_left.mpr fun _ hi hj ↦ (mem_sdiff.mp (ht hj)).2 hi
    have hB : (s : ℝ) - A.card = B.card := by
      rw [← hs, card_union_of_disjoint hg, Nat.cast_add, add_sub_cancel_left]
    rw [hB, neg_mul, exp_neg]
    have hz := (exp_pos (z * B.card)).ne'
    field_simp
    unfold u
    ring
  · positivity

theorem size_plain (h : Meetings p U d) (hh : H ⊆ U) (ha : A ⊆ U)
    (hl : L ⊆ U \ H) (s : ℕ) :
    (draw p).pr (AtSize U H A L s) ≤ (draw p).pr (Cell (actual n) U H) *
      (meetProb (U.card - 1) d s ^ 2) ^ L.card := by
  simpa using size_moment h hh ha hl s 0

end

end

end Papers.arxiv_2611_05981.CoreLaw
