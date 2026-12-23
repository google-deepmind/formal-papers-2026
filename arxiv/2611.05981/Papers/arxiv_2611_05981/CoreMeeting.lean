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

public import Papers.arxiv_2611_05981.CoreHit
import Mathlib.Tactic.Ring

/-!
# One and two mandatory meetings in a row
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

open PoissonSupport SoftField Augmentation Neighborhood
open MeasureTheory
open scoped NNReal ENNReal

variable {n d k : ℕ} {U V T H : Finset (Fin n)} {v : Fin n}
  {r : Fin n → Row n}
  {a : ℝ≥0} {h : d + 1 ≤ n}

theorem meet_law (h : d + 1 ≤ n) (a : ℝ≥0) (hu : U ⊆ univ.erase v)
    (hd : d ≤ U.card) (T : Finset (Fin n)) (P : Fin 3 → Prop) :
    (source h a v).pr (fun y ↦ P (y.degree U) ∧ y.degree (U \ T) = 0) =
      ∑' j, term (mean n d a U.card) (mean n d a U.card) (fun j ↦ P (cap j)) j *
        meetProb U.card d (U ∩ T).card ^ j := by
  rw [hit_law h a hu sdiff_subset P, card_sdiff, inter_comm T U, mean_diff hd]
  refine tsum_congr fun j ↦ ?_
  rw [term, term, mul_pow]
  ring

theorem meet_single (h : d + 1 ≤ n) (a : ℝ≥0) (hu : U ⊆ univ.erase v)
    (hd : d ≤ U.card) (T : Finset (Fin n)) :
    (source h a v).pr (fun y ↦ y.degree U = 1 ∧ y.degree (U \ T) = 0) =
      (source h a v).pr (fun y ↦ y.degree U = 1) * meetProb U.card d (U ∩ T).card := by
  rw [meet_law h a hu hd T (· = 1), capped_law h a hu (· = 1), ← tsum_mul_right]
  refine tsum_congr fun j ↦ ?_
  by_cases hj : j = 1
  · rw [hj, pow_one]
  · simp [term, cap_one, hj]

theorem miss_single (h : d + 1 ≤ n) (a : ℝ≥0) (hu : U ⊆ univ.erase v)
    (hd : d ≤ U.card) (T : Finset (Fin n)) :
    (source h a v).pr (fun y ↦ y.degree U = 1 ∧ y.degree (U \ T) ≠ 0) =
      (source h a v).pr (fun y ↦ y.degree U = 1) * (1 - meetProb U.card d (U ∩ T).card) := by
  have he := (source h a v).split (fun y ↦ y.degree U = 1) (fun y ↦ y.degree (U \ T) = 0)
  rw [meet_single h a hu hd T] at he
  rw [mul_sub, mul_one, eq_sub_iff_add_eq, add_comm]
  exact he.symm

theorem meet_multi (h : d + 1 ≤ n) (a : ℝ≥0) (hu : U ⊆ univ.erase v)
    (hd : d ≤ U.card) (T : Finset (Fin n)) :
    (source h a v).pr (fun y ↦ y.degree U = 2 ∧ y.degree (U \ T) = 0) ≤
      (source h a v).pr (fun y ↦ y.degree U = 2) * meetProb U.card d (U ∩ T).card ^ 2 := by
  rw [meet_law h a hu hd T (· = 2), capped_law h a hu (· = 2), ← tsum_mul_right]
  have hs := (terms_sum (mean n d a U.card) (mean_nonneg n d a U.card)
    (fun j ↦ cap j = 2)).mul_right (meetProb U.card d (U ∩ T).card ^ 2)
  have hn := meet_nonneg U.card d (U ∩ T).card
  have hp (j : ℕ) := term_nonneg (mean n d a U.card) (mean_nonneg n d a U.card)
    (fun j ↦ cap j = 2) j
  have hl (j : ℕ) :
      term (mean n d a U.card) (mean n d a U.card) (fun j ↦ cap j = 2) j *
          meetProb U.card d (U ∩ T).card ^ j ≤
        term (mean n d a U.card) (mean n d a U.card) (fun j ↦ cap j = 2) j *
          meetProb U.card d (U ∩ T).card ^ 2 := by
    by_cases hj : 2 ≤ j
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hn (meet_le_one hd _) hj) (hp j)
    · simp [term, cap_two, hj]
  exact (Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hp j) (pow_nonneg hn j)) hl hs).tsum_le_tsum
    hl hs

end

end

end Papers.arxiv_2611_05981.CoreLaw
