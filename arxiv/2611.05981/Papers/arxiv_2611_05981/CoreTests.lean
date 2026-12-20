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

public import Papers.arxiv_2611_05981.CoreBasin
public import Papers.arxiv_2611_05981.CoreMeeting

/-!
# Testing rows conditional on a core and its single vertices
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

open scoped NNReal

variable {n d k : ℕ} {U V T H : Finset (Fin n)} {v : Fin n}
  {r : Fin n → Row n}
  {A B L S : Finset (Fin n)}
  {p : Fin n → Dist (Row n)} {J : Finset (Fin n)}

/-- The only two row estimates needed for the gap proof. They hold
for the original Poisson sample and also for fixed positive row lengths
with independent uniform marks in the core. -/
structure Meetings (p : Fin n → Dist (Row n)) (U : Finset (Fin n)) (d : ℕ) : Prop where
  width : d ≤ U.card - 1
  one : ∀ v ∈ U, ∀ T : Finset (Fin n),
    (p v).pr (fun y ↦ y.degree (U.erase v) = 1 ∧ Meets U T v y) =
      (p v).pr (fun y ↦ y.degree (U.erase v) = 1) *
        meetProb (U.card - 1) d (U.erase v ∩ T).card
  two : ∀ v ∈ U, ∀ T : Finset (Fin n),
    (p v).pr (fun y ↦ y.degree (U.erase v) = 2 ∧ Meets U T v y) ≤
      (p v).pr (fun y ↦ y.degree (U.erase v) = 2) *
        meetProb (U.card - 1) d (U.erase v ∩ T).card ^ 2

theorem source_meetings (h : d + 1 ≤ n) (a : ℝ≥0) (hd : d ≤ U.card - 1) :
    Meetings (source h a) U d := by
  refine ⟨hd, ?_, ?_⟩
  · intro v hv T
    rw [← card_erase_of_mem hv] at hd ⊢
    exact meet_single h a (erase_subset_erase _ (subset_univ _)) hd T
  · intro v hv T
    rw [← card_erase_of_mem hv] at hd ⊢
    exact meet_multi h a (erase_subset_erase _ (subset_univ _)) hd T

theorem Meetings.miss (h : Meetings p U d) (hv : v ∈ U) (ht : T ⊆ U) (hn : v ∉ T) :
    (p v).pr (fun y ↦ y.degree (U.erase v) = 1 ∧ ¬Meets U T v y) =
      (p v).pr (fun y ↦ y.degree (U.erase v) = 1) * (1 - meetProb (U.card - 1) d T.card) := by
  have hx : T ⊆ U.erase v := subset_erase.mpr ⟨ht, hn⟩
  have he := (p v).split (fun y ↦ y.degree (U.erase v) = 1) (Meets U T v)
  rw [h.one v hv T, inter_eq_right.mpr hx] at he
  rw [mul_sub, mul_one, eq_sub_iff_add_eq, add_comm]
  exact he.symm

/-- Single rows of J report exactly the hits in B. The heavy rows in L
must meet the test set with every one of their clauses. -/
@[expose] def test (U H T J B L : Finset (Fin n)) (v : Fin n) (y : Row n) :=
  category H v (y.degree (U.erase v)) ∧
    (v ∈ J → (Meets U T v y ↔ v ∈ B)) ∧ (v ∈ L → Meets U T v y)

/-- Multiplicative price of those tests at a given row. -/
@[expose] def fee (J B L : Finset (Fin n)) (u : ℝ) (v : Fin n) :=
  (if v ∈ J then if v ∈ B then u else 1 - u else 1) *
    if v ∈ L then u ^ 2 else 1

theorem category_one (hv : v ∈ H) (j : Fin 3) : category H v j ↔ j = 1 := by
  simp only [category, hv, iff_true]
  omega

theorem category_two (hv : v ∉ H) (j : Fin 3) : category H v j ↔ j = 2 := by
  simp only [category, hv, iff_false]
  omega

theorem test_le (h : Meetings p U d) (ht : T ⊆ U) (hj : J ⊆ H)
    (hb : ∀ i ∈ J, i ∈ T → i ∈ B) (hl : L ⊆ U \ H) (hv : v ∈ U) :
    (p v).pr (test U H T J B L v) ≤
      (p v).pr (fun y ↦ category H v (y.degree (U.erase v))) *
        fee J B L (meetProb (U.card - 1) d T.card) v := by
  unfold test
  have hc := meet_mono (U.card - 1) d (card_le_card
    (show U.erase v ∩ T ⊆ T from inter_subset_right))
  by_cases hJ : v ∈ J
  · have hh := hj hJ
    have hL : v ∉ L := fun he ↦ (mem_sdiff.mp (hl he)).2 hh
    by_cases hB : v ∈ B
    · simp only [fee, category_one hh, hJ, hB, hL, ↓reduceIte,
        true_implies, false_implies, iff_true, and_true, mul_one]
      rw [h.one v hv T]
      exact mul_le_mul_of_nonneg_left hc (Dist.nonneg _ _)
    · simp only [fee, category_one hh, hJ, hB, hL, ↓reduceIte,
        true_implies, false_implies, iff_false, and_true, mul_one]
      exact (h.miss hv ht (fun he ↦ hB (hb v hJ he))).le
  · by_cases hL : v ∈ L
    · have hh := (mem_sdiff.mp (hl hL)).2
      simp only [fee, category_two hh, hJ, hL, ↓reduceIte,
        true_implies, false_implies, true_and, one_mul]
      exact (h.two v hv T).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (meet_nonneg _ _ _) hc 2) (Dist.nonneg _ _))
    · simp [fee, hJ, hL]

theorem fee_prod (hj : J ⊆ U) (hb : B ⊆ J) (hl : L ⊆ U) (u : ℝ) :
    ∏ v ∈ U, fee J B L u v =
      (u ^ B.card * (1 - u) ^ (J \ B).card) * (u ^ 2) ^ L.card := by
  unfold fee
  rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem, inter_eq_right.mpr hj,
    inter_eq_right.mpr hl, prod_ite]
  have hg : (J.filter fun i ↦ i ∈ B) = B := by
    ext i
    exact mem_filter.trans ⟨And.right, fun he ↦ ⟨hb he, he⟩⟩
  have hn : (J.filter fun i ↦ i ∉ B) = J \ B := by ext; simp
  rw [hg, hn, prod_const, prod_const, prod_const]

end

end

end Papers.arxiv_2611_05981.CoreLaw
