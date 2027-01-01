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

public import Papers.arxiv_2611_05981.OrdinaryStar

/-!
# Fixed-degree Hellinger comparison for a finite input law
-/

namespace Papers.arxiv_2611_05981.Ordinary

public section

noncomputable section

open Finset Real Pinning TreeUpdate

variable {A : Type} {N d : ℕ} {p q : A → ℝ} {v : ℝ}

theorem ratio_product (b : Bool) (x : Fin N → Row A d) :
    weight b (array p x) (labels x) / weight b (array q x) (labels x) =
      ∏ j, active b (flip p) (flip q) (x j) := by
  rw [weight, weight, ← prod_div_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  by_cases h : (x j).2 = b
  · simp only [active, h, ↓reduceIte, factor, labels, array, values, ratio, risk, flip]
  simp [active, h, factor, labels]

/-- One term in the normalized weight discrepancy, retaining its clause data. -/
@[expose] def term (p q : A → ℝ) (x : Fin N → Row A d) (b : Bool) :=
  gap (weight b (array p x) (labels x)) (weight b (array q x) (labels x)) /
    normalizer (array q x) (labels x)

theorem term_bound (h₁ : 0 < d) (hq : ∀ a, q a ∈ Set.Ioo (0 : ℝ) 1)
    (b : Bool) (x : Fin N → Row A d) :
    term p q x b ≤ gap (∏ j, active b (flip p) (flip q) (x j)) 1 := by
  have hw (b : Bool) := weight_pos h₁ b (array q x) (labels x) (fun _ _ ↦ hq _)
  have hf : 0 < normalizer (array q x) (labels x) := add_pos (hw _) (hw _)
  have hg : weight b (array q x) (labels x) ≤ normalizer (array q x) (labels x) := by
    cases b
    · exact le_add_of_nonneg_right (hw _).le
    · exact le_add_of_nonneg_left (hw _).le
  rw [term, ← ratio_product b x, div_le_iff₀ hf, mul_comm _ (normalizer _ _)]
  apply le_trans _ (mul_le_mul_of_nonneg_right hg (gap_nonneg _ _))
  rw [← gap_mul (hw b).le, mul_div_cancel₀ _ (hw b).ne', mul_one]

variable [Fintype A] {μ : CoreLaw.Dist A}

/-- Lemma 6.5 at fixed degree, averaged over all child samples and signs. -/
theorem fixed_degree (h₂ : 2 ≤ d) (N : ℕ) (hp : ∀ a, p a ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ a, q a ∈ Set.Ioo (0 : ℝ) 1) (hG : E μ (fun a ↦ G (q a)) ≤ 4)
    (hv : v ∈ Set.Icc (0 : ℝ) (1 / 6)) (hV : v ≤ E μ (fun a ↦ p a * (1 - p a))) :
    E (iid (row μ d) N) (fun x ↦ weightGap (array p x) (array q x) (labels x) /
      normalizer (array q x) (labels x)) ≤ coeff d v N * E μ (fun a ↦ hd (p a) (q a)) := by
  let h := regular_flip hp hq hG hv hV
  have he : E (pair μ fair) (fun z ↦ hd (flip p z) (flip q z)) =
      E μ (fun a ↦ hd (p a) (q a)) := by simp only [flip, hd_signed, E_pair, E_const]
  simp only [weightGap, sum_div]
  change E (iid (row μ d) N) (fun x ↦ ∑ b, term p q x b) ≤ _
  rw [E_sum (iid (row μ d) N) _ (fun b x ↦ term p q x b)]
  apply le_trans (sum_le_sum fun b _ ↦ le_trans
    (E_mono fun x _ ↦ term_bound (p := p) (by omega : 0 < d) hq b x) (h.product_cost h₂ N b))
  rw [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, he, coeff]
  exact le_of_eq (by push_cast; ring)

end

end

end Papers.arxiv_2611_05981.Ordinary
