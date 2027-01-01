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

public import Papers.arxiv_2611_05981.OrdinaryFixed

/-!
# The inverse bias envelope from the two posterior odds
-/

namespace Papers.arxiv_2611_05981.Ordinary

public section

noncomputable section

open Finset Real Pinning TreeUpdate

variable {A : Type} {d N : ℕ} {q : A → ℝ}

/-- Multiplicative contribution of one clause to the odds of the root bit. -/
@[expose] def odds (b : Bool) (q : A → ℝ) (x : (Fin d → A) × Bool) :=
  if x.2 = b then 1 - risk q x.1 else invFactor q x.1

theorem odds_product (b : Bool) (x : Fin N → Row A d) :
    weight b (array q x) (labels x) / weight (!b) (array q x) (labels x) =
      ∏ j, odds b (flip q) (x j) := by
  rw [weight, weight, ← prod_div_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  unfold odds factor labels invFactor risk flip array values
  cases b <;> cases (x j).2 <;> simp

theorem G_odds {p : Fin N → Fin d → ℝ} (h₁ : 0 < d)
    (hp : ∀ j i, p j i ∈ Set.Ioo (0 : ℝ) 1) (s : Fin N → Signs d) :
    G (posterior p s) ≤ 1 + weight false p s / weight true p s +
      weight true p s / weight false p s := by
  have ht := weight_pos h₁ true p s hp
  have hf := weight_pos h₁ false p s hp
  have hn : 0 < normalizer p s := add_pos hf ht
  have he : 1 - posterior p s = weight false p s / normalizer p s := by
    rw [posterior, ite_eq_right hn.ne', one_sub_div hn.ne', normalizer, add_sub_cancel_right]
  rw [G, he, posterior, ite_eq_right hn.ne']
  rcases le_total (weight true p s / normalizer p s) (weight false p s / normalizer p s) with h|h
  · rw [min_eq_left h, inv_div, normalizer, add_div, div_self ht.ne', add_comm _ (1 : ℝ)]
    exact le_add_of_nonneg_right (by positivity)
  rw [min_eq_right h, inv_div, normalizer, add_div, div_self hf.ne']
  exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _

variable [Fintype A] {μ : CoreLaw.Dist A}

theorem odds_mean (h₁ : 0 < d) (hq : ∀ a, q a ∈ Set.Ioo (0 : ℝ) 1) (b : Bool) :
    E (pair (iid μ d) fair) (odds b q) =
      1 + (1 / 2) * E (iid μ d) (fun x ↦ invFactor q x * risk q x ^ 2) := by
  rw [E_pair, ← E_mul, ← E_const (iid μ d) 1, ← E_add]
  refine E_congr fun x _ ↦ ?_
  have hn := (sub_pos.mpr (risk_lt h₁ x hq)).ne'
  rw [E_fair]
  cases b <;> simp only [odds, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, invFactor,
    E_const] <;> field_simp <;> ring

theorem envelope_degree (h₁ : 0 < d) (hq : ∀ a, q a ∈ Set.Ioo (0 : ℝ) 1)
    (hG : E μ (fun a ↦ G (q a)) ≤ 4) (N : ℕ) :
    E (iid (row μ d) N) (fun x ↦ G (posterior (array q x) (labels x))) ≤
      1 + 2 * (1 + 6 * (1 / 3) ^ d) ^ N := by
  have h := regular_flip (fun x ↦ Set.Ioo_subset_Icc_self (hq x)) hq hG
    (v := 0) (by constructor <;> norm_num)
    (E_nonneg fun a _ ↦ mul_nonneg (hq a).1.le (sub_nonneg.mpr (hq a).2.le))
  have ho (b : Bool) :
      E (iid (row μ d) N) (fun x ↦ ∏ i, odds b (flip q) (x i)) ≤
        (1 + 6 * (1 / 3) ^ d) ^ N := by
    rw [E_product, row, odds_mean h₁ h.right]
    have hp : 0 ≤ E (iid (pair μ fair) d)
        (fun x ↦ invFactor (flip q) x * risk (flip q) x ^ 2) :=
      E_nonneg fun x _ ↦ mul_nonneg (inv_nonneg.mpr
        (sub_nonneg.mpr (risk_lt h₁ x h.right).le)) (sq_nonneg _)
    exact pow_le_pow_left₀ (by positivity) (by linarith only [h.inv_sq h₁]) N
  apply le_trans (E_mono (p := iid (row μ d) N) fun x _ ↦
    G_odds (p := array q x) h₁ (fun _ _ ↦ hq _) (labels x))
  rw [E_add, E_add, E_const]
  have hf := ho false
  have ht := ho true
  simp only [← odds_product, Bool.not_false, Bool.not_true] at hf ht
  linarith only [hf, ht]

end

end

end Papers.arxiv_2611_05981.Ordinary
