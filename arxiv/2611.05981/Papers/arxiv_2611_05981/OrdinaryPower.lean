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

public import Papers.arxiv_2611_05981.OrdinaryRatio

/-!
# Propagation of the ratio error through a product
-/

namespace Papers.arxiv_2611_05981.Ordinary

public section

noncomputable section

open Finset Real Pinning TreeUpdate

variable {A : Type} [Fintype A] {μ : CoreLaw.Dist A} {r : A → ℝ} {x z : ℝ}

theorem exp_remainder (hz : 0 ≤ z) (hx : x ≤ z) :
    exp x ≤ 1 + x + x ^ 2 * exp z := by
  have ha : exp x - 1 ≤ x * exp x := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
    rw [← exp_add, neg_add_cancel, exp_zero] at h
    linarith
  have hb : x * (exp x - 1) ≤ x ^ 2 * exp z := by
    rcases le_total 0 x with he|he
    · have h := mul_le_mul_of_nonneg_left (ha.trans
        (mul_le_mul_of_nonneg_left (exp_monotone hx) he)) he
      rwa [← mul_assoc, ← sq] at h
    have h := mul_le_mul_of_nonpos_left (add_one_le_exp x) he
    linarith only [h, mul_le_mul_of_nonneg_left (one_le_exp hz) (sq_nonneg x)]
  linarith only [ha, hb]

theorem power_remainder (hx : 0 ≤ x) (hz : 0 ≤ z) (hu : x - 1 ≤ z) (N : ℕ) :
    x ^ N ≤ 1 + N * (x - 1) + N ^ 2 * (x - 1) ^ 2 * exp (N * z) := by
  have he : x ≤ exp (x - 1) := by linarith only [add_one_le_exp (x - 1)]
  have h := pow_le_pow_left₀ hx he N
  rw [← exp_nat_mul] at h
  rw [← mul_pow]
  exact h.trans (exp_remainder (by positivity) (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg N)))

theorem err_eq (μ : CoreLaw.Dist A) (hr : ∀ x, 0 ≤ r x) :
    err μ r = E μ r + 1 - 2 * E μ (fun x ↦ √(r x)) := by
  simp only [err, gap_linear (hr _) zero_le_one, sqrt_one, mul_one, E_add, E_sub, E_mul, E_const]

theorem err_product (μ : CoreLaw.Dist A) (hr : ∀ x, 0 ≤ r x)
    (hz : 0 ≤ z) (hu : E μ r - 1 ≤ z) (N : ℕ) :
    err (iid μ N) (fun x ↦ ∏ i, r (x i)) ≤
      N * err μ r + N ^ 2 * (E μ r - 1) ^ 2 * exp (N * z) := by
  have hm := E_nonneg (p := μ) (f := r) fun a _ ↦ hr a
  have hs : 0 ≤ E μ (fun x ↦ √(r x)) := E_nonneg fun _ _ ↦ sqrt_nonneg _
  have he := one_add_mul_le_pow (a := E μ (fun x ↦ √(r x)) - 1) (by linarith) N
  rw [add_sub_cancel] at he
  rw [err_eq _ (fun x ↦ prod_nonneg fun i _ ↦ hr (x i)), E_product, err_eq _ hr]
  simp only [sqrt_prod _ (fun i _ ↦ hr _)]
  rw [E_product μ (fun a ↦ √(r a))]
  linarith only [power_remainder hm hz hu N, he]

theorem err_pair (μ : CoreLaw.Dist A) (r : A → ℝ) (b : Bool) :
    err (pair μ fair) (fun x ↦ if x.2 = b then r x.1 else 1) = err μ r / 2 := by
  rw [err, E_pair, err, div_eq_inv_mul, ← E_mul]
  refine E_congr fun a _ ↦ ?_
  cases b <;> simp [E_fair, gap, div_eq_inv_mul]

theorem mean_pair (μ : CoreLaw.Dist A) (r : A → ℝ) (b : Bool) :
    E (pair μ fair) (fun x ↦ if x.2 = b then r x.1 else 1) - 1 = (E μ r - 1) / 2 := by
  rw [E_pair, ← E_const μ 1, ← E_sub, ← E_sub, div_eq_inv_mul, ← E_mul]
  refine E_congr fun a _ ↦ ?_
  cases b <;> simp [E_fair, E_const] <;> ring

end

end

end Papers.arxiv_2611_05981.Ordinary
