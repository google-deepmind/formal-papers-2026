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

public import Papers.arxiv_2611_05981.UpdateDecay

/-!
# Stability of products with matching mean factors
-/

namespace Papers.arxiv_2611_05981.Comparison

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

variable {A : Type} [Fintype A] {p q : A → ℝ} {μ : CoreLaw.Dist A} {m : ℝ}

theorem product_difference (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hl : E μ p = m) (hr : E μ q = m) (n : ℕ) :
    E (iid μ n) (fun x ↦ |(∏ i, p (x i)) - (∏ i, q (x i))|) ≤
      n * m ^ (n - 1) * E μ (fun a ↦ |p a - q a|) := by
  let f := fun (i : Fin n) (x : Fin n → A) ↦
    |p (x i) - q (x i)| * ∏ j ∈ univ.erase i, hybrid (fun _ ↦ p) (fun _ ↦ q) i.val j (x j)
  have he (i : Fin n) : E (iid μ n) (f i) = E μ (fun a ↦ |p a - q a|) * m ^ (n - 1) := by
    unfold f
    rw [prod_expectation μ (hybrid (fun _ ↦ p) (fun _ ↦ q) i.val) (fun a ↦ |p a - q a|)]
    have h (j : Fin n) : E μ (hybrid (fun _ ↦ p) (fun _ ↦ q) i.val j) = m := by
      unfold hybrid
      split <;> assumption
    simp [h]
  calc
    _ ≤ E (iid μ n) (fun x ↦ ∑ i, f i x) := by
      refine E_mono fun x _ ↦ ?_
      rw [telescoping (fun y ↦ ∏ j, y j) (fun i ↦ p (x i)) (fun i ↦ q (x i))]
      refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun i _ ↦ ?_)
      have hs := hybrid_step (fun j ↦ p (x j)) (fun j ↦ q (x j)) i
      have hn : 0 ≤ ∏ j ∈ univ.erase i,
          hybrid (fun j ↦ p (x j)) (fun j ↦ q (x j)) i.val j :=
        prod_nonneg fun j _ ↦ ite_nonneg (hp (x j)) (hq (x j))
      rw [hs.1, hs.2, ← sub_mul, abs_mul, abs_of_nonneg hn]
      unfold f
      congr 1
      refine prod_congr rfl fun j _ ↦ ?_
      unfold hybrid
      split <;> rfl
    _ = _ := by
      rw [E_sum _ _ f]
      simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

theorem risk_difference (μ : CoreLaw.Dist A) (hp : ∀ a, p a ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ a, q a ∈ Set.Icc (0 : ℝ) 1) (d : ℕ) :
    E (iid (pair μ fair) d)
      (fun x ↦ |risk (Ordinary.flip p) x - risk (Ordinary.flip q) x|) ≤
      d * (1 / 2) ^ (d - 1) * E μ (fun a ↦ |p a - q a|) := by
  have he : E (pair μ fair) (fun z ↦ |Ordinary.flip p z - Ordinary.flip q z|) =
      E μ (fun a ↦ |p a - q a|) := by
    rw [E_pair]
    refine E_congr fun a _ ↦ ?_
    rw [E_fair]
    simp only [Ordinary.flip, signed, Bool.false_eq_true, ↓reduceIte, sub_sub_sub_cancel_left]
    rw [abs_sub_comm (q a), add_self_div_two]
  rw [← he]
  exact product_difference (p := Ordinary.flip p) (q := Ordinary.flip q)
    (fun z ↦ (signed_mem (hp z.1) z.2).1)
    (fun z ↦ (signed_mem (hq z.1) z.2).1) (flip_first μ p) (flip_first μ q) d

theorem row_difference (μ : CoreLaw.Dist A) (hp : ∀ a, p a ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ a, q a ∈ Set.Icc (0 : ℝ) 1) (d : ℕ) (b : Bool) :
    E (row μ d) (fun x ↦ |rowFactor p b x - rowFactor q b x|) ≤
      (1 / 2) * (d * (1 / 2) ^ (d - 1) * E μ (fun a ↦ |p a - q a|)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (risk_difference μ hp hq d) (by norm_num))
  rw [row, E_pair, ← E_mul]
  refine E_mono fun x _ ↦ ?_
  cases b <;> simp [E_fair, rowFactor, abs_sub_comm (risk (Ordinary.flip q) x)] <;> linarith

omit [Fintype A] in
theorem row_nonneg {d : ℕ} (hp : ∀ a, p a ∈ Set.Icc (0 : ℝ) 1)
    (b : Bool) (x : Row A d) : 0 ≤ rowFactor p b x :=
  ite_nonneg (sub_nonneg.mpr (risk_bounds x.1
    (show ∀ z : A × Bool, Ordinary.flip p z ∈ Set.Icc (0 : ℝ) 1 from
      fun _ ↦ signed_mem (hp _) _)).2) zero_le_one

theorem weight_difference (μ : CoreLaw.Dist A) (hp : ∀ a, p a ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ a, q a ∈ Set.Icc (0 : ℝ) 1) (d N : ℕ) (b : Bool) :
    E (iid (row μ d) N) (fun x ↦
      |weight b (array p x) (labels x) - weight b (array q x) (labels x)|) ≤
      N * keep d ^ (N - 1) *
        (1 / 2 * (d * (1 / 2) ^ (d - 1) * E μ (fun a ↦ |p a - q a|))) := by
  have ht := product_difference (row_nonneg hp b) (row_nonneg hq b)
    (row_first μ p d b) (row_first μ q d b) N
  exact ht.trans (mul_le_mul_of_nonneg_left (row_difference μ hp hq d b)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (keep_bounds d).1 _)))

end

end

end Papers.arxiv_2611_05981.Comparison
