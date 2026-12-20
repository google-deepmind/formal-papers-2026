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

public import Papers.arxiv_2611_05981.UpdateTelescoping

/-!
# Stability of a posterior test at a vanishing total weight
-/

namespace Papers.arxiv_2611_05981.Comparison

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

variable {x y a b : ℝ} {φ : ℝ → ℝ}

/-- A normalized test for the dual Lipschitz distance on the closed unit interval. -/
structure UnitTest (φ : ℝ → ℝ) : Prop where
  zero : φ 0 = 0
  lip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |φ x - φ y| ≤ |x - y|

theorem UnitTest.bound (h : UnitTest φ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : |φ x| ≤ 1 := by
  have hh := h.lip _ hx 0 ⟨le_rfl, zero_le_one⟩
  rw [h.zero, sub_zero, sub_zero, abs_of_nonneg hx.1] at hh
  exact hh.trans hx.2

theorem perspective (h : UnitTest φ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (a b : ℝ) :
    |a * φ x - b * φ y| ≤
      2 * (|a * (1 - x) - b * (1 - y)| + |a * x - b * y|) := by
  have h₁ : |(a - b) * φ x| ≤ |a * (1 - x) - b * (1 - y)| + |a * x - b * y| := by
    rw [abs_mul]
    apply le_trans (mul_le_of_le_one_right (abs_nonneg _) (h.bound hx))
    nth_rw 1 [show a - b = a * (1 - x) - b * (1 - y) + (a * x - b * y) by ring]
    exact abs_add_le _ _
  have h₂ : |b * (φ x - φ y)| ≤ |a * (1 - x) - b * (1 - y)| + |a * x - b * y| := by
    rw [abs_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (h.lip _ hx _ hy) (abs_nonneg _))
    rw [← abs_mul, show b * (x - y) =
        -(a * (1 - x) - b * (1 - y)) * x + (a * x - b * y) * (1 - x) by ring]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hx.1, abs_of_nonneg (sub_nonneg.mpr hx.2)]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hx.2)
      (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ hx.1))
  rw [show a * φ x - b * φ y = (a - b) * φ x + b * (φ x - φ y) by ring, two_mul]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

variable {A : Type} {d N : ℕ} {p q : A → ℝ}

theorem density_test (h : UnitTest φ) (hp : ∀ a, p a ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ a, q a ∈ Set.Icc (0 : ℝ) 1) (L : ℝ) (x : Fin N → Row A d) :
    |density L p x * φ (root p x) - density L q x * φ (root q x)| ≤
      exp L * ∑ b, |weight b (array p x) (labels x) - weight b (array q x) (labels x)| := by
  have ht := perspective h (root_mem hp x) (root_mem hq x) (F p x) (F q x)
  have he {r : A → ℝ} (hr : ∀ a, r a ∈ Set.Icc (0 : ℝ) 1) :
      F r x * (1 - root r x) = weight false (array r x) (labels x) :=
    weight_eq (labels x) (fun _ _ ↦ hr _) false
  rw [he hp, he hq, root_weight hp, root_weight hq, add_comm] at ht
  rw [density, density, mul_assoc, mul_assoc, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ exp L / 2), Fintype.sum_bool]
  linarith only [mul_le_mul_of_nonneg_left ht (exp_pos L).le]

end

end

end Papers.arxiv_2611_05981.Comparison
