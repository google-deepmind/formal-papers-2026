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

public import Papers.arxiv_2611_05981.UpdatePerspective

/-!
# Wasserstein stability of the planted update under a finite coupling
-/

namespace Papers.arxiv_2611_05981.Comparison

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

variable {A : Type} [Fintype A] {p q : A → ℝ} {φ : ℝ → ℝ} {d : ℕ} {L : ℝ}

theorem plantAt_lip (μ : CoreLaw.Dist A) (hp : ∀ a, p a ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ a, q a ∈ Set.Icc (0 : ℝ) 1) (h : UnitTest φ) (d N : ℕ) (L : ℝ) :
    |plantAt μ p d L φ N - plantAt μ q d L φ N| ≤
      exp L * (N * keep d ^ (N - 1) * (d * (1 / 2) ^ (d - 1) * E μ (fun a ↦ |p a - q a|))) := by
  rw [plantAt, plantAt, ← E_sub]
  apply le_trans ((abs_E _ _).trans (E_mono fun x _ ↦ density_test h hp hq L x))
  rw [E_mul, E_sum _ _ (fun b x ↦
    |weight b (array p x) (labels x) - weight b (array q x) (labels x)|)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos L).le
  apply le_trans (sum_le_sum fun b _ ↦ weight_difference μ hp hq d N b)
  rw [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]
  exact le_of_eq (by push_cast; ring)

theorem derivative_sum (d : ℕ) (L : ℝ) :
    HasSum (fun N ↦ pois (rate d L) N * (N * keep d ^ (N - 1))) (rate d L * exp (-L)) := by
  refine pois_shift (f := fun N ↦ keep d ^ (N - 1)) ?_
  simpa [keep_rate] using (pois_power (rate d L) (keep d))

theorem lipschitz_sum (h₁ : 0 < d) (L c : ℝ) :
    HasSum (fun N ↦ pois (rate d L) N *
      (exp L * (N * keep d ^ (N - 1) * (d * (1 / 2) ^ (d - 1) * c)))) (4 * d * L * c) := by
  have hs := ((derivative_sum d L).mul_left (exp L)).mul_right (d * (1 / 2) ^ (d - 1) * c)
  have he : exp L * (rate d L * exp (-L)) * (d * (1 / 2) ^ (d - 1) * c) = 4 * d * L * c := by
    rw [mul_left_comm (exp L), ← exp_add, add_neg_cancel, exp_zero, mul_one, rate,
      show d + 1 = d - 1 + 2 by omega, pow_add, div_pow, one_pow]
    field_simp
    ring
  rw [he] at hs
  exact hs.congr_fun fun _ ↦ by ring

/-- Lemma 6.4(ii) in coupling form. Any finite input coupling works and the test can be
any normalized 1-Lipschitz function on the closed unit interval. -/
theorem plant_lip (μ : CoreLaw.Dist A) (hp : ∀ a, p a ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ a, q a ∈ Set.Icc (0 : ℝ) 1) (h₁ : 0 < d) (hL : 0 ≤ L) (h : UnitTest φ) :
    |plant μ p d L φ - plant μ q d L φ| ≤ 4 * d * L * E μ (fun a ↦ |p a - q a|) := by
  refine poisson_abs (rate_nonneg d hL) (f := fun N ↦ plantAt μ p d L φ N - plantAt μ q d L φ N)
    ?_ (lipschitz_sum h₁ L _) (fun N ↦ plantAt_lip μ hp hq h d N L)
  exact ((plant_sum μ hp d hL (fun _ hx ↦ h.bound hx)).sub
    (plant_sum μ hq d hL (fun _ hx ↦ h.bound hx))).congr_fun fun _ ↦ by rw [mul_sub]

end

end

end Papers.arxiv_2611_05981.Comparison
