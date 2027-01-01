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

public import Papers.arxiv_2611_05981.UpdateFactor

/-!
# Moments and concentration of the scaled root weights
-/

namespace Papers.arxiv_2611_05981.Comparison

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

variable {A : Type} [Fintype A]

/-- Reweight the unconditioned star by either root likelihood. -/
@[expose] def likelihood (L : ℝ) (p : A → ℝ) (b : Bool) {d N : ℕ}
    (x : Fin N → Row A d) := exp L * weight b (array p x) (labels x)

/-- The exponent in the second moment of a normalized likelihood. -/
@[expose] def cost (μ : CoreLaw.Dist A) (p : A → ℝ) (d : ℕ) (L : ℝ) :=
  L * (2 * second μ p) ^ d

theorem likelihood_first (μ : CoreLaw.Dist A) (p : A → ℝ) (b : Bool) (d : ℕ) (L : ℝ) :
    HasSum (fun N ↦ pois (rate d L) N * E (iid (row μ d) N) (likelihood L p b)) 1 := by
  have ht := (pois_power (rate d L) (keep d)).mul_left (exp L)
  rw [keep_rate, ← exp_add, add_neg_cancel, exp_zero] at ht
  refine ht.congr_fun fun N ↦ ?_
  unfold likelihood
  rw [E_mul]
  simp only [row_product, E_product, row_first]
  ring

theorem likelihood_second (μ : CoreLaw.Dist A) (p : A → ℝ) (b : Bool) (d : ℕ) (L : ℝ) :
    HasSum (fun N ↦ pois (rate d L) N * E (iid (row μ d) N)
      (fun x ↦ likelihood L p b x ^ 2)) (exp (cost μ p d L)) := by
  have ht := (pois_power (rate d L)
    (1 - (1 / 2) ^ d + 1 / 2 * second μ p ^ d)).mul_left (exp L ^ 2)
  have he : 2 * L + rate d L * (1 - (1 / 2) ^ d + 1 / 2 * second μ p ^ d - 1) =
      cost μ p d L := by
    rw [rate, cost, mul_pow, div_pow, one_pow, pow_succ]
    field_simp
    ring
  rw [sq (exp L), ← exp_add, ← exp_add, ← two_mul, he] at ht
  refine ht.congr_fun fun N ↦ ?_
  simp only [likelihood, row_product, mul_pow, ← prod_pow, E_mul]
  rw [E_product _ (fun x ↦ rowFactor p b x ^ 2), row_second,
    show exp (2 * L) = exp L ^ 2 by rw [two_mul, exp_add, sq]]
  ring

theorem likelihood_error (μ : CoreLaw.Dist A) (p : A → ℝ) (b : Bool) (d : ℕ) (L : ℝ) :
    HasSum (fun N ↦ pois (rate d L) N * E (iid (row μ d) N)
      (fun x ↦ (likelihood L p b x - 1) ^ 2)) (exp (cost μ p d L) - 1) := by
  have h := ((likelihood_second μ p b d L).sub
    ((likelihood_first μ p b d L).mul_left 2)).add (pois_total (rate d L))
  rw [show exp (cost μ p d L) - 2 * 1 + 1 = exp (cost μ p d L) - 1 by ring] at h
  refine h.congr_fun fun N ↦ ?_
  rw [E_sq_shift]
  ring

end

end

end Papers.arxiv_2611_05981.Comparison
