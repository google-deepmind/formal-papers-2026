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

public import Papers.arxiv_2611_05981.PinMean
import PaperLib.InformationTheory.KullbackLeibler.ConditionalPinsker

/-!
# Total variation and the finite Pinsker bound
-/

namespace Papers.arxiv_2611_05981.Pinning

public section

noncomputable section

open Finset Real CoreLaw

open InformationTheory

variable {A : Type} [Fintype A]

/-- Total variation of two finite probability laws. -/
@[expose] def tv (p q : CoreLaw.Dist A) : ℝ := (∑ x, |p.wt x - q.wt x|) / 2

theorem tv_nonneg (p q : CoreLaw.Dist A) : 0 ≤ tv p q :=
  div_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)

/-- Relative entropy, used under absolute continuity. -/
@[expose] def kl (p q : CoreLaw.Dist A) :=
  E p fun x ↦ log (p.wt x) - log (q.wt x)

private theorem kl_scalar {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b = 0 → a = 0) :
    b * klFun (a / b) = a * (log a - log b) - a + b := by
  rcases hb.eq_or_lt with hb|hb
  · simp [← hb, h hb.symm]
  rcases ha.eq_or_lt with ha|ha
  · simp [← ha, klFun]
  rw [klFun, log_div ha.ne' hb.ne']
  field_simp
  ring

theorem pinsker (p q : CoreLaw.Dist A) (h : ∀ x, q.wt x = 0 → p.wt x = 0) :
    2 * tv p q ^ 2 ≤ kl p q := by
  let f := fun x ↦ (2 * p.wt x + 4 * q.wt x) / 3
  let g := fun x ↦ q.wt x * klFun (p.wt x / q.wt x)
  have hf : ∑ x, f x = 2 := by
    unfold f
    rw [← sum_div, sum_add_distrib, ← mul_sum, ← mul_sum, p.total, q.total]
    norm_num
  have hg : ∑ x, g x = kl p q := by
    simp only [g, kl_scalar (p.pos _) (q.pos _) (h _), sum_add_distrib, sum_sub_distrib,
      p.total, q.total, kl, E, sub_add_cancel]
  have hb := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (f := f) (g := g)
    (r := fun x ↦ |p.wt x - q.wt x|)
    (fun x _ ↦ div_nonneg (add_nonneg (mul_nonneg (by norm_num) (p.pos x))
      (mul_nonneg (by norm_num) (q.pos x))) (by norm_num))
    (fun x _ ↦ mul_nonneg (q.pos x) (klFun_nonneg (div_nonneg (p.pos x) (q.pos x))))
    (fun x _ ↦ by
      rw [sq_abs]
      unfold f g
      linarith only [three_mul_sq_sub_le_perspective_klFun (p.pos x) (q.pos x) (h x)])
  rw [hf, hg] at hb
  unfold tv
  linarith only [hb]

end

end

end Papers.arxiv_2611_05981.Pinning
