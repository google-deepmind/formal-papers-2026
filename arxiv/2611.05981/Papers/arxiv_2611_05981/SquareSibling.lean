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

public import Papers.arxiv_2611_05981.SquareMinorize

/-!
# The single unfrozen child contribution to the generator
-/

namespace Papers.arxiv_2611_05981.Square

public section

noncomputable section

open Finset Real Pinning

open SoftField Comparison Ordinary TreeUpdate

variable {A : Type} [Fintype A] {μ : CoreLaw.Dist A} {p : A → ℝ} {c s : ℝ}
  {U : Law} {P : Params}

theorem rate_hard (P : Params) (U : Law) :
    rate P.d P.rate / 2 * (P.d * hard P U ^ (P.d - 1)) = 2 * P.S * P.siblings U := by
  rw [hard, div_eq_mul_one_div (1 - U.u / P.S) 2, mul_pow,
    mul_comm ((1 - U.u / P.S) ^ _), ← mul_assoc (P.d : ℝ), ← mul_assoc,
    rate_times P.degree, Params.siblings, Params.S]

theorem Lower.gen (h : Lower μ p P U c) (hu : Valid P U) (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) (R : Form) (t : ℝ) :
    c * (reference (hu.scale hu.siblings).reg).gen R.field t ≤
      (star μ hp P.d P.pos.le).gen R.field t := by
  rw [reference_gen, star_gen, ← mul_assoc, mul_sum, mul_sum]
  refine sum_le_sum fun b _ ↦ ?_
  have ih := (h.sign hu.reg).product hu hc (fun x ↦ signed_mem (hp x.1) x.2) (flip_first μ p)
    (R.clause b t) P.d
  have ht := mul_le_mul_of_nonneg_left ih (div_nonneg (rate_nonneg P.d P.pos.le)
    (by norm_num : (0 : ℝ) ≤ 2))
  rw [← mul_assoc, rate_hard] at ht
  rw [Form.eval_scale]
  apply le_of_mul_le_mul_left _ P.S_pos
  linarith only [ht]

theorem Form.clause_le (R : Form) (b : Bool) (t : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (R.clause b t).test s ≤ s * R.field t := by
  have h₀ := (exp_pos (-t)).le
  have h₁ := (exp_pos t).le
  have h := sub_nonneg.mpr hs.2
  have h' := sub_le_self (1 : ℝ) hs.1
  cases b
  · rw [R.clause_zero, Form.field]
    linarith only [R.mono (mul_nonneg h h₀) h₁ (mul_le_of_le_one_left h₀ h') le_rfl]
  rw [R.clause_one, Form.field]
  linarith only [R.mono h₀ (mul_nonneg h h₁) le_rfl (mul_le_of_le_one_left h₁ h')]

theorem clause_eval_le (hu : Regular U) (R : Form) (b : Bool) (t : ℝ) :
    (R.clause b t).eval U ≤ U.u / 2 * R.field t := by
  refine hasSum_le (fun i ↦ ?_) ((R.clause b t).eval_sum hu).hasSum
    ((mass_mean hu).mul_right (R.field t))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (R.clause_le b t (q_mem _)) (mass_nonneg hu i)

theorem sibling_gen_le (hu : Valid P U) (R : Form) (t : ℝ) :
    (reference (hu.scale hu.siblings).reg).gen R.field t ≤ 2 * P.rate * R.field t := by
  rw [reference_gen, Fintype.sum_bool]
  have ht := (hu.scale hu.siblings).reg
  have hh := add_le_add (clause_eval_le ht R true t) (clause_eval_le ht R false t)
  rw [Law.scale_u] at hh
  linarith only [hh, mul_le_mul_of_nonneg_right hu.single_free (R.field_probe.nonneg t)]

end

end

end Papers.arxiv_2611_05981.Square
