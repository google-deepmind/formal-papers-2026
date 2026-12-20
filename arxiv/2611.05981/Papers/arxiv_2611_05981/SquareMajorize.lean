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

public import Papers.arxiv_2611_05981.SquareAction

/-!
# A one-sided comparison for a finite posterior
-/

namespace Papers.arxiv_2611_05981.Square

public section

noncomputable section

open Finset Real Pinning

open SoftField Comparison Ordinary TreeUpdate

variable {A : Type} [Fintype A] {μ : CoreLaw.Dist A} {p : A → ℝ} {d : ℕ} {L : ℝ}
  {U : Law} {S : ℝ}

theorem sign_average (μ : CoreLaw.Dist A) (p : A → ℝ) (R : Form) :
    E (pair μ fair) (fun z ↦ R.test (Ordinary.flip p z)) =
      (1 / 2) * (E μ (fun a ↦ R.test (p a)) + E μ (fun a ↦ R.swap.test (p a))) := by
  rw [E_pair, ← E_add, ← E_mul]
  refine E_congr fun a _ ↦ ?_
  rw [E_fair]
  simp only [Ordinary.flip, signed, Form.swap_test, Bool.false_eq_true, ↓reduceIte]
  ring

/-- The scaled law of the posterior is bounded above in the square-root order. -/
@[expose] def Upper (μ : CoreLaw.Dist A) (p : A → ℝ) (S : ℝ) (U : Law) :=
  ∀ R : Form, S * E μ (fun a ↦ R.test (p a)) ≤ R.eval U

theorem Upper.sign (h : Upper μ p S U) (hu : Regular U) :
    Upper (pair μ fair) (Ordinary.flip p) S U := by
  intro R
  rw [sign_average]
  have hf := h R.swap
  rw [Form.eval_swap _ hu] at hf
  linarith only [hf, h R]

theorem rate_times (h₁ : 0 < d) (L : ℝ) :
    rate d L / 2 * (d * (1 / 2) ^ (d - 1)) = 2 * (d * L) := by
  rw [rate, show d + 1 = d - 1 + 2 by omega, pow_add, div_pow, one_pow]
  field_simp

theorem Upper.gen (h : Upper μ p (d * L) U) (hu : Regular U)
    (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) (h₁ : 0 < d) (hL : 0 ≤ L)
    (R : Form) (t : ℝ) :
    (star μ hp d hL).gen R.field t ≤ (reference hu).gen R.field t := by
  rw [star_gen, reference_gen, mul_sum, mul_sum]
  refine sum_le_sum fun b _ ↦ ?_
  have hi := (R.clause_decreasing b t).tuple (pair μ fair)
    (p := Ordinary.flip p) (fun x ↦ signed_mem (hp x.1) x.2) (flip_first μ p) d
  refine (mul_le_mul_of_nonneg_left hi (div_nonneg (rate_nonneg d hL) (by norm_num))).trans ?_
  rw [← mul_assoc, rate_times h₁, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.sign hu (R.clause b t)) (by norm_num)

end

end

end Papers.arxiv_2611_05981.Square
