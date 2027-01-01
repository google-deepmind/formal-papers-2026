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

public import Papers.arxiv_2611_05981.SquareInput

/-!
# Compensated generator for the planted posterior
-/

namespace Papers.arxiv_2611_05981.Square

public section

noncomputable section

open Finset Real Pinning

open Comparison Ordinary TreeUpdate

variable {A : Type} [Fintype A] {p : A → ℝ} {d : ℕ} {L : ℝ}

/-- Probability that the child literals of an incident clause are all false. -/
@[expose] def fail (p : A → ℝ) (x : Row A d) := risk (Ordinary.flip p) x.1

omit [Fintype A] in
theorem fail_mem (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) (x : Row A d) :
    fail p x ∈ Set.Icc (0 : ℝ) 1 :=
  risk_bounds x.1 (fun _ ↦ signed_mem (hp _) _)

/-- Kernel from the child products at the ordinary degree rate. -/
@[expose] def star (μ : CoreLaw.Dist A) (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1)
    (d : ℕ) (hL : 0 ≤ L) :=
  input (row μ d) Prod.snd (fail_mem hp) (rate_nonneg d hL)

theorem star_gen (μ : CoreLaw.Dist A) (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1)
    (d : ℕ) (hL : 0 ≤ L) (R : Form) (t : ℝ) :
    (star μ hp d hL).gen R.field t = rate d L / 2 * ∑ b,
      E (iid (pair μ fair) d) (fun x ↦ (R.clause b t).test (risk (Ordinary.flip p) x)) := by
  rw [star, input_gen, row, E_pair, E_comm, E_fair, Fintype.sum_bool]
  unfold fail
  ring

theorem star_act (μ : CoreLaw.Dist A) (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1)
    (d : ℕ) (hL : 0 ≤ L) (R : Form) :
    plant μ p d L R.test = exp (-L) / 2 * (star μ hp d hL).act R.field 0 := by
  have ht := (input_act (row μ d) Prod.snd (fail_mem hp)
    (rate_nonneg d hL) R).mul_left (exp L / 2)
  have he : rate d L * E (row μ d) (fail p) = 2 * L := by
    unfold row fail
    rw [E_pair]
    simp only [E_const]
    rw [risk_first, rate, pow_succ, div_pow, one_pow]
    field_simp
  rw [he, ← mul_assoc, div_mul_eq_mul_div, ← exp_add, show L + -(2 * L) = -L by ring] at ht
  apply (plant_sum μ hp d hL R.test_bound).unique
  refine ht.congr_fun fun N ↦ ?_
  rw [plantAt, mul_left_comm (exp L / 2), ← E_mul _ (exp L / 2)]
  apply congrArg (fun z ↦ pois (rate d L) N * z)
  refine E_congr fun x _ ↦ ?_
  rw [density, mul_assoc, R.perspective hp x]
  rfl

end

end

end Papers.arxiv_2611_05981.Square
