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

public import Papers.arxiv_2611_05981.SquareAttach

/-!
# Tilted shift representation of the planted star
-/

namespace Papers.arxiv_2611_05981.Square

public section

noncomputable section

open Finset Real Pinning

open SoftField

variable {A : Type} [Fintype A] {D : ℝ} {s : A → ℝ}

/-- One signed clause, including the factor obtained by changing to field coordinates. -/
@[expose] def input (μ : CoreLaw.Dist A) (b : A → Bool) (hs : ∀ a, s a ∈ Set.Icc (0 : ℝ) 1)
    (hD : 0 ≤ D) : Kernel where
  Mark := A
  wt a := D * μ.wt a * √(1 - s a)
  jump a := jump (b a) (s a)
  offset := D * E μ (fun a ↦ 1 - s a)
  pos a := mul_nonneg (mul_nonneg hD (μ.pos a)) (sqrt_nonneg _)
  finite := (hasSum_fintype _).summable
  nonneg := mul_nonneg hD (E_nonneg fun a _ ↦ sub_nonneg.mpr (hs a).2)

theorem input_gen (μ : CoreLaw.Dist A) (b : A → Bool) (hs : ∀ a, s a ∈ Set.Icc (0 : ℝ) 1)
    (hD : 0 ≤ D) (R : Form) (t : ℝ) :
    (input μ b hs hD).gen R.field t = D * E μ (fun a ↦ (R.clause (b a) t).test (s a)) := by
  simp only [Kernel.gen, input, applyShifts, tsum_fintype, E, mul_sum, sum_mul, ← sum_sub_distrib]
  exact sum_congr rfl fun a _ ↦ by rw [R.clause_shift (hs a)]; ring

/-- Homogeneous test of the two root weights. -/
@[expose] def valueAt (R : Form) (b : A → Bool) (s : A → ℝ) {N : ℕ} (x : Fin N → A) :=
  R.value (∏ i, factorAt (b (x i)) false (s (x i))) (∏ i, factorAt (b (x i)) true (s (x i)))

theorem input_coefficient (μ : CoreLaw.Dist A) (b : A → Bool)
    (hs : ∀ a, s a ∈ Set.Icc (0 : ℝ) 1) (hD : 0 ≤ D) (R : Form) (N : ℕ) :
    coeff (input μ b hs hD).wt (input μ b hs hD).jump R.field N 0 =
      D ^ N / N.factorial * E (iid μ N) (valueAt R b s) := by
  have he (x : Fin N → A) :
      valueAt R b s x = (∏ i, √(1 - s (x i))) * R.field (∑ i, jump (b (x i)) (s (x i))) := by
    simpa only [zero_add, neg_zero, exp_zero, mul_one] using!
      R.product (b ∘ x) (s ∘ x) (fun _ ↦ hs _) 0
  simp only [coeff, applyShifts, input, tsum_fintype, tupleWeight_eq, shift,
    E, iid, CoreLaw.draw, he, mul_sum, zero_add, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem input_act (μ : CoreLaw.Dist A) (b : A → Bool) (hs : ∀ a, s a ∈ Set.Icc (0 : ℝ) 1)
    (hD : 0 ≤ D) (R : Form) :
    HasSum (fun N ↦ Ordinary.pois D N * E (iid μ N) (valueAt R b s))
      (exp (-(D * E μ s)) * (input μ b hs hD).act R.field 0) := by
  let K := input μ b hs hD
  have h := (coeff_series R.field_probe K.pos K.finite K.jump 0).mul_left (exp (-D))
  have hu : exp (-D) * (exp (∑' i, K.wt i) * applyShifts (weight K.wt) (shift K.jump)
      R.field 0) = exp (-(D * E μ s)) * K.act R.field 0 := by
    rw [Kernel.act, ← mul_assoc, ← mul_assoc (exp _), ← exp_add, ← exp_add,
      show K.offset = D * (1 - E μ s) by simp only [K, input, E_sub, E_const]]
    congr 2
    ring
  rw [hu] at h
  refine h.congr_fun fun N ↦ ?_
  rw [show K = input μ b hs hD from rfl, input_coefficient, Ordinary.pois]
  ring

end

end

end Papers.arxiv_2611_05981.Square
