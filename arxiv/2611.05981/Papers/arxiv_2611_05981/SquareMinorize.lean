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

public import Papers.arxiv_2611_05981.SquareMajorize
public import Papers.arxiv_2611_05981.SoftFieldSiblings

/-!
# Lower comparison by the chord of a product test
-/

namespace Papers.arxiv_2611_05981.Square

public section

noncomputable section

open Finset Real Pinning

open SoftField Comparison Ordinary TreeUpdate

variable {A : Type} [Fintype A] {μ : CoreLaw.Dist A} {p : A → ℝ} {c s : ℝ}
  {U : Law} {P : Params}

/-- A fraction of the field law is dominated by the finite posterior. -/
@[expose] def Lower (μ : CoreLaw.Dist A) (p : A → ℝ) (P : Params) (U : Law) (c : ℝ) :=
  ∀ R : Form, c * R.eval U ≤ P.S * E μ (fun a ↦ R.test (p a))

theorem Lower.sign (h : Lower μ p P U c) (hu : Regular U) :
    Lower (pair μ fair) (Ordinary.flip p) P U c := by
  intro R
  rw [sign_average]
  have hf := h R.swap
  rw [Form.eval_swap _ hu] at hf
  linarith only [hf, h R]

theorem Form.restrict_lower (R : Form) (hu : Regular U) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    s * R.eval U - U.u / 2 * R.test s ≤ (R.restrict hs).eval U := by
  have hh := ((R.eval_sum hu).hasSum.mul_left s).sub ((mass_mean hu).mul_right (R.test s))
  refine hasSum_le (fun i ↦ ?_) hh ((R.restrict hs).eval_sum hu).hasSum
  rw [restrict_eq]
  have ht := (R.restrict (q_mem (U.value i))).test_pos hs
  rw [restrict_eq, mul_comm _ s] at ht
  linarith only [mul_nonneg (mass_nonneg hu i) ht]

/-- Probability of a particular value of a frozen child under the reference law. -/
@[expose] def hard (P : Params) (U : Law) := (1 - U.u / P.S) / 2

theorem hard_range (hu : Valid P U) : hard P U ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  unfold hard
  exact ⟨by linarith only [hu.unit.2], by linarith only [hu.unit.1]⟩

theorem Lower.chord (h : Lower μ p P U c) (hu : Valid P U) (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hm : E μ p = 1 / 2) (hs : s ∈ Set.Icc (0 : ℝ) 1) (R : Form) :
    hard P U * (P.S * R.test s) + s * (c * R.eval U) ≤
      P.S * E μ (fun a ↦ R.test (s * p a)) := by
  have ht := (mul_le_mul_of_nonneg_left (R.restrict_lower hu.reg hs) hc.1).trans (h (R.restrict hs))
  simp only [Form.restrict_eq, E_sub, E_scale, hm] at ht
  have hi : hard P U * P.S = (P.S - U.u) / 2 := by
    have hS := P.S_pos
    unfold hard
    field_simp
  rw [← mul_assoc, hi]
  linarith only [ht, mul_nonneg (sub_nonneg.mpr hc.2)
    (mul_nonneg hu.reg.u_nonneg (R.test_pos hs))]

theorem Lower.product (h : Lower μ p P U c) (hu : Valid P U) (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) (hm : E μ p = 1 / 2) (R : Form) (n : ℕ) :
    n * hard P U ^ (n - 1) * (c * R.eval U) ≤
      P.S * E (iid μ n) (fun x ↦ R.test (risk p x)) := by
  have hm₀ := (hard_range hu).1
  have hm₁ := (hard_range hu).2
  have hn := mul_nonneg hc.1 (R.eval_nonneg hu.reg)
  induction n with
  | zero => simp [risk, R.at_one, E_const]
  | succ n ih =>
    have hs := E_mono (p := iid μ n) (fun x _ ↦ h.chord hu hc hm (risk_bounds x hp) R)
    have he : E (iid μ n) (risk p) = (1 / 2) ^ n := by
      unfold risk
      rw [E_product, hm]
    rw [E_add, E_mul, E_mul, E_scale, he, E_mul, E_comm] at hs
    rw [E_iid_cons, E_pair, Nat.cast_succ, Nat.succ_sub_one]
    have hx : hard P U * (P.S * E (iid μ n) (fun x ↦ R.test (risk p x))) +
        (1 / 2) ^ n * (c * R.eval U) ≤
        P.S * E μ (fun a ↦ E (iid μ n) (fun x ↦ R.test (risk p (Fin.cons a x)))) := by
      refine hs.trans_eq ?_
      simp only [risk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      exact congrArg (P.S * ·) (E_congr fun a _ ↦ E_congr fun x _ ↦ by rw [mul_comm])
    have hl := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm₀ hm₁ n) hn
    apply le_trans _ hx
    cases n with
    | zero => norm_num at ih ⊢; linarith only [mul_nonneg hm₀ ih]
    | succ n =>
      rw [Nat.succ_sub_one] at ih
      rw [pow_succ] at hl ⊢
      linarith only [hl, mul_le_mul_of_nonneg_left ih hm₀]

end

end

end Papers.arxiv_2611_05981.Square
