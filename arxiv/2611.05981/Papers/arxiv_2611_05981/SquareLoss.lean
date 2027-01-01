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

public import Papers.arxiv_2611_05981.SquareSibling
public import Papers.arxiv_2611_05981.SquarePrecision

/-!
# Propagation of a multiplicative error through the two updates
-/

namespace Papers.arxiv_2611_05981.Square

public section

noncomputable section

open Finset Real Pinning

open SoftField Comparison Ordinary

variable {A : Type} [Fintype A] {μ : CoreLaw.Dist A} {p : A → ℝ} {δ : ℝ}
  {U : Law} {P : Params} {K : ℕ}

theorem Lower.act (h : Lower μ p P U (1 - δ)) (hu : Valid P U)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) (R : Form) :
    (1 - 2 * P.rate * δ) * (reference (hu.scale hu.siblings).reg).act R.field 0 ≤
      (star μ hp P.d P.pos.le).act R.field 0 := by
  have hn := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) P.pos.le) hδ.1
  have hc : 1 - δ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hδ.2, sub_le_self _ hδ.1⟩
  have he (t : ℝ) : (reference (hu.scale hu.siblings).reg).gen R.field t ≤
      (star μ hp P.d P.pos.le).gen R.field t + 2 * P.rate * δ * R.field t := by
    linarith only [h.gen hu hc hp R t,
      mul_le_mul_of_nonneg_left (sibling_gen_le hu R t) hδ.1]
  have hh := Kernel.compare R.field_probe hn he 0
  have hr := (R.nonneg zero_le_one zero_le_one).trans (reference_le (hu.scale hu.siblings).reg R)
  rw [← div_le_iff₀' (exp_pos _), div_eq_inv_mul, ← exp_neg] at hh
  exact (mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp (-(2 * P.rate * δ))])
    hr).trans hh

theorem Form.clip_le (R : Form) (hu : Regular U) (T : ℝ) :
    R.eval (U.clip T) ≤ R.eval U := by
  refine (R.eval_sum (hu.clip T)).tsum_le_tsum (fun i ↦ ?_) (R.eval_sum hu)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hu.clip_le T i).2
    (cosh_pos _).le) (R.test_pos (q_mem _))

/-- Conservative update of the relative loss. -/
@[expose] def loss (P : Params) (δ : ℝ) := 2 * P.rate * δ + 4 * exp P.rate * eta P.d

theorem Precision.lower (h : Precision P.d P.rate K) (X : Signal) (hG : X.envelope ≤ 4)
    (hu : Valid P U) (hx : Lower X.law X.post P U (1 - δ))
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (hl : loss P δ ≤ 1) :
    let Y := advance X h.width h.window.rate K
    Lower Y.law Y.post P (P.step U) (1 - loss P δ) := by
  intro Y R
  have hv := (hu.scale hu.siblings).reg
  have ha := (abs_le.mp (h.compare X hG hv R)).1
  have hc := mul_le_mul_of_nonneg_left (hx.act hu hδ X.unit R)
    (show 0 ≤ exp (-P.rate) / 2 by positivity)
  apply le_trans (mul_le_mul_of_nonneg_left (R.clip_le hu.raw P.T) (sub_nonneg.mpr hl))
  change _ * R.eval (update P.beta _) ≤ P.S * Y.test (fun _ b ↦ R.test b)
  rw [reference_act hv, Params.beta]
  have he : exp P.rate * exp (-P.rate) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hi : (1 - loss P δ) * (P.S * exp (-P.rate) / 2) =
      P.S * (exp (-P.rate) / 2 * (1 - 2 * P.rate * δ) - 2 * eta P.d) := by
    unfold loss
    linarith only [congrArg (fun z ↦ z * P.S * eta P.d) he]
  rw [← mul_assoc, hi, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ P.S_pos.le
  dsimp only [Y]
  linarith only [ha, hc]

end

end

end Papers.arxiv_2611_05981.Square
