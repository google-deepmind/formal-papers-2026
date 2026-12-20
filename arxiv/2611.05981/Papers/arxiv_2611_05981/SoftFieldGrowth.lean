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

public import Papers.arxiv_2611_05981.SoftFieldPrefix
import Mathlib.Tactic.Linarith

/-!
# Doubling of the truncated potential after the first crossing
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

variable {P : Params} {L : Law} {b x : ℝ}

/-- The central mass estimate for the unthinned finite-width step. -/
theorem Valid.central (h : Valid P L) (ht : 2 ≤ P.T) :
    (P.raw L).total / (10 * (1 + L.h)) ≤ (P.step L).total := by
  have he := h.scale h.siblings
  have hm := he.reg.clipped_mass he.window ht P.beta_pos.le
  rw [Params.raw, update_mass he.reg]
  exact (div_le_div_of_nonneg_left (mul_nonneg P.beta_pos.le (exp_pos _).le)
    (by have := he.reg.h_nonneg; positivity)
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (h.reg.scale_le h.siblings.2).h_le)
      (by norm_num))).trans hm

theorem Valid.mass_lower (h : Valid P L) (ht : 2 ≤ P.T) (hg : P.gamma ≤ 1)
    (hb : 2 * exp P.T * b ^ 2 ≤ P.rate) (hl : L.h ≤ b) :
    exp (L.h - 2) / (10 * (1 + L.h)) ≤ (P.step L).total := by
  have he : L.h - (L.scale (P.siblings L)).h ≤ 1 := by
    refine h.potential_loss.trans ((div_le_one P.pos).mpr ?_)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.reg.h_nonneg hl 2)
      (by positivity)).trans hb
  rw [Law.scale_h] at he
  refine le_trans ?_ (h.central ht)
  rw [h.raw_total, P.beta_eq, ← exp_add]
  exact div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith only [hg, he]))
    (by have := h.reg.h_nonneg; positivity)

private theorem exp_ten : (4000 : ℝ) ≤ exp 10 := by
  have h : 5 / 2 ≤ exp 1 := by
    linarith only [quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  have he := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 2) h 10
  rw [← exp_nat_mul] at he
  norm_num at he
  linarith only [he]

theorem doubling_scalar (hx : 12 ≤ x) :
    2 * x ≤ 4 / 5 * (exp (x - 2) / (10 * (1 + x))) := by
  have ht : 0 ≤ x - 12 := by linarith only [hx]
  have hl := quadratic_le_exp_of_nonneg ht
  have he := mul_le_mul exp_ten hl (by positivity) (exp_pos _).le
  rw [← exp_add, show 10 + (x - 12) = x - 2 by ring] at he
  have hp : 0 < x := by linarith only [hx]
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith only [he, sq_nonneg (x - 12), hx]

theorem Valid.doubling (h : Valid P L) (ht : 2 ≤ P.T) (hg : P.gamma ≤ 1)
    (hb : 2 * exp P.T * b ^ 2 ≤ P.rate) (hx : 12 ≤ L.h) (hl : L.h ≤ b) :
    2 * L.h ≤ (P.step L).h :=
  (doubling_scalar hx).trans ((mul_le_mul_of_nonneg_left (h.mass_lower ht hg hb hl)
    (by norm_num)).trans h.step.reg.h_lower)

end

end

end Papers.arxiv_2611_05981.SoftField
