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

public import Papers.arxiv_2611_05981.OrdinaryDegree

/-!
# Uniform smallness of the exponential corrections over the density range
-/

namespace Papers.arxiv_2611_05981.Ordinary

public section

noncomputable section

open Finset Real Pinning TreeUpdate

open Filter
open scoped Topology

variable {d : ℕ} {D x : ℝ}

/-- Simultaneous control of the degree times the two small per-clause errors. -/
structure Window (d : ℕ) (D : ℝ) : Prop where
  width : 2 ≤ d
  rate : 0 ≤ D
  small : (1 + D) * slack d ≤ 1 / 100
  tail : (1 + D) * (1 / 3) ^ d ≤ 1 / 500

theorem eventual_window :
    ∀ᶠ d : ℕ in atTop, ∀ D : ℝ, 0 ≤ D → D ≤ (d + 1) * 2 ^ (d + 1) → Window d D := by
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 2
    (show (0 : ℝ) ≤ 2 * (1 / √6) by positivity) (by
      rw [← mul_div_assoc, mul_one, div_lt_one (by positivity)]
      exact lt_sqrt_of_sq_lt (by norm_num))
  have hs := tendsto_pow_const_mul_const_pow_of_lt_one 1
    (show (0 : ℝ) ≤ 2 * (1 / 3) by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop 2, ht.eventually (gt_mem_nhds
    (show (0 : ℝ) < 1 / 20000 by norm_num)), hs.eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 2500 by norm_num))] with d hd hp hq D hD hu
  have h₁ : 1 ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have h₂ : 1 ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have hm : 1 + D ≤ 5 * d * (2 : ℝ) ^ d := by
    rw [pow_succ] at hu
    linarith only [hu, h₂, mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (2 : ℝ) ^ d by positivity)]
  simp only [mul_pow, pow_one] at hp hq
  refine ⟨hd, hD, ?_, ?_⟩
  · apply le_trans (mul_le_mul_of_nonneg_right hm (slack_nonneg d))
    unfold slack
    linarith only [hp]
  apply le_trans (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (1 / 3 : ℝ) ^ d))
  linarith only [hq]

theorem exp_small (hx : 0 ≤ x) (hu : x ≤ 1 / 5) : exp x ≤ 5 / 4 := by
  have h := exp_bound_div_one_sub_of_interval hx (by linarith)
  exact h.trans ((div_le_iff₀ (by linarith : 0 < 1 - x)).mpr (by linarith))

theorem Window.slack_exp (h : Window d D) : exp (slack d) ≤ 2 := by
  have hs := slack_nonneg d
  have ht := mul_nonneg h.rate hs
  linarith only [exp_small hs (by linarith only [h.small, ht])]

theorem Window.tilt (h : Window d D) : exp (D * (exp (slack d) - 1)) ≤ 2 := by
  have hs := slack_nonneg d
  have hx : exp (slack d) - 1 ≤ 2 * slack d := by
    have ha := mul_le_mul_of_nonneg_right (add_one_le_exp (-slack d)) (exp_pos (slack d)).le
    rw [← exp_add, neg_add_cancel, exp_zero] at ha
    linarith only [ha, mul_le_mul_of_nonneg_right h.slack_exp hs]
  have hm := mul_le_mul_of_nonneg_left hx h.rate
  have ht := mul_nonneg h.rate (sub_nonneg.mpr (one_le_exp hs))
  linarith only [exp_small ht (by linarith only [hm, hs, h.small])]

theorem Window.odds (h : Window d D) :
    1 + 2 * exp (D * (1 + 6 * (1 / 3) ^ d - 1)) ≤ 7 / 2 := by
  have he : 0 ≤ (1 / 3 : ℝ) ^ d := by positivity
  have hn := mul_nonneg h.rate he
  linarith only [exp_small (x := D * (1 + 6 * (1 / 3) ^ d - 1))
    (by linarith only [hn]) (by linarith only [he, h.tail])]

end

end

end Papers.arxiv_2611_05981.Ordinary
