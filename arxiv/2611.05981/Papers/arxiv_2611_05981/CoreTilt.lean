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

public import Papers.arxiv_2611_05981.CoreSizeMoment
public import Papers.arxiv_2611_05981.ForcingDriftScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# An exponential estimate for the largest admissible set
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

open ForcingDrift

variable {k : ℕ} {K z s a u : ℝ}

theorem wide (hk : Large k) : (10 ^ 6 : ℝ) ≤ k := by
  nlinarith only [hk.hl, hk.hlk]

theorem exp_tilt (hz : 0 ≤ z) (h : z ≤ 1 / 2) :
    exp z ≤ 1 + z + 2 * z ^ 2 := by
  have hl : z < 1 := by linarith
  refine (exp_bound_div_one_sub_of_interval hz hl).trans ?_
  rw [div_le_iff₀ (sub_pos.mpr hl)]
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg z)]

theorem bin_moment (h : 0 ≤ u) (h' : u ≤ 1) (z : ℝ) (j : ℕ) :
    (u * exp z + (1 - u)) ^ j ≤ exp (j * u * (exp z - 1)) := by
  rw [mul_assoc, exp_nat_mul]
  exact pow_le_pow_left₀ (add_nonneg (by positivity) (sub_nonneg.mpr h'))
    (by linarith only [add_one_le_exp (u * (exp z - 1))]) j

theorem subcritical (hz : 0 ≤ z) (hz' : z ≤ 1 / 8) (hs : 0 ≤ s)
    (ha : a ≤ z * s) (hu : u ≤ (1 - 4 * z) * s) :
    -z * (s - a) + u * (exp z - 1) ≤ -(z ^ 2 * s) := by
  have hm : 0 ≤ exp z - 1 := sub_nonneg.mpr (one_le_exp_iff.mpr hz)
  have ht := mul_le_mul_of_nonneg_right hu hm
  have hb : 0 ≤ (1 - 4 * z) * s := mul_nonneg (by linarith) hs
  have he := mul_le_mul_of_nonneg_left
    (sub_le_sub_right (exp_tilt hz (by linarith)) 1) hb
  nlinarith only [ht, he, mul_le_mul_of_nonneg_left ha hz,
    show 0 ≤ z ^ 3 * s by positivity]

theorem tail_bound (hk : Large k) {j : ℕ} (hs : 0 ≤ s) (ha : 2 * (k : ℝ) ^ 4 * a ≤ s)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hm : j * u ≤ (1 - 1 / (8 * (k : ℝ))) * s) :
    let z := 1 / (32 * (k : ℝ))
    exp (-z * (s - a)) * (u * exp z + (1 - u)) ^ j ≤ exp (-s / (k : ℝ) ^ 3) := by
  intro z
  have hp := hk.kpos
  have hw := wide hk
  have hz : 0 < z := by unfold z; positivity
  have hz' : z ≤ 1 / 8 := by unfold z; field_simp; linarith
  have hk' : (1 : ℝ) ≤ k := by linarith
  have hg : 32 * (k : ℝ) ≤ 2 * (k : ℝ) ^ 4 := by
    nlinarith only [hw, pow_le_pow_right₀ hk' (by decide : 2 ≤ 4)]
  have hx : a ≤ z * s := by
    by_cases h : 0 ≤ a
    · unfold z
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      exact (mul_comm _ _).le.trans ((mul_le_mul_of_nonneg_right hg h).trans ha)
    · exact le_trans (le_of_not_ge h) (by positivity)
  have he : 4 * z = 1 / (8 * (k : ℝ)) := by unfold z; ring
  rw [← he] at hm
  refine (mul_le_mul_of_nonneg_left (bin_moment hu hu' z j) (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp, neg_div]
  refine (subcritical hz.le hz' hs hx hm).trans (neg_le_neg ?_)
  rw [div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_right ?_ hs
  unfold z
  field_simp
  linarith

end

end

end Papers.arxiv_2611_05981.CoreLaw
