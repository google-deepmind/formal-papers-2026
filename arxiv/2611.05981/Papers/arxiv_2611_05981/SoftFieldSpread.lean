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

public import Papers.arxiv_2611_05981.SoftFieldDamping
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith

/-!
# Dispersion under a symmetric choice of sign
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

variable {x y t : ℝ}

theorem spread_mono (t : ℝ) (h : 0 ≤ x) (h' : x ≤ y) : spread t x ≤ spread t y := by
  have he : cosh (t * x) ≤ cosh (t * y) := by
    rw [cosh_le_cosh, abs_mul, abs_mul, abs_of_nonneg h, abs_of_nonneg (h.trans h')]
    exact mul_le_mul_of_nonneg_left h' (abs_nonneg _)
  exact sub_le_sub_left (one_div_le_one_div_of_le (pow_pos (cosh_pos _) _)
    (pow_le_pow_left₀ (cosh_pos _).le he 2)) _

theorem spread_pos (ht : 0 < t) (hx : 0 < x) : 0 < spread t x := by
  have hh : 1 < cosh (t * x) := by
    rw [← cosh_zero, cosh_lt_cosh, abs_zero, abs_of_pos (mul_pos ht hx)]
    exact mul_pos ht hx
  rw [spread, damp, sub_pos, div_lt_one (pow_pos (cosh_pos _) _)]
  nlinarith only [hh]

private theorem damp_average (t x y : ℝ) :
    let u := spread t x * spread t y
    (damp t (x + y) + damp t (x - y)) / 2 =
      damp t x * damp t y * (1 + u) / (1 - u) ^ 2 := by
  let a := cosh (t * x) * cosh (t * y)
  let b := sinh (t * x) * sinh (t * y)
  have ha : 0 < a := mul_pos (cosh_pos _) (cosh_pos _)
  have hp : 0 < a + b := by simpa only [cosh_add] using cosh_pos (t * x + t * y)
  have hn : 0 < a - b := by simpa only [cosh_sub] using cosh_pos (t * x - t * y)
  have he : damp t x * damp t y = 1 / a ^ 2 := by
    simp only [damp, a, mul_pow, div_mul_div_comm, one_mul]
  have hu : spread t x * spread t y = b ^ 2 / a ^ 2 := by
    simp only [spread, damp, b, a, mul_pow, sinh_sq]
    have h1 := cosh_pos (t * x)
    have h2 := cosh_pos (t * y)
    field_simp
  dsimp only
  rw [hu, he, damp, damp, mul_add, mul_sub, cosh_add, cosh_sub]
  change (1 / (a + b) ^ 2 + 1 / (a - b) ^ 2) / 2 = _
  have hd : 1 - b ^ 2 / a ^ 2 = (a + b) * (a - b) / a ^ 2 := by field_simp; ring
  rw [hd]
  field_simp
  ring

/-- Averaging over the two signs leaves an error bounded by four times
the product of the individual dispersions. -/
theorem spread_step (t x y : ℝ) :
    (spread t (x + y) + spread t (x - y)) / 2 ≥
      spread t x + spread t y - 4 * spread t x * spread t y := by
  let u := spread t x * spread t y
  have hu : 0 ≤ u := mul_nonneg (spread_nonneg _ _) (spread_nonneg _ _)
  have hx : damp t x ≤ 1 - u := by
    have h := mul_le_of_le_one_right (spread_nonneg t x) (spread_lt t y).le
    exact le_sub_comm.mpr h
  have hy : damp t y ≤ 1 - u := by
    have h := mul_le_of_le_one_left (spread_nonneg t y) (spread_lt t x).le
    exact le_sub_comm.mpr h
  have hp := (damp_pos _ _).trans_le hx
  have hxy : damp t x * damp t y ≤ (1 - u) ^ 2 :=
    (mul_le_mul hx hy (damp_pos _ _).le hp.le).trans_eq (sq _).symm
  have h : (damp t (x + y) + damp t (x - y)) / 2 ≤ damp t x * damp t y + 3 * u := by
    rw [damp_average]
    apply (div_le_iff₀ (pow_pos hp 2)).mpr
    linarith only [mul_le_mul_of_nonneg_right hxy hu,
      mul_nonneg (mul_nonneg (damp_pos t x).le (damp_pos t y).le) (sq_nonneg u)]
  unfold u spread at *
  linarith only [h]

end

end

end Papers.arxiv_2611_05981.SoftField
