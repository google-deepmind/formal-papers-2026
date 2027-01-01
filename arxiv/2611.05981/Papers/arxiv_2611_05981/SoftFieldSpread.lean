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
public import Papers.arxiv_2611_05981.SoftFieldCubic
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
  exact sub_le_sub_left (one_div_le_one_div_of_le (pow_pos (pow_pos (cosh_pos _) _) _)
    (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (cosh_pos _).le he 2) 3)) _

theorem spread_pos (ht : 0 < t) (hx : 0 < x) : 0 < spread t x := by
  have hh : 1 < cosh (t * x) := by
    rw [← cosh_zero, cosh_lt_cosh, abs_zero, abs_of_pos (mul_pos ht hx)]
    exact mul_pos ht hx
  rw [spread, damp, sub_pos, div_lt_one (pow_pos (pow_pos (cosh_pos _) _) _)]
  exact one_lt_pow₀ (one_lt_pow₀ hh (by decide)) (by decide)

private theorem reciprocal_six (a b : ℝ) (ha : 0 < a) (hp : 0 < a + b) (hn : 0 < a - b) :
    let u := b ^ 2 / a ^ 2
    (1 / ((a + b) ^ 2) ^ 3 + 1 / ((a - b) ^ 2) ^ 3) / 2 =
      (1 / a ^ 2) ^ 3 * (1 + 15 * u + 15 * u ^ 2 + u ^ 3) / (1 - u) ^ 6 := by
  dsimp only
  rw [show 1 - b ^ 2 / a ^ 2 = (a + b) * (a - b) / a ^ 2 by field_simp; ring]
  field_simp
  ring

private def base (t x : ℝ) := 1 / cosh (t * x) ^ 2

private theorem base_unit (t x : ℝ) : base t x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨(one_div_pos.mpr (pow_pos (cosh_pos _) 2)).le, ?_⟩
  rw [base, div_le_one (pow_pos (cosh_pos _) _), cosh_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

private theorem damp_average (t x y : ℝ) :
    let u := (1 - base t x) * (1 - base t y)
    (damp t (x + y) + damp t (x - y)) / 2 =
      (base t x * base t y) ^ 3 * (1 + 15 * u + 15 * u ^ 2 + u ^ 3) / (1 - u) ^ 6 := by
  let a := cosh (t * x) * cosh (t * y)
  let b := sinh (t * x) * sinh (t * y)
  have ha : 0 < a := mul_pos (cosh_pos _) (cosh_pos _)
  have hp : 0 < a + b := by simpa only [cosh_add] using cosh_pos (t * x + t * y)
  have hn : 0 < a - b := by simpa only [cosh_sub] using cosh_pos (t * x - t * y)
  have he : base t x * base t y = 1 / a ^ 2 := by
    simp only [base, a, mul_pow, div_mul_div_comm, one_mul]
  have hu : (1 - base t x) * (1 - base t y) = b ^ 2 / a ^ 2 := by
    simp only [base, b, a, mul_pow, sinh_sq]
    have h1 := cosh_pos (t * x)
    have h2 := cosh_pos (t * y)
    field_simp
  dsimp only
  rw [hu, he, damp, damp, mul_add, mul_sub, cosh_add, cosh_sub]
  exact reciprocal_six a b ha hp hn

private theorem damp_error (t x y : ℝ) :
    (damp t (x + y) + damp t (x - y)) / 2 ≤
      damp t x * damp t y + 7 / 3 * (1 - damp t x) * (1 - damp t y) := by
  rw [damp_cube t x, damp_cube t y]
  rcases le_total ((1 - base t x) * (1 - base t y)) (1 / 4) with h | h
  · rw [damp_average]
    exact cubic_small (base_unit t x) (base_unit t y) rfl h
  refine le_trans ?_ (cubic_large (base_unit t x) (base_unit t y) h)
  linarith only [damp_le t (x + y), damp_le t (x - y)]

/-- Averaging over the signs costs at most 10/3 times the product of the
individual dispersions. -/
theorem spread_step (t x y : ℝ) :
    (spread t (x + y) + spread t (x - y)) / 2 ≥
      spread t x + spread t y - 10 / 3 * spread t x * spread t y := by
  unfold spread
  linarith only [damp_error t x y]

end

end

end Papers.arxiv_2611_05981.SoftField
