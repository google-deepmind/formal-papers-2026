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

public import Papers.arxiv_2611_05981.SoftFieldTest
import Mathlib.Tactic.Linarith

/-!
# A family of bounded tests for measuring dispersion
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

/-- The sixth power of sech. This power gives a signed-shift loss
coefficient of 10/3, small enough for the constant in Lemma 4.6. -/
@[expose] def damp (t z : ℝ) := 1 / (cosh (t * z) ^ 2) ^ 3

theorem damp_cube (t z : ℝ) : damp t z = (1 / cosh (t * z) ^ 2) ^ 3 := by
  rw [damp, div_pow, one_pow]

/-- Loss relative to the constant test. -/
@[expose] def spread (t z : ℝ) := 1 - damp t z

theorem damp_pos (t z : ℝ) : 0 < damp t z :=
  one_div_pos.mpr (pow_pos (pow_pos (cosh_pos _) 2) 3)

theorem damp_le (t z : ℝ) : damp t z ≤ 1 := by
  rw [damp, div_le_one (pow_pos (pow_pos (cosh_pos _) _) _), cosh_sq]
  exact one_le_pow₀ (le_add_of_nonneg_left (sq_nonneg _))

theorem spread_nonneg (t z : ℝ) : 0 ≤ spread t z := sub_nonneg.mpr (damp_le t z)

theorem spread_lt (t z : ℝ) : spread t z < 1 := sub_lt_self _ (damp_pos t z)

theorem spread_zero (t : ℝ) : spread t 0 = 0 := by simp [spread, damp]

theorem spread_even (t z : ℝ) : spread t (-z) = spread t z := by
  rw [spread, spread, damp, damp, mul_neg, cosh_neg]

private theorem four_sq (x : ℝ) :
    cosh x ^ 2 = (exp (2 * x) + exp (-(2 * x)) + 2) / 4 := by
  have h := cosh_two_mul x
  rw [cosh_eq, sinh_sq] at h
  linarith only [h]

private theorem exp_support (t r u z : ℝ) :
    cosh (t * u) ^ 2 + (z - u) * (r * cosh (t * u) ^ 2 + t * sinh (2 * (t * u))) ≤
      exp (r * (z - u)) * cosh (t * z) ^ 2 := by
  have hp := mul_le_mul_of_nonneg_left (add_one_le_exp ((r + 2 * t) * (z - u)))
    (exp_pos (2 * (t * u))).le
  have hn := mul_le_mul_of_nonneg_left (add_one_le_exp ((r - 2 * t) * (z - u)))
    (exp_pos (-(2 * (t * u)))).le
  rw [← exp_add, show 2 * (t * u) + (r + 2 * t) * (z - u) =
    r * (z - u) + 2 * (t * z) by ring, exp_add] at hp
  rw [← exp_add, show -(2 * (t * u)) + (r - 2 * t) * (z - u) =
    r * (z - u) + -(2 * (t * z)) by ring, exp_add] at hn
  rw [four_sq, four_sq, sinh_eq]
  linarith only [hp, hn, add_one_le_exp (r * (z - u))]

private theorem cube_support (t r u z : ℝ) :
    (cosh (t * u) ^ 2) ^ 3 + (z - u) *
      (r * (cosh (t * u) ^ 2) ^ 3 +
        3 * (t * sinh (2 * (t * u))) * (cosh (t * u) ^ 2) ^ 2) ≤
      exp (r * (z - u)) * (cosh (t * z) ^ 2) ^ 3 := by
  let x := cosh (t * u) ^ 2
  let y := exp (r / 3 * (z - u)) * cosh (t * z) ^ 2
  have hp := mul_le_mul_of_nonneg_left (exp_support t (r / 3) u z)
    (by positivity : 0 ≤ 3 * x ^ 2)
  have hx : 0 ≤ x := sq_nonneg _
  have hy : 0 ≤ y := mul_nonneg (exp_pos _).le (sq_nonneg _)
  have hb := mul_nonneg (sq_nonneg (y - x))
    (add_nonneg hy (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hx))
  have he : y ^ 3 = exp (r * (z - u)) * (cosh (t * z) ^ 2) ^ 3 := by
    unfold y
    rw [mul_pow, ← exp_nat_mul]
    rw [show ((3 : ℕ) : ℝ) * (r / 3 * (z - u)) = r * (z - u) by norm_num; ring]
  rw [← he]
  unfold y x at *
  linarith only [hp, hb]

private theorem slope_bounds {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1 / 6) (u : ℝ) :
    |3 * (t * sinh (2 * (t * u))) * (cosh (t * u) ^ 2) ^ 2| ≤
      (cosh (t * u) ^ 2) ^ 3 := by
  have h : |sinh (2 * (t * u))| ≤ 2 * cosh (t * u) ^ 2 := by
    rw [sinh_eq, four_sq, abs_le]
    constructor <;> linarith only [exp_pos (2 * (t * u)), exp_pos (-(2 * (t * u)))]
  have hb := mul_le_mul hu h (abs_nonneg _) (by norm_num)
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ht, abs_of_pos (by norm_num : (0 : ℝ) < 3),
    abs_of_nonneg (sq_nonneg (cosh (t * u) ^ 2))]
  linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg (cosh (t * u) ^ 2))]

/-- Choose the two exponential slopes to cancel the linear term of the
denominator. Each bound uses only the tangent inequality for exp. -/
theorem damp_test {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1 / 6) : Test (damp t) := by
  refine ⟨fun z ↦ (damp_pos t z).le, ⟨1, damp_le t⟩, ?_⟩
  intro u
  let C := (cosh (t * u) ^ 2) ^ 3
  let d := 3 * (t * sinh (2 * (t * u))) * (cosh (t * u) ^ 2) ^ 2
  let a := C - d
  let b := C + d
  have hc : 0 < C := pow_pos (pow_pos (cosh_pos _) _) _
  have h : -C ≤ d ∧ d ≤ C := abs_le.mp (slope_bounds ht hu u)
  have ha : 0 ≤ a := sub_nonneg.mpr h.2
  have hb : 0 ≤ b := by unfold b; linarith only [h.1]
  have hab : 0 < a + b := by unfold a b; linarith only [hc]
  let D := (a + b) * C
  have hd : 0 < D := mul_pos hab hc
  refine ⟨a * exp (-u) / D, b * exp u / D, by positivity, by positivity, ?_, ?_⟩
  · change 1 / C = _
    rw [exp_neg]
    unfold D
    field_simp
  · intro z
    have hp : C + (z - u) * (C + d) ≤ exp (z - u) * (cosh (t * z) ^ 2) ^ 3 := by
      simpa only [one_mul] using cube_support t 1 u z
    have hn : C + (z - u) * (-C + d) ≤ exp (-(z - u)) * (cosh (t * z) ^ 2) ^ 3 := by
      simpa only [neg_one_mul] using cube_support t (-1) u z
    have hl : D ≤ (a * exp (z - u) + b * exp (-(z - u))) * (cosh (t * z) ^ 2) ^ 3 := by
      have he := add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hn hb)
      unfold D a b at *
      linarith only [he]
    rw [damp, div_le_iff₀ (pow_pos (pow_pos (cosh_pos _) _) _)]
    rw [neg_sub, sub_eq_add_neg, sub_eq_add_neg, exp_add, exp_add] at hl
    field_simp
    rw [mul_comm z t]
    linarith only [hl]

end

end

end Papers.arxiv_2611_05981.SoftField
