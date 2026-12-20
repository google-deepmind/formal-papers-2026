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

/-- A bounded test which decays quadratically near zero and exponentially
at infinity. Its complement measures dispersion of a field. -/
@[expose] def damp (t z : ℝ) := 1 / cosh (t * z) ^ 2

/-- Loss relative to the constant test. -/
@[expose] def spread (t z : ℝ) := 1 - damp t z

theorem damp_pos (t z : ℝ) : 0 < damp t z :=
  one_div_pos.mpr (pow_pos (cosh_pos _) 2)

theorem damp_le (t z : ℝ) : damp t z ≤ 1 := by
  rw [damp, div_le_one (pow_pos (cosh_pos _) _), cosh_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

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

private theorem slope_bounds {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1 / 2) (u : ℝ) :
    |t * sinh (2 * (t * u))| ≤ cosh (t * u) ^ 2 := by
  have h : |sinh (2 * (t * u))| ≤ 2 * cosh (t * u) ^ 2 := by
    rw [sinh_eq, four_sq, abs_le]
    constructor <;> linarith only [exp_pos (2 * (t * u)), exp_pos (-(2 * (t * u)))]
  rw [abs_mul, abs_of_nonneg ht]
  exact (mul_le_mul hu h (abs_nonneg _) (by norm_num)).trans_eq (by ring)

/-- Choose the two exponential slopes to cancel the linear term of the
denominator. Each bound uses only the tangent inequality for exp. -/
theorem damp_test {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1 / 2) : Test (damp t) := by
  refine ⟨fun z ↦ (damp_pos t z).le, ⟨1, damp_le t⟩, ?_⟩
  intro u
  let C := cosh (t * u) ^ 2
  let d := t * sinh (2 * (t * u))
  let a := C - d
  let b := C + d
  have hc : 0 < C := pow_pos (cosh_pos _) _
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
    have hp : C + (z - u) * (C + d) ≤ exp (z - u) * cosh (t * z) ^ 2 := by
      simpa only [one_mul] using exp_support t 1 u z
    have hn : C + (z - u) * (-C + d) ≤ exp (-(z - u)) * cosh (t * z) ^ 2 := by
      simpa only [neg_one_mul] using exp_support t (-1) u z
    have hl : D ≤ (a * exp (z - u) + b * exp (-(z - u))) * cosh (t * z) ^ 2 := by
      have he := add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hn hb)
      unfold D a b at *
      linarith only [he]
    rw [damp, div_le_iff₀ (pow_pos (cosh_pos _) _)]
    rw [neg_sub, sub_eq_add_neg, sub_eq_add_neg, exp_add, exp_add] at hl
    field_simp
    rw [mul_comm z t]
    linarith only [hl]

end

end

end Papers.arxiv_2611_05981.SoftField
