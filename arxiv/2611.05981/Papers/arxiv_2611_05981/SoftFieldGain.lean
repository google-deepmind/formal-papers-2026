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
import Mathlib.Tactic.LinearCombination

/-!
# The gain from one extra clause preserves the test class
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

/-- Positive-sign single-clause increment after subtracting the diagonal
compensator. The negative-sign increment follows by reflecting the test. -/
@[expose] def gain (f : ℝ → ℝ) (t z : ℝ) :=
  w z * f (t + a z) - exp z * f t

variable {f : ℝ → ℝ}

private theorem line_gain (t z c d r : ℝ) :
    w z * (c * exp (t + a z) + d * exp (-(t + a z))) - exp z * r =
      (c * exp t + d * exp (-t) - r) * exp z + c * exp t * exp (-z) := by
  rw [neg_add, exp_add, exp_add]
  linear_combination c * exp t * plus_eq z + d * exp (-t) * minus_eq z

theorem Test.gain_nonneg (hf : Test f) (t z : ℝ) : 0 ≤ gain f t z := by
  obtain ⟨c, d, hc, _, he, hl⟩ := hf.support (t + a z)
  rw [gain, he, line_gain]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hl t)) (exp_pos _).le) (by positivity)

theorem Test.gain_le (hf : Test f) {t z : ℝ} {C : ℝ}
    (hC : ∀ x, f x ≤ C) : gain f t z ≤ 2 * C := by
  have hp := (hf.nonneg t).trans (hC t)
  by_cases hz : z ≤ 0
  · have hw : w z ≤ 2 := by
      have he := exp_le_one_iff.mpr hz
      nlinarith only [w_sq z, exp_pos z, he]
    exact (sub_le_self _ (mul_nonneg (exp_pos _).le (hf.nonneg t))).trans
      (mul_le_mul hw (hC _) (hf.nonneg _) (by norm_num))
  · obtain ⟨c, d, hc, hd, he, hl⟩ := hf.support t
    unfold gain
    have hu' := sub_le_sub (mul_le_mul_of_nonneg_left (hl (t + a z)) (w_nonneg z))
      (le_refl (exp z * f t))
    rw [line_gain, ← he, sub_self, zero_mul, zero_add] at hu'
    refine hu'.trans ((mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (by linarith only [hz] : -z ≤ 0))).trans ?_)
    linarith only [he, hC t, hp, mul_nonneg hd (exp_pos (-t)).le]

theorem Test.gain_test (hf : Test f) (t : ℝ) : Test (gain f t) := by
  obtain ⟨C, hC⟩ := hf.bound
  refine ⟨hf.gain_nonneg t, ⟨2 * C, fun _ ↦ hf.gain_le hC⟩, ?_⟩
  intro z
  obtain ⟨c, d, hc, _, he, hl⟩ := hf.support (t + a z)
  refine ⟨c * exp t + d * exp (-t) - f t, c * exp t,
    sub_nonneg.mpr (hl t), by positivity, ?_, ?_⟩
  · rw [gain, he, line_gain]
  · intro s
    rw [gain, ← line_gain]
    exact sub_le_sub (mul_le_mul_of_nonneg_left (hl _) (w_nonneg s)) le_rfl

/-- The potential is the sum of the two gains for the constant test. -/
theorem ratio_test : Test ratio := by
  have hf := Test.one.gain_test 0
  have he : ratio = fun z ↦ gain (fun _ ↦ 1) 0 z + gain (fun _ ↦ 1) 0 (-z) := by
    funext z
    have hw := w_add_neg z
    rw [cosh_eq] at hw
    simp only [gain, mul_one]
    linarith only [hw]
  rw [he]
  exact hf.add hf.reflect

end

end

end Papers.arxiv_2611_05981.SoftField
