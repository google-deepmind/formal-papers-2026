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

public import Papers.arxiv_2611_05981.SoftFieldGain
import Mathlib.Tactic.LinearCombination

/-!
# An elementary upper support for the mass minus the potential
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

/-- Length of the two square roots of the likelihoods. -/
private def radius (z : ℝ) := √(exp z + exp (-z))

private theorem radius_pos (z : ℝ) : 0 < radius z := by
  unfold radius
  positivity

private theorem radius_sq (z : ℝ) : radius z ^ 2 = exp z + exp (-z) :=
  sq_sqrt (by positivity)

private theorem radius_mul (z : ℝ) : radius z * √(exp z) = w z := by
  have h := radius_pos z
  have h' := w_pos z
  apply (sq_eq_sq₀ (by positivity) h'.le).mp
  rw [mul_pow, radius_sq, sq_sqrt (exp_pos z).le, w_sq, exp_neg]
  field_simp
  ring

private theorem roots_mul (z : ℝ) : √(exp z) * √(exp (-z)) = 1 := by
  rw [← sqrt_mul (exp_pos _).le, ← exp_add, add_neg_cancel, exp_zero, sqrt_one]

private theorem deficit_sqrt (z : ℝ) :
    1 - ratio z = (√(exp z) + √(exp (-z)) - radius z) ^ 2 / 2 := by
  have h := w_add_neg z
  have hm := radius_mul (-z)
  have he : radius (-z) = radius z := by simp [radius, add_comm]
  rw [he] at hm
  rw [cosh_eq, ← radius_mul, ← hm] at h
  linear_combination h - roots_mul z - (radius_sq z) / 2 -
    (sq_sqrt (exp_pos z).le) / 2 - (sq_sqrt (exp_pos (-z)).le) / 2

private theorem deficit_le (z a b : ℝ) (he : a ^ 2 + b ^ 2 = 1) :
    1 - ratio z ≤ ((1 - a) * √(exp z) + (1 - b) * √(exp (-z))) ^ 2 / 2 := by
  have hp := radius_pos z
  have ht := sq_sqrt (exp_pos z).le
  have hu := sq_sqrt (exp_pos (-z)).le
  have hn : radius z ≤ √(exp z) + √(exp (-z)) := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [radius_sq z, ht, hu, roots_mul z]
  have hl : a * √(exp z) + b * √(exp (-z)) ≤ radius z := by
    apply le_of_sq_le_sq _ hp.le
    have h : (a * √(exp z) + b * √(exp (-z))) ^ 2 +
        (b * √(exp z) - a * √(exp (-z))) ^ 2 = radius z ^ 2 := by
      rw [radius_sq]
      linear_combination (√(exp z) ^ 2 + √(exp (-z)) ^ 2) * he + ht + hu
    linarith only [h, sq_nonneg (b * √(exp z) - a * √(exp (-z)))]
  rw [deficit_sqrt]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hn)
    (by linarith only [hl]) 2) (by norm_num)

private theorem deficit_poly (z a b : ℝ) :
    ((1 - a) * √(exp z) + (1 - b) * √(exp (-z))) ^ 2 / 2 =
      (1 - a) ^ 2 / 2 * exp z + (1 - b) ^ 2 / 2 * exp (-z) + (1 - a) * (1 - b) := by
  linear_combination (1 - a) ^ 2 / 2 * sq_sqrt (exp_pos z).le +
    (1 - b) ^ 2 / 2 * sq_sqrt (exp_pos (-z)).le + (1 - a) * (1 - b) * roots_mul z

/-- Choose the supporting direction parallel to the two square roots at t.
The resulting quadratic expands into two linear terms and the constant test. -/
theorem deficit_test : Test (fun z ↦ 1 - ratio z) := by
  refine ⟨fun z ↦ sub_nonneg.mpr (ratio_bounds z).2,
    ⟨1, fun z ↦ sub_le_self _ (c₀_pos.le.trans (ratio_bounds z).1)⟩, ?_⟩
  intro t
  let a := √(exp t) / radius t
  let b := √(exp (-t)) / radius t
  have hp := radius_pos t
  have he : a ^ 2 + b ^ 2 = 1 := by
    unfold a b
    rw [div_pow, div_pow, ← add_div, sq_sqrt (exp_pos _).le, sq_sqrt (exp_pos _).le,
      ← radius_sq, div_self (by positivity)]
  have ha : a ≤ 1 := by nlinarith only [he, sq_nonneg b]
  have hb : b ≤ 1 := by nlinarith only [he, sq_nonneg a]
  have hk := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
  obtain ⟨c, d, hc, hd, ht, hl⟩ := (Test.one.scale hk).support t
  refine ⟨(1 - a) ^ 2 / 2 + c, (1 - b) ^ 2 / 2 + d, by positivity, by positivity, ?_, ?_⟩
  · have h : a * √(exp t) + b * √(exp (-t)) = radius t := by
      unfold a b
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← sq, ← sq,
        sq_sqrt (exp_pos _).le, sq_sqrt (exp_pos _).le, ← radius_sq, sq, mul_div_cancel_right₀ _
          hp.ne']
    have h' : √(exp t) + √(exp (-t)) - radius t =
        (1 - a) * √(exp t) + (1 - b) * √(exp (-t)) := by linarith only [h]
    rw [deficit_sqrt, h', deficit_poly]
    linarith only [ht]
  · intro z
    refine (deficit_le z a b he).trans ?_
    rw [deficit_poly]
    linarith only [hl z]

end

end

end Papers.arxiv_2611_05981.SoftField
