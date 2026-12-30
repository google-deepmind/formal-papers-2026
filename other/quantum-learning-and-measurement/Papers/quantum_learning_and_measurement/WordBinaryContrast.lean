/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.WordBinaryAffine
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Lower bounds for the complex contrast and the visibility

The inequality for the hyperbolic sine follows from the product of the
sines of the sum and difference. It holds without a radius restriction.
Two exponential tangent lines give the constants on the two ranges of v.
-/

noncomputable section
namespace QuantumLearning.WordBinary

theorem sinh_norm_sq (z : ℂ) :
    ‖Complex.sinh z‖ ^ 2 = Real.sinh z.re ^ 2 + Real.sin z.im ^ 2 := by
  have he : Complex.sinh z =
      ((Real.sinh z.re * Real.cos z.im : ℝ) : ℂ) +
      ((Real.cosh z.re * Real.sin z.im : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [← z.re_add_im]
    rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
    push_cast
    ring
  rw [he, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  have hc : Real.cos z.im ^ 2 = 1 - Real.sin z.im ^ 2 := by
    linarith only [Real.sin_sq_add_cos_sq z.im]
  linear_combination (Real.sin z.im ^ 2) * Real.cosh_sq z.re + (Real.sinh z.re ^ 2) * hc

private theorem sin_diff (x y : ℝ) : Real.sin (x + y) * Real.sin (x - y) =
    Real.sin x ^ 2 - Real.sin y ^ 2 := by
  rw [Real.sin_add, Real.sin_sub]
  linear_combination Real.sin x ^ 2 * Real.sin_sq_add_cos_sq y -
    Real.sin y ^ 2 * Real.sin_sq_add_cos_sq x

theorem sinh_lower (z : ℂ) : Real.sin ‖z‖ ≤ ‖Complex.sinh z‖ := by
  have hi := Complex.abs_im_le_norm z
  have h₁ : 0 ≤ ‖z‖ + z.im := by linarith only [(abs_le.mp hi).1]
  have h₂ : 0 ≤ ‖z‖ - z.im := sub_nonneg.mpr (abs_le.mp hi).2
  have hs : Real.sin ‖z‖ ^ 2 - Real.sin z.im ^ 2 ≤ z.re ^ 2 := by
    rw [← sin_diff]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine (mul_le_mul Real.abs_sin_le_abs Real.abs_sin_le_abs
      (abs_nonneg _) (abs_nonneg _)).trans_eq ?_
    rw [abs_of_nonneg h₁, abs_of_nonneg h₂, ← sq_sub_sq, Complex.sq_norm,
      Complex.normSq_apply]
    ring
  have hx : z.re ^ 2 ≤ Real.sinh z.re ^ 2 := by
    rcases le_total 0 z.re with ht | ht
    · exact pow_le_pow_left₀ ht (Real.self_le_sinh_iff.mpr ht) 2
    · exact (neg_sq z.re).symm.le.trans
        ((pow_le_pow_left₀ (neg_nonneg.mpr ht)
          (neg_le_neg (Real.sinh_le_self_iff.mpr ht)) 2).trans_eq (neg_sq _))
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sinh_norm_sq]
  linarith only [hx, hs]

/-- `a` is given by `11 / 32`. -/
def a : ℝ := 11 / 32

theorem a_pos : 0 < a := by norm_num [a]

theorem exp_two_a : Real.exp (2 * a) ≤ 2 := by
  have h : 2 * a ≤ Real.log 2 := by unfold a; linarith only [Real.log_two_gt_d9]
  exact (Real.exp_le_exp.mpr h).trans_eq (Real.exp_log (by norm_num))

theorem visibility_low {v : ℝ} (hv : 0 < v) :
    a / √2 ≤ v * Real.exp (a / v - 1 - a) := by
  have he : Real.exp a ≤ √2 := by
    apply Real.le_sqrt_of_sq_le
    rw [sq, ← Real.exp_add, ← two_mul]
    exact exp_two_a
  rw [Real.exp_sub, ← mul_div_assoc]
  have h₁ : a ≤ v * Real.exp (a / v - 1) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a / v - 1)) hv.le
    rwa [sub_add_cancel, mul_div_cancel₀ _ hv.ne'] at h
  exact div_le_div₀ (a_pos.le.trans h₁) h₁ (Real.exp_pos _) he

theorem visibility_high {v : ℝ} (hv : 1 / 2 ≤ v) :
    1 / 4 ≤ v * Real.exp (a / v - 1 - a) := by
  have hv' : 0 < v := by linarith
  have he : Real.exp (1 - a) ≤ 2 :=
    (Real.exp_le_exp.mpr (by unfold a; norm_num : 1 - a ≤ 2 * a)).trans exp_two_a
  have h₁ : 1/2 ≤ v * Real.exp (a / v - 2 * a) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hv'.le)
    rw [mul_add, mul_sub, mul_div_cancel₀ _ hv'.ne']
    unfold a
    linarith
  rw [show a / v - 1 - a = (a / v - 2 * a) - (1 - a) by ring, Real.exp_sub,
    ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _)]
  linarith only [he, h₁]

private theorem small_sine {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 3 / 8) :
    125/128 * x ≤ Real.sin x := by
  apply le_trans _ (Real.sin_ge_sub_cube hx)
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hu 2) hx]

private theorem large_sine {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 3 / 4) :
    29/32 * x ≤ Real.sin x := by
  apply le_trans _ (Real.sin_ge_sub_cube hx)
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hu 2) hx]

theorem visibility {v k : ℝ} (hv : 0 < v) (hv' : v ≤ 1) (hk : 0 ≤ k) (hk' : k ≤ 3 / 2) :
    k / 9 ≤ Real.sin (k * v / 2) * Real.exp (a / v - 1 - a) := by
  have he := Real.exp_pos (a / v - 1 - a)
  rcases le_total v (1/2) with hl | hl
  · have hu : k * v / 2 ≤ 3/8 := by
      linarith only [mul_le_mul hk' hl hv.le (by norm_num)]
    have h₀ : (2 : ℝ)/9 ≤ 125/128 * (a / √2) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      have h : √2 ≤ (3 : ℝ)/2 := (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
      unfold a
      linarith only [h]
    have h₁ := h₀.trans (mul_le_mul_of_nonneg_left (visibility_low hv) (by norm_num))
    linarith only [mul_le_mul_of_nonneg_left h₁ hk,
      mul_le_mul_of_nonneg_right (small_sine (by positivity) hu) he.le]
  · have hu : k * v / 2 ≤ 3/4 := by
      linarith only [mul_le_mul hk' hv' hv.le (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left (visibility_high hl) hk, hk,
      mul_le_mul_of_nonneg_right (large_sine (by positivity) hu) he.le]


end QuantumLearning.WordBinary
end

end Papers.quantum_learning_and_measurement
