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

public import Mathlib.Analysis.Calculus.DSlope
public import Papers.quantum_learning_and_measurement.WordContourDisk
public import Papers.quantum_learning_and_measurement.WordContourScalar
public import Mathlib.Analysis.InnerProductSpace.LinearMap

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two coefficients on the weighted contour

Apply the mean value theorem to two scalar holomorphic inner products.
Their real parts support the squared norms of the amplitude and its
divided difference. This proves the required part of Parseval for an
arbitrary complex Hilbert space without constructing the full series.
-/

noncomputable section
namespace QuantumLearning.WordContour
open Real Metric
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem support_bound (a b : E) :
    2 * (innerSL ℂ a b).re ≤ ‖a‖^2 + ‖b‖^2 - ‖b-a‖^2 := by
  rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, innerSL_apply_apply]
  linarith only

/-- The squared norms of the constant and linear coefficients consume
at most the entire boundary budget. -/
theorem two_coefficients {F : ℂ → E} {C : ℝ}
    (hf : AnalyticOnNhd ℂ F (closedBall 0 1))
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖F z‖^2 ≤ C) :
    ‖F 0‖^2 + ‖deriv F 0‖^2 ≤ C := by
  let H := fun z => innerSL ℂ (F 0) (F z) + innerSL ℂ (deriv F 0) (dslope F 0 z)
  have hh : AnalyticOnNhd ℂ H (closedBall 0 1) := by
    intro z hz
    exact (((innerSL ℂ (F 0)).analyticAt _).fun_comp (hf z hz)).fun_add
      (((innerSL ℂ (deriv F 0)).analyticAt _).fun_comp (hf.dslope 0 z hz))
  have ha : ContinuousOn H (closedBall 0 |(1 : ℝ)|) := by simpa using hh.continuousOn
  have hi : CircleIntegrable (fun z => (H z).re) 0 1 :=
    ((Complex.continuous_re.comp_continuousOn ha).mono sphere_subset_closedBall).circleIntegrable'
  have h : circleAverage (fun z => (H z).re) 0 1 ≤ (‖F 0‖^2 + ‖deriv F 0‖^2 + C)/2 := by
    apply circleAverage_mono_on_of_le_circle hi
    intro z hz
    have hz' : ‖z‖ = 1 := by simpa using mem_sphere_zero_iff_norm.mp hz
    have he : ‖F z - F 0‖ = ‖dslope F 0 z‖ := by
      rw [← sub_smul_dslope, norm_smul, sub_zero, hz', one_mul]
    have h₁ := support_bound (F 0) (F z)
    rw [he] at h₁
    dsimp only [H]
    rw [Complex.add_re]
    linarith only [h₁, support_bound (deriv F 0) (dslope F 0 z),
      sq_nonneg ‖dslope F 0 z - deriv F 0‖, hb z hz']
  rw [real_mean hh] at h
  dsimp only [H] at h
  rw [dslope_same, Complex.add_re, innerSL_apply_apply, innerSL_apply_apply,
    ← RCLike.re_to_complex, ← RCLike.re_to_complex, inner_self_eq_norm_sq,
    inner_self_eq_norm_sq] at h
  linarith only [h]

/-- Multiplication by the analytic exponential removes a pointwise
logarithmic bound. The derivative of G must vanish at the origin. -/
theorem weighted_bound {F : ℂ → E} {G : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ F (closedBall 0 1))
    (hg : AnalyticOnNhd ℂ G (closedBall 0 1)) (hg' : HasDerivAt G 0 0)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖F z‖^2 ≤ Real.exp (G z).re) :
    ‖F 0‖^2 + ‖deriv F 0‖^2 ≤ Real.exp (G 0).re := by
  let W := fun z => Complex.exp ((-1/2) * G z)
  have hw : AnalyticOnNhd ℂ W (closedBall 0 1) := by
    intro z hz
    exact (analyticAt_const.fun_mul (hg z hz)).cexp'
  have hw' : HasDerivAt W 0 0 := by
    have h := (hg'.const_mul (-1/2)).cexp
    rw [mul_zero, mul_zero] at h
    exact h
  have hw2 : ∀ z, ‖W z‖^2 = (Real.exp (G z).re)⁻¹ := by
    intro z
    dsimp only [W]
    rw [Complex.norm_exp, sq, ← Real.exp_add, ← Real.exp_neg]
    congr 1
    norm_num [Complex.mul_re]
    ring
  have ha : AnalyticOnNhd ℂ (fun z => W z • F z) (closedBall 0 1) :=
    fun z hz => (hw z hz).fun_smul (hf z hz)
  have h₁ : ∀ z : ℂ, ‖z‖ = 1 → ‖W z • F z‖^2 ≤ 1 := by
    intro z hz
    rw [norm_smul, mul_pow, hw2, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
    exact hb z hz
  have h := two_coefficients ha h₁
  have h₀ := (hf 0 (by simp)).differentiableAt.hasDerivAt
  rw [(hw'.fun_smul h₀).deriv, zero_smul, add_zero, norm_smul, norm_smul,
    mul_pow, mul_pow, hw2, ← mul_add, inv_mul_le_iff₀ (Real.exp_pos _), mul_one] at h
  exact h

variable {A : ℂ → E} {r M J K : ℝ}

/-- Angular estimate for an entire amplitude at an arbitrary radius r.
The hypothesis is the exponential bound after rescaling z = r w. -/
theorem contour_bound (ha : ∀ z, AnalyticAt ℂ A z)
    (h₀ : ‖A 0‖ ^ 2 = 1) (hj : J ≤ 4 * ‖deriv A 0‖ ^ 2)
    (hb : ∀ w : ℂ, ‖A (r*w)‖^2 ≤ Real.exp (max (‖w‖^2) |w.im| * K)) :
    1 + J/4 * (3*r/5)^2 ≤ Real.exp (K*(444/1075)) := by
  let F := fun z => A (r * contour z)
  let G := fun z => (K : ℂ) * lift z
  have hf : AnalyticOnNhd ℂ F (closedBall 0 1) := by
    intro z hz
    exact (ha _).fun_comp (analyticAt_const.fun_mul (contour_analytic z hz))
  have hg : AnalyticOnNhd ℂ G (closedBall 0 1) :=
    fun z hz => analyticAt_const.fun_mul (lift_analytic z hz)
  have hg' : HasDerivAt G 0 0 := by
    have h := lift_deriv.const_mul (K : ℂ)
    rw [mul_zero] at h
    exact h
  have hre : ∀ z, (G z).re = K*(lift z).re := by
    intro z
    simp [G, Complex.mul_re]
  have hf' : deriv F 0 = ((r : ℂ)*(3/5)) • deriv A 0 := by
    have h := HasDerivAt.scomp (h := fun z => (r : ℂ) * contour z) (g₁ := A) (0 : ℂ)
      (ha _).differentiableAt.hasDerivAt (contour_deriv.const_mul (r : ℂ))
    simp only [contour_zero, mul_zero] at h
    exact h.deriv
  have hbd : ∀ z : ℂ, ‖z‖ = 1 → ‖F z‖^2 ≤ Real.exp (G z).re := by
    intro z hz
    rw [hre, lift_re hz, mul_comm K]
    have h := hb (contour z)
    rw [max_eq_left (contour_im hz)] at h
    exact h
  have h := weighted_bound hf hg hg' hbd
  have hF : F 0 = A 0 := by simp [F]
  rw [hF, h₀, hf', norm_smul, mul_pow, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, norm_div, Complex.norm_ofNat, Complex.norm_ofNat,
    hre, lift_zero, Complex.div_ofNat_re, show (444 : ℂ).re = 444 by norm_num] at h
  refine le_trans ?_ h
  linarith only [mul_le_mul_of_nonneg_right hj (sq_nonneg r)]

/-- The factor ten from the normalized amplitude bound (1a).
A positive M gives strict slack for each test. -/
theorem information_bound (hM : 0 < M) (ha : ∀ z, AnalyticAt ℂ A z)
    (h₀ : ‖A 0‖ ^ 2 = 1) (hj : J ≤ 4 * ‖deriv A 0‖ ^ 2) (hk : K ≤ 31 / 20)
    (hb : ∀ z : ℂ, ‖A z‖^2 ≤
      Real.exp (max (‖z / (1 / (M : ℂ))‖^2) |(z / (1 / (M : ℂ))).im| * K)) :
    J < 10*M^2 := by
  apply factor_ten hM
  have hr : 1/(M : ℂ) ≠ 0 := one_div_ne_zero (Complex.ofReal_ne_zero.mpr hM.ne')
  rw [show 3/(5*M) = 3*(1/M)/5 by ring]
  refine contour_bound ha h₀ hj ?_
  intro w
  rw [Complex.ofReal_div, Complex.ofReal_one]
  have h := hb (1/(M : ℂ)*w)
  rw [mul_div_cancel_left₀ _ hr] at h
  exact h.trans (Real.exp_le_exp_of_le
    (mul_le_mul_of_nonneg_left hk ((sq_nonneg _).trans (le_max_left _ _))))

end QuantumLearning.WordContour

end

end Papers.quantum_learning_and_measurement
