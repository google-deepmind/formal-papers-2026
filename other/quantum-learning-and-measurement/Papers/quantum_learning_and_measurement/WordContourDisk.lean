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

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A rational contour and an explicit analytic extension

The mean and the analytic weight can both be obtained from a rational
function. This also checks the normalization without a Fourier limit.
-/

noncomputable section
namespace QuantumLearning.WordContour
open Metric Real
open scoped ComplexConjugate

/-- Quartic denominator of the rational contour. -/
def den (z : ℂ) : ℂ := 40 + 13*z^2 - 3*z^4

/-- Rational function used to parametrize the contour. -/
def contour (z : ℂ) : ℂ := 24*z / den z

/-- Real part on the unit circle is the squared norm of the contour. -/
def lift (z : ℂ) : ℂ := 12*(1480 - 559*z^2 + 111*z^4) / den z / 1075

theorem no_pole {z : ℂ} (hz : ‖z‖ ≤ 1) : den z ≠ 0 := by
  intro h
  have he : (40 : ℂ) = 3*z^4 - 13*z^2 := by unfold den at h; linear_combination h
  have hh := norm_sub_le (3*z^4) (13*z^2)
  rw [← he, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_ofNat,
    Complex.norm_ofNat, Complex.norm_ofNat] at hh
  linarith only [hh, pow_le_pow_left₀ (norm_nonneg _) hz 2,
    pow_le_pow_left₀ (norm_nonneg _) hz 4]

private theorem den_analytic (z : ℂ) : AnalyticAt ℂ den z := by
  have h : AnalyticAt ℂ (fun z : ℂ => z) z := analyticAt_id
  exact (analyticAt_const.fun_add (analyticAt_const.fun_mul (h.fun_pow 2))).fun_sub
    (analyticAt_const.fun_mul (h.fun_pow 4))

theorem contour_analytic : AnalyticOnNhd ℂ contour (closedBall 0 1) := by
  intro z hz
  exact (analyticAt_const.fun_mul analyticAt_id).fun_div (den_analytic z)
    (no_pole (mem_closedBall_zero_iff.mp hz))

theorem lift_analytic : AnalyticOnNhd ℂ lift (closedBall 0 1) := by
  intro z hz
  have h : AnalyticAt ℂ (fun z : ℂ => z) z := analyticAt_id
  refine (AnalyticAt.fun_div (AnalyticAt.fun_div ?_ (den_analytic z)
    (no_pole (mem_closedBall_zero_iff.mp hz))) analyticAt_const (by norm_num))
  exact analyticAt_const.fun_mul
    ((analyticAt_const.fun_sub (analyticAt_const.fun_mul (h.fun_pow 2))).fun_add
      (analyticAt_const.fun_mul (h.fun_pow 4)))

@[simp] theorem contour_zero : contour 0 = 0 := by simp [contour]

@[simp] theorem lift_zero : lift 0 = 444/1075 := by norm_num [lift, den]

private theorem den_deriv : HasDerivAt den 0 0 := by
  have h := hasDerivAt_id' (0 : ℂ)
  have hh := (((hasDerivAt_const (0 : ℂ) (40 : ℂ)).fun_add
    ((h.fun_pow 2).const_mul 13)).fun_sub ((h.fun_pow 4).const_mul 3))
  norm_num at hh
  exact hh

theorem contour_deriv : HasDerivAt contour (3/5) 0 := by
  have h := ((hasDerivAt_id' (0 : ℂ)).const_mul 24).fun_div den_deriv (by norm_num [den])
  norm_num [contour, den] at h ⊢
  exact h

theorem lift_deriv : HasDerivAt lift 0 0 := by
  have h := hasDerivAt_id' (0 : ℂ)
  have h' := ((((hasDerivAt_const (0 : ℂ) (1480 : ℂ)).fun_sub
    ((h.fun_pow 2).const_mul 559)).fun_add ((h.fun_pow 4).const_mul 111)).const_mul 12)
  have hh := (h'.fun_div den_deriv (by norm_num [den])).div_const 1075
  norm_num at hh
  exact hh

theorem reciprocal_im {z : ℂ} (hz : ‖z‖ = 1) :
    (contour z)⁻¹.im = -(3*z.im - z.im^3)/2 := by
  have h0 : z ≠ 0 := by intro h; simp [h] at hz
  have he : (contour z)⁻¹ = (40*conj z + 13*z - 3*z^3)/24 := by
    rw [contour, inv_div, den, ← Complex.inv_eq_conj hz]
    field_simp
  have hs : z.re*z.re + z.im*z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  rw [he, Complex.div_ofNat_im, pow_succ z 2, sq z]
  norm_num [Complex.mul_im, Complex.mul_re]
  linarith only [congrArg (fun a : ℝ => z.im*a) hs]

theorem contour_im {z : ℂ} (hz : ‖z‖ = 1) : |(contour z).im| ≤ ‖contour z‖^2 := by
  have hx := (Complex.abs_im_le_norm z).trans_eq hz
  have hb : |(contour z)⁻¹.im| ≤ 1 := by
    rw [reciprocal_im hz, abs_le]
    obtain ⟨hu, hv⟩ := abs_le.mp hx
    constructor
    · linarith only [mul_nonneg (sq_nonneg (z.im-1)) (show 0 ≤ z.im+2 by linarith)]
    · linarith only [mul_nonneg (sq_nonneg (z.im+1)) (show 0 ≤ 2-z.im by linarith)]
  have h0 : z ≠ 0 := by intro h; simp [h] at hz
  have hp : 0 < Complex.normSq (contour z) :=
    Complex.normSq_pos.mpr (div_ne_zero (mul_ne_zero (by norm_num) h0) (no_pole hz.le))
  rw [Complex.inv_im, abs_div, abs_neg, abs_of_pos hp, div_le_iff₀ hp, one_mul,
    Complex.normSq_eq_norm_sq] at hb
  exact hb

private theorem boundary_pair {w : ℂ} (hw : ‖w‖ = 1) :
    ((1480 - 559*w + 111*w^2) * conj (40 + 13*w - 3*w^2)).re = 51600 := by
  have h : w * conj w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw, one_pow, Complex.ofReal_one]
  have he : (1480 - 559*w + 111*w^2) * conj (40 + 13*w - 3*w^2) =
      51600 + 20917*(conj w - w) + 4440*(w^2 - conj (w^2)) +
        (w*conj w - 1) * (1443*w + 1677*conj w - 333*(w*conj w) - 7600) := by
    simp only [map_sub, map_add, map_mul, map_ofNat, map_pow]
    ring
  rw [he, h]
  norm_num [Complex.mul_re]
  rw [← map_pow, Complex.conj_re, sub_self]

theorem lift_re {z : ℂ} (hz : ‖z‖ = 1) : (lift z).re = ‖contour z‖^2 := by
  have hw : ‖z^2‖ = 1 := by rw [norm_pow, hz, one_pow]
  have h := boundary_pair hw
  rw [← pow_mul, show 2*2 = 4 by rfl, ← den, Complex.mul_re, Complex.conj_re,
    Complex.conj_im] at h
  rw [lift, Complex.div_ofNat_re, Complex.div_re, ← add_div, contour,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_div, Complex.normSq_mul, Complex.normSq_ofNat,
    Complex.normSq_eq_norm_sq z, hz]
  rw [Complex.mul_re (12 : ℂ), Complex.mul_im (12 : ℂ)]
  norm_num at h ⊢
  have hp := (Complex.normSq_pos.mpr (no_pole hz.le)).ne'
  field_simp at h ⊢
  linarith only [h]

theorem real_mean {F : ℂ → ℂ} (h : AnalyticOnNhd ℂ F (closedBall 0 1)) :
    circleAverage (fun z => (F z).re) 0 1 = (F 0).re := by
  have ha : AnalyticOnNhd ℂ F (closedBall 0 |(1 : ℝ)|) := by simpa
  have hi : CircleIntegrable F 0 1 :=
    (ha.continuousOn.mono sphere_subset_closedBall).circleIntegrable'
  have hd := (ha.differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl
  change circleAverage (Complex.reCLM ∘ F) 0 1 = _
  rw [Complex.reCLM.circleAverage_comp_comm hi, hd.circleAverage]
  rfl

theorem contour_mean : circleAverage (fun z => ‖contour z‖^2) 0 1 = 444/1075 := by
  have he : Set.EqOn (fun z => (lift z).re) (fun z => ‖contour z‖^2)
      (sphere 0 |(1 : ℝ)|) := by
    intro z hz
    exact lift_re (by simpa using mem_sphere_zero_iff_norm.mp hz)
  rw [← circleAverage_congr_sphere he, real_mean lift_analytic, lift_zero]
  norm_num

end QuantumLearning.WordContour

end

end Papers.quantum_learning_and_measurement
