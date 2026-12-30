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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Cyclic hyperbolic secant pulses

Here `u` is the detuning from the pulse center and `a > 0` is the pulse width
in frequency units. Both complex amplitude derivatives are with respect to
real time. The derivative form of the Schrödinger equation is `ψ' = -i H ψ`.
-/

noncomputable section
namespace QuantumLearning.Pulse
open Real Filter Topology MeasureTheory
open Complex (I normSq)

/-- Real envelope, equal to a sech(at). -/
def drive (a t : ℝ) : ℝ := a / cosh (a * t)

/-- Antiderivative of the squared pulse envelope that vanishes at time zero. -/
def primitive (a t : ℝ) : ℝ := a * tanh (a * t)

/-- Register amplitude during the pulse. -/
def register (a u t : ℝ) : ℂ :=
  (u + I * primitive a t) / (u - I * a)

/-- Auxiliary amplitude during the pulse. -/
def auxiliary (a u t : ℝ) : ℂ := -(drive a t : ℂ) / (u - I * a)

/-- Ratio giving the terminal register phase for positive pulse scale. -/
def phase (a u : ℝ) : ℂ := (u + I * a) / (u - I * a)

/-- Both time-dependent Schrödinger equations, in the order register, auxiliary. -/
def Solves (a u : ℝ) (f g : ℝ → ℂ) : Prop :=
  ∀ t, HasDerivAt f (-I * (drive a t * g t)) t ∧
    HasDerivAt g (-I * (drive a t * f t + u * g t)) t

lemma drive_primitive_sq (a t : ℝ) :
    drive a t ^ 2 + primitive a t ^ 2 = a ^ 2 := by
  rw [drive, primitive, tanh_eq_sinh_div_cosh]
  have hn := (cosh_pos (a * t)).ne'
  field_simp
  rw [cosh_sq]
  ring

lemma primitive_deriv (a t : ℝ) :
    HasDerivAt (primitive a) (drive a t ^ 2) t := by
  have h : HasDerivAt (fun s : ℝ => a * s) a t := by
    simpa using (hasDerivAt_id' t).const_mul a
  have hq := h.sinh.div h.cosh (cosh_pos (a * t)).ne'
  unfold primitive
  simp only [tanh_eq_sinh_div_cosh]
  refine (hq.const_mul a).congr_deriv ?_
  rw [drive]
  have hn := (cosh_pos (a * t)).ne'
  field_simp
  rw [cosh_sq]
  ring

lemma drive_deriv (a t : ℝ) :
    HasDerivAt (drive a) (-(drive a t * primitive a t)) t := by
  have h : HasDerivAt (fun s : ℝ => a * s) a t := by
    simpa using (hasDerivAt_id' t).const_mul a
  refine ((hasDerivAt_const t a).div h.cosh (cosh_pos (a * t)).ne').congr_deriv ?_
  rw [drive, primitive, tanh_eq_sinh_div_cosh]
  ring

/-- Direct complex-valued solution, including the detuning term. -/
theorem sech_solves (a u : ℝ) : Solves a u (register a u) (auxiliary a u) := by
  intro t
  constructor
  · refine ((((primitive_deriv a t).ofReal_comp.const_mul I).const_add (u : ℂ)).div_const
      (u - I * a)).congr_deriv ?_
    rw [auxiliary, Complex.ofReal_pow]
    ring
  · refine (((drive_deriv a t).ofReal_comp.neg).div_const (u - I * a)).congr_deriv ?_
    rw [register, auxiliary, Complex.ofReal_neg, Complex.ofReal_mul]
    linear_combination (drive a t : ℂ) * primitive a t / (u - I * a) * Complex.I_sq

lemma normSq_plus_I (u v : ℝ) : normSq (u + I * v) = u ^ 2 + v ^ 2 := by
  simp [Complex.normSq_apply, sq]

lemma normSq_minus_I (u v : ℝ) : normSq (u - I * v) = u ^ 2 + v ^ 2 := by
  simp [Complex.normSq_apply, sq]

lemma denom_ne {a : ℝ} (ha : 0 < a) (u : ℝ) : (u : ℂ) - I * a ≠ 0 := by
  rw [← Complex.normSq_pos, normSq_minus_I]
  positivity

theorem phase_normSq {a : ℝ} (ha : 0 < a) (u : ℝ) : normSq (phase a u) = 1 := by
  rw [phase, Complex.normSq_div, normSq_plus_I, normSq_minus_I, div_self (by positivity)]

theorem sech_normalized {a : ℝ} (ha : 0 < a) (u t : ℝ) :
    ‖register a u t‖ ^ 2 + ‖auxiliary a u t‖ ^ 2 = 1 := by
  simp only [← Complex.normSq_eq_norm_sq, register, auxiliary,
    Complex.normSq_div, normSq_plus_I, normSq_minus_I,
    Complex.normSq_neg, Complex.normSq_ofReal]
  rw [← add_div, div_eq_iff (by positivity : u ^ 2 + a ^ 2 ≠ 0)]
  linarith only [drive_primitive_sq a t]

private lemma cosh_top : Tendsto cosh atTop atTop := by
  refine tendsto_atTop_mono ?_ (Real.tendsto_exp_atTop.atTop_div_const (r := 2) (by norm_num))
  intro x
  rw [cosh_eq]
  linarith [exp_pos (-x)]

private lemma tanh_top : Tendsto tanh atTop (𝓝 1) := by
  have h := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).div_atTop cosh_top
  have k := h.const_sub 1
  rw [sub_zero] at k
  refine k.congr' (Eventually.of_forall fun t => ?_)
  change 1 - exp (-t) / cosh t = tanh t
  rw [← cosh_sub_sinh, tanh_eq_sinh_div_cosh]
  have hn := (cosh_pos t).ne'
  field_simp
  ring

lemma primitive_top {a : ℝ} (ha : 0 < a) : Tendsto (primitive a) atTop (𝓝 a) := by
  simpa only [mul_one] using!
    (tanh_top.comp (tendsto_id.const_mul_atTop ha)).const_mul a

lemma primitive_bot {a : ℝ} (ha : 0 < a) : Tendsto (primitive a) atBot (𝓝 (-a)) := by
  refine ((primitive_top ha).neg.comp tendsto_neg_atBot_atTop).congr'
    (Eventually.of_forall fun t => ?_)
  simp [primitive]

lemma drive_top {a : ℝ} (ha : 0 < a) : Tendsto (drive a) atTop (𝓝 0) :=
  (cosh_top.comp (tendsto_id.const_mul_atTop ha)).const_div_atTop a

lemma drive_bot {a : ℝ} (ha : 0 < a) : Tendsto (drive a) atBot (𝓝 0) := by
  refine ((drive_top ha).comp tendsto_neg_atBot_atTop).congr' (Eventually.of_forall fun t => ?_)
  simp [drive]

/-- The incoming state occupies only the register. -/
theorem sech_initial {a : ℝ} (ha : 0 < a) (u : ℝ) :
    Tendsto (register a u) atBot (𝓝 1) ∧ Tendsto (auxiliary a u) atBot (𝓝 0) := by
  constructor
  · have h := (((primitive_bot ha).ofReal.const_mul I).const_add (u : ℂ)).div_const
      (u - I * a)
    rw [Complex.ofReal_neg, mul_neg, ← sub_eq_add_neg, div_self (denom_ne ha u)] at h
    exact h
  · simpa using! ((drive_bot ha).ofReal.neg).div_const (u - I * a)

/-- The outgoing state carries precisely the claimed all-pass phase. -/
theorem sech_terminal {a : ℝ} (ha : 0 < a) (u : ℝ) :
    Tendsto (register a u) atTop (𝓝 (phase a u)) ∧
      Tendsto (auxiliary a u) atTop (𝓝 0) := by
  constructor
  · exact (((primitive_top ha).ofReal.const_mul I).const_add (u : ℂ)).div_const (u - I * a)
  · simpa using! ((drive_top ha).ofReal.neg).div_const (u - I * a)

/-- A nonnegative continuous derivative with finite limits of its primitive is
integrable on the whole line. This avoids any convention on divergent integrals. -/
lemma integrable_nonneg_deriv {f g : ℝ → ℝ} {m n : ℝ}
    (hd : ∀ t, HasDerivAt f (g t) t) (hc : Continuous g) (hp : ∀ t, 0 ≤ g t)
    (hb : Tendsto f atBot (𝓝 m)) (ht : Tendsto f atTop (𝓝 n)) : Integrable g := by
  refine integrable_of_intervalIntegral_norm_tendsto (n - m) (fun _ => hc.integrableOn_Ioc)
    tendsto_neg_atTop_atBot tendsto_id ?_
  refine (ht.sub (hb.comp tendsto_neg_atTop_atBot)).congr' (Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply, id_eq, Real.norm_eq_abs, abs_of_nonneg (hp _)]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _)).symm

theorem drive_sq_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun t => drive a t ^ 2) :=
  integrable_nonneg_deriv (primitive_deriv a)
    ((show Continuous (drive a) from continuous_iff_continuousAt.mpr
      fun t => (drive_deriv a t).continuousAt).pow 2)
    (fun _ => sq_nonneg _) (primitive_bot ha) (primitive_top ha)

theorem sech_energy {a : ℝ} (ha : 0 < a) :
    (∫ t : ℝ, drive a t ^ 2) = 2 * a := by
  rw [integral_of_hasDerivAt_of_tendsto (primitive_deriv a) (drive_sq_integrable ha)
    (primitive_bot ha) (primitive_top ha)]
  ring

theorem reference_energy {a : ℝ} (ha : 0 < a) (w : ℝ) :
    (∫ t : ℝ, drive a t ^ 2 * w) = 2 * a * w := by
  rw [integral_mul_const, sech_energy ha]

end QuantumLearning.Pulse


end

end Papers.quantum_learning_and_measurement
