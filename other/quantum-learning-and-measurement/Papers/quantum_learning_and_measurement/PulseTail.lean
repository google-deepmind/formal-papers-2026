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

public import Papers.quantum_learning_and_measurement.PulseLevel

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform finite-pulse error on the entire real frequency axis

The absolute value of the denominator is at least the width, including
exact resonance. The omitted incoming and outgoing portions are estimated
by their explicit endpoint errors. Distance conservation then compares a
true finite-time path with the ideal path without any bound on detuning.
-/

noncomputable section
namespace QuantumLearning.Pulse
open Real Filter Topology MeasureTheory Set Submodule
open scoped InnerProductSpace
open Complex (I)
open QuantumLearning.Band (edge)

/-- `tailError` is given by `(|primitive a T - a| + |drive a T|) / a`. -/
def tailError (a T : ℝ) : ℝ := (|primitive a T - a| + |drive a T|) / a

lemma tailError_limit {a : ℝ} (ha : 0 < a) : Tendsto (tailError a) atTop (𝓝 0) := by
  simpa only [sub_self, abs_zero, add_zero, zero_div] using!
    (((primitive_top ha).sub_const a).abs.add (drive_top ha).abs).div_const a

lemma denominator_bound {a : ℝ} (ha : 0 < a) (u : ℝ) : a ≤ ‖(u : ℂ) - I * a‖ := by
  simpa [abs_of_pos ha] using Complex.abs_im_le_norm ((u : ℂ) - I * a)

lemma norm_register_difference (a u t b : ℝ) :
    ‖register a u t - (u + I * b) / (u - I * a)‖ =
      |primitive a t - b| / ‖(u : ℂ) - I * a‖ := by
  rw [register, ← sub_div, add_sub_add_left_eq_sub, ← mul_sub, ← Complex.ofReal_sub,
    norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

lemma norm_auxiliary (a u t : ℝ) : ‖auxiliary a u t‖ = |drive a t| / ‖(u : ℂ) - I * a‖ := by
  rw [auxiliary, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs]

lemma initial_error {a : ℝ} (ha : 0 < a) (u T : ℝ) :
    ‖register a u (-T) - 1‖ + ‖auxiliary a u (-T)‖ ≤ tailError a T := by
  have he := norm_register_difference a u (-T) (-a)
  rw [Complex.ofReal_neg, mul_neg, ← sub_eq_add_neg, div_self (denom_ne ha u)] at he
  have hd : drive a (-T) = drive a T := by simp [drive]
  have hp : primitive a (-T) = -primitive a T := by simp [primitive]
  rw [he, norm_auxiliary, hd, hp, neg_sub_neg, abs_sub_comm a, ← add_div]
  exact div_le_div_of_nonneg_left (by positivity) ha (denominator_bound ha _)

lemma terminal_error {a : ℝ} (ha : 0 < a) (u T : ℝ) :
    ‖register a u T - phase a u‖ + ‖auxiliary a u T‖ ≤ tailError a T := by
  rw [phase, norm_register_difference, norm_auxiliary, ← add_div]
  exact div_le_div_of_nonneg_left (by positivity) ha (denominator_bound ha _)

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable (J : E →ₗᵢ[ℂ] V) (w : V)

lemma ideal_distance (hw : ‖w‖ = 1) (a : Pole) {v x : E} (hv : ‖v‖ = 1) (hx : ‖x‖ = 1)
    (ξ c t : ℝ) (z : ℂ) :
    ‖idealPath J w a v x ξ c t - (J x + (z - 1) • ⟪v, x⟫_ℂ • J v)‖ ≤
      ‖register a.val.im (ξ - a.val.re) (t - c) - z‖ +
      ‖auxiliary a.val.im (ξ - a.val.re) (t - c)‖ := by
  have h : ‖⟪v, x⟫_ℂ‖ ≤ 1 := by simpa [hv, hx] using norm_inner_le_norm (𝕜 := ℂ) v x
  have he : idealPath J w a v x ξ c t - (J x + (z - 1) • ⟪v, x⟫_ℂ • J v) =
      (register a.val.im (ξ - a.val.re) (t - c) - z) • ⟪v, x⟫_ℂ • J v +
      auxiliary a.val.im (ξ - a.val.re) (t - c) • ⟪v, x⟫_ℂ • w := by
    unfold idealPath
    module
  rw [he]
  apply (norm_add_le _ _).trans
  simp only [norm_smul, hw, J.norm_map, hv, mul_one]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) h)
    (mul_le_of_le_one_right (norm_nonneg _) h)

variable [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
lemma incoming_bound (hw : ‖w‖ = 1) (a : Pole) {v x : E} (hv : ‖v‖ = 1) (hx : ‖x‖ = 1)
    (ξ b T : ℝ) :
    ‖idealPath J w a v x ξ (b + T) b - J x‖ ≤ tailError a.val.im T := by
  have h := ideal_distance J w hw a hv hx ξ (b + T) b 1
  rw [sub_self, zero_smul, add_zero, show b - (b + T) = -T by ring] at h
  exact h.trans (initial_error a.property _ _)

lemma outgoing_bound (hw : ‖w‖ = 1) (a : Pole) {v x : E} (hv : ‖v‖ = 1) (hx : ‖x‖ = 1)
    (ξ b T : ℝ) :
    ‖idealPath J w a v x ξ (b + T) (b + 2 * T) -
      J (gate (ℂ ∙ v) (allpass a ξ) x)‖ ≤ tailError a.val.im T := by
  rw [gate, starProjection_unit_singleton ℂ hv, map_add, map_smul, map_smul, allpass_real]
  have h := ideal_distance J w hw a hv hx ξ (b + T) (b + 2 * T) (phase a.val.im (ξ - a.val.re))
  rw [show b + 2 * T - (b + T) = T by ring] at h
  exact h.trans (terminal_error a.property _ _)

omit [FiniteDimensional ℂ E] in
lemma path_comparison (hw : ‖w‖ = 1) (ho : ∀ y, ⟪w, J y⟫_ℂ = 0)
    (a : Pole) {v x : E} (hv : ‖v‖ = 1)
    (ξ b T : ℝ) (hT : 0 ≤ T) {y : ℝ → V}
    (hy : PathOn (generator (control a (J v) w (b + T)) w (edge ξ)) b (b + 2 * T) y) :
    ‖y (b + 2 * T) - idealPath J w a v x ξ (b + T) (b + 2 * T)‖ =
      ‖y b - idealPath J w a v x ξ (b + T) b‖ := by
  have hf := idealPath_solution J w hw ho a hv x ξ (b + T) b (b + 2 * T)
  exact hy.distance_eq hf (by linarith) (generator_skew (control_skew a (J v) w (b + T)) w ξ)

omit [FiniteDimensional ℂ E] [InnerProductSpace ℂ V] in
lemma transfer_triangle {u v x y z z' : V} {τ : ℝ}
    (h₁ : ‖x - u‖ ≤ τ) (h₂ : ‖y - v‖ ≤ τ) (he : ‖z' - y‖ = ‖z - x‖) :
    ‖z' - v‖ ≤ ‖z - u‖ + 2 * τ := by
  have h₃ := norm_sub_le_norm_sub_add_norm_sub z' y v
  have h₄ := norm_sub_le_norm_sub_add_norm_sub z u x
  rw [norm_sub_rev u x] at h₄
  linarith only [h₁, h₂, h₃, h₄, he]

/-- The same auxiliary level may be reused. The initial state y b need
not have an empty auxiliary component. Its existing error is simply added. -/
theorem truncated_error (hw : ‖w‖ = 1) (ho : ∀ y, ⟪w, J y⟫_ℂ = 0)
    (a : Pole) {v x : E} (hv : ‖v‖ = 1) (hx : ‖x‖ = 1)
    (ξ b T : ℝ) (hT : 0 ≤ T) {y : ℝ → V}
    (hy : PathOn (generator (control a (J v) w (b + T)) w (edge ξ)) b (b + 2 * T) y) :
    ‖y (b + 2 * T) - J (gate (ℂ ∙ v) (allpass a ξ) x)‖ ≤
      ‖y b - J x‖ + 2 * tailError a.val.im T := by
  have hi := incoming_bound J w hw a hv hx ξ b T
  have ho' := outgoing_bound J w hw a hv hx ξ b T
  have hd := path_comparison J w hw ho a (x := x) hv ξ b T hT hy
  exact transfer_triangle hi ho' hd

omit [FiniteDimensional ℂ E] in
/-- Squared-drive integral over the actual finite interval. -/
theorem truncated_power (hw : ‖w‖ = 1) (ho : ∀ y, ⟪w, J y⟫_ℂ = 0)
    (a : Pole) {v : E} (hv : ‖v‖ = 1) (x : E) (b T : ℝ) :
    (∫ t in b..b + 2 * T, ‖control a (J v) w (b + T) t (J x)‖ ^ 2) =
      2 * primitive a.val.im T * ‖(ℂ ∙ v).starProjection x‖ ^ 2 := by
  simp_rw [control_power J w hw ho]
  rw [intervalIntegral.integral_mul_const, starProjection_unit_singleton ℂ hv,
    norm_smul, hv, mul_one]
  have he : (∫ t in b..b + 2 * T, drive a.val.im (t - (b + T)) ^ 2) =
      2 * primitive a.val.im T := by
    rw [intervalIntegral.integral_comp_sub_right (fun t => drive a.val.im t ^ 2),
      show b - (b + T) = -T by ring, show b + 2 * T - (b + T) = T by ring]
    have hc : Continuous (drive a.val.im) :=
      continuous_iff_continuousAt.mpr fun t => (drive_deriv _ t).continuousAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => primitive_deriv _ t)
      ((hc.pow 2).intervalIntegrable _ _)]
    simp [primitive, two_mul]
  rw [he]

end QuantumLearning.Pulse


end

end Papers.quantum_learning_and_measurement
