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

public import Papers.quantum_learning_and_measurement.PulseODE
public import Papers.quantum_learning_and_measurement.PulseRank

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One auxiliary level and one register direction

A single rank-one detuning operator is fixed throughout the experiment.
These are the concrete generators and exact embedded incoming solutions
used for the finite-time construction.
-/

noncomputable section
namespace QuantumLearning.Pulse
open Filter Topology Real Set Submodule InnerProductSpace
open scoped InnerProductSpace ComplexConjugate
open Complex (I)
open QuantumLearning.Band (edge)

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Generator of the common control, including the known frequency shift.
The time center is c. -/
def control (a : Pole) (v w : V) (c t : ℝ) : V →L[ℂ] V :=
  (-I * drive a.val.im (t - c)) • (rankOne ℂ v w + rankOne ℂ w v) +
    (I * a.val.re) • rankOne ℂ w w

/-- `generator` is given by `K t - z • rankOne ℂ w w`. -/
def generator (K : ℝ → V →L[ℂ] V) (w : V) (z : ℂ) (t : ℝ) : V →L[ℂ] V :=
  K t - z • rankOne ℂ w w

lemma generator_apply (K : ℝ → V →L[ℂ] V) (w : V) (z : ℂ) (t : ℝ) (y : V) :
    generator K w z t y = K t y - z • ⟪w, y⟫_ℂ • w := rfl

lemma control_apply (a : Pole) (v w : V) (c t : ℝ) (y : V) :
    control a v w c t y =
      (-I * drive a.val.im (t - c)) • (⟪w, y⟫_ℂ • v + ⟪v, y⟫_ℂ • w) +
        (I * a.val.re) • ⟪w, y⟫_ℂ • w := rfl

lemma control_continuous (a : Pole) (v w : V) (c : ℝ) :
    Continuous (control a v w c) := by
  have h : Continuous (drive a.val.im) :=
    continuous_iff_continuousAt.mpr fun t => (drive_deriv _ t).continuousAt
  exact (continuous_const.mul
    (Complex.continuous_ofReal.comp (h.comp (continuous_id'.sub continuous_const)))).smul
      continuous_const |>.add continuous_const

lemma generator_continuous {K : ℝ → V →L[ℂ] V} (h : Continuous K) (w : V) (z : ℂ) :
    Continuous (generator K w z) := h.sub continuous_const

lemma auxiliary_inner (w y : V) : ⟪y, (rankOne ℂ w w) y⟫_ℂ = (Complex.normSq ⟪w, y⟫_ℂ : ℂ) := by
  rw [rankOne_apply, inner_smul_right, ← inner_conj_symm y w, Complex.mul_conj]

lemma control_skew (a : Pole) (v w : V) (c t : ℝ) (y : V) :
    (⟪y, control a v w c t y⟫_ℂ).re = 0 := by
  have h : (⟪w, y⟫_ℂ * ⟪y, v⟫_ℂ + ⟪v, y⟫_ℂ * ⟪y, w⟫_ℂ).im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    rw [map_add, map_mul, map_mul, inner_conj_symm, inner_conj_symm, inner_conj_symm,
      inner_conj_symm]
    ring
  rw [control_apply, inner_add_right, inner_smul_right, inner_add_right,
    inner_smul_right, inner_smul_right, inner_smul_right, ← rankOne_apply w w y,
    auxiliary_inner]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.ofReal_re]
  linear_combination drive a.val.im (t - c) * h

lemma generator_skew {K : ℝ → V →L[ℂ] V}
    (hk : ∀ t y, (⟪y, K t y⟫_ℂ).re = 0) (w : V) (x t : ℝ) (y : V) :
    (⟪y, generator K w (edge x) t y⟫_ℂ).re = 0 := by
  rw [generator_apply, inner_sub_right, inner_smul_right, ← rankOne_apply w w y, auxiliary_inner]
  simp [hk]

variable (J : E →ₗᵢ[ℂ] V) (w : V)

/-- A common reference input follows a constant path. Its missing coupling
is always a scalar multiple of the same unknown level. -/
theorem control_reference (ho : ∀ y, ⟪w, J y⟫_ℂ = 0) (a : Pole) (v x : E) (c t : ℝ) :
    control a (J v) w c t (J x) =
      (-I * drive a.val.im (t - c)) • ⟪v, x⟫_ℂ • w := by
  simp [control_apply, ho, J.inner_map_map]

theorem control_power (hw : ‖w‖ = 1) (ho : ∀ y, ⟪w, J y⟫_ℂ = 0)
    (a : Pole) (v x : E) (c t : ℝ) :
    ‖control a (J v) w c t (J x)‖ ^ 2 =
      drive a.val.im (t - c) ^ 2 * ‖⟪v, x⟫_ℂ‖ ^ 2 := by
  rw [control_reference J w ho]
  simp [norm_smul, hw, mul_pow]

/-- Embed the ideal scattering solution into the ambient Hilbert space. -/
def idealPath (a : Pole) (v x : E) (ξ c t : ℝ) : V :=
  J x + (register a.val.im (ξ - a.val.re) (t - c) - 1) • ⟪v, x⟫_ℂ • J v +
    auxiliary a.val.im (ξ - a.val.re) (t - c) • ⟪v, x⟫_ℂ • w

lemma idealPath_v (ho : ∀ y, ⟪w, J y⟫_ℂ = 0)
    (a : Pole) {v : E} (hv : ‖v‖ = 1) (x : E) (ξ c t : ℝ) :
    ⟪J v, idealPath J w a v x ξ c t⟫_ℂ =
      register a.val.im (ξ - a.val.re) (t - c) * ⟪v, x⟫_ℂ := by
  have hh : ⟪J v, w⟫_ℂ = 0 := inner_eq_zero_symm.mp (ho v)
  simp only [idealPath, inner_add_right, inner_smul_right, J.inner_map_map, hh,
    inner_self_eq_norm_sq_to_K, hv, RCLike.ofReal_one]
  ring

lemma idealPath_w (hw : ‖w‖ = 1) (ho : ∀ y, ⟪w, J y⟫_ℂ = 0)
    (a : Pole) (v x : E) (ξ c t : ℝ) :
    ⟪w, idealPath J w a v x ξ c t⟫_ℂ =
      auxiliary a.val.im (ξ - a.val.re) (t - c) * ⟪v, x⟫_ℂ := by
  simp [idealPath, inner_add_right, inner_smul_right, ho, inner_self_eq_norm_sq_to_K, hw]

theorem idealPath_deriv (hw : ‖w‖ = 1) (ho : ∀ y, ⟪w, J y⟫_ℂ = 0)
    (a : Pole) {v : E} (hv : ‖v‖ = 1) (x : E) (ξ c t : ℝ) :
    HasDerivAt (idealPath J w a v x ξ c)
      (generator (control a (J v) w c) w (edge ξ) t (idealPath J w a v x ξ c t)) t := by
  obtain ⟨hf, hg⟩ := sech_solves a.val.im (ξ - a.val.re) (t - c)
  have ht := (hasDerivAt_id' t).sub_const c
  have hf' := (hf.scomp t ht).sub_const 1
  have hg' := hg.scomp t ht
  refine (((hf'.smul_const (⟪v, x⟫_ℂ • J v)).const_add (J x)).add
    (hg'.smul_const (⟪v, x⟫_ℂ • w))).congr_deriv ?_
  rw [generator_apply, control_apply, idealPath_v J w ho a hv,
    idealPath_w J w hw ho, edge, Complex.ofReal_sub, one_smul, one_smul]
  module

theorem idealPath_solution (hw : ‖w‖ = 1) (ho : ∀ y, ⟪w, J y⟫_ℂ = 0)
    (a : Pole) {v : E} (hv : ‖v‖ = 1) (x : E) (ξ c b d : ℝ) :
    PathOn (generator (control a (J v) w c) w (edge ξ)) b d (idealPath J w a v x ξ c) :=
  PathOn.of_deriv (generator_continuous (control_continuous _ _ _ _) _ _)
    (idealPath_deriv J w hw ho a hv x ξ c)

end QuantumLearning.Pulse


end

end Papers.quantum_learning_and_measurement
