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

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Contour cancellation in the disk coordinate

The real frequency line parametrizes the circle with a missing point at one.
The square of the vanishing factor is a constant times the derivative of
the parametrization. Thus a holomorphic primitive on a slightly larger disk
and the improper fundamental theorem of calculus suffice.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open MeasureTheory Filter Metric Real
open scoped Topology

/-- The closed complex unit disk. -/
abbrev disk : Set ℂ := closedBall (0 : ℂ) 1

theorem mem_disk {z : ℂ} : z ∈ disk ↔ ‖z‖ ≤ 1 := by
  simp [disk, mem_closedBall]

theorem one_disk : (1 : ℂ) ∈ disk := mem_disk.mpr (by simp)

/-- Frequency-to-circle map, with positive bandwidth parameter κ. -/
def cayley (κ x : ℝ) : ℂ :=
  (x + (κ : ℂ) * Complex.I) / (x - (κ : ℂ) * Complex.I)

variable {κ : ℝ}

theorem cayley_denom (hk : 0 < κ) (x : ℝ) : (x : ℂ) - κ * Complex.I ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_sub, Complex.zero_im,
    neg_eq_zero] at hi
  exact hk.ne' hi

theorem cayley_norm (hk : 0 < κ) (x : ℝ) : ‖cayley κ x‖ = 1 := by
  have hn : ‖(x : ℂ) + κ * Complex.I‖ = ‖(x : ℂ) - κ * Complex.I‖ := by
    rw [← Complex.norm_conj ((x : ℂ) + κ * Complex.I)]
    simp [sub_eq_add_neg]
  rw [cayley, norm_div, hn, div_self (norm_ne_zero_iff.mpr (cayley_denom hk x))]

theorem cayley_disk (hk : 0 < κ) (x : ℝ) : cayley κ x ∈ disk :=
  mem_disk.mpr (cayley_norm hk x).le

theorem cayley_sub (hk : 0 < κ) (x : ℝ) :
    cayley κ x - 1 = 2 * κ * Complex.I / (x - (κ : ℂ) * Complex.I) := by
  rw [cayley, div_sub_one (cayley_denom hk x)]
  ring

theorem cayley_ne_one (hk : 0 < κ) (x : ℝ) : cayley κ x ≠ 1 := by
  rw [← sub_ne_zero, cayley_sub hk]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr hk.ne')) Complex.I_ne_zero) (cayley_denom hk x)

theorem cayley_hasDerivAt (hk : 0 < κ) (x : ℝ) :
    HasDerivAt (cayley κ) (-(2 * κ * Complex.I) / (x - (κ : ℂ) * Complex.I)^2) x := by
  have h : HasDerivAt (fun z : ℂ => (z + κ * Complex.I) / (z - κ * Complex.I))
      (-(2 * κ * Complex.I) / (x - (κ : ℂ) * Complex.I)^2) (x : ℂ) := by
    convert ((hasDerivAt_id' (x : ℂ)).add_const ((κ : ℂ) * Complex.I)).fun_div
      ((hasDerivAt_id' (x : ℂ)).sub_const ((κ : ℂ) * Complex.I)) (cayley_denom hk x) using 1
    ring
  exact h.comp_ofReal

theorem cayley_continuous (hk : 0 < κ) : Continuous (cayley κ) :=
  continuous_iff_continuousAt.mpr (fun x => (cayley_hasDerivAt hk x).continuousAt)

theorem cayley_tendsto (hk : 0 < κ) {l : Filter ℝ} (hl : Tendsto abs l atTop) :
    Tendsto (cayley κ) l (𝓝 1) := by
  have ht : Tendsto (fun x : ℝ => (x : ℂ) - κ * Complex.I) l (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (fun x => ?_) hl
    simpa using Complex.abs_re_le_norm ((x : ℂ) - κ * Complex.I)
  have hi := (tendsto_inv₀_cobounded.comp ht).const_mul (2 * (κ : ℂ) * Complex.I)
  simp only [mul_zero] at hi
  have hs := hi.add_const (1 : ℂ)
  rw [zero_add] at hs
  apply hs.congr
  intro x
  change 2 * (κ : ℂ) * Complex.I * ((x : ℂ) - κ * Complex.I)⁻¹ + 1 = cayley κ x
  rw [← div_eq_mul_inv, ← cayley_sub hk, sub_add_cancel]

/-- Squared chord length, the integrable weight used below. -/
def chord (κ x : ℝ) : ℝ := ‖cayley κ x - 1‖ ^ 2

theorem chord_eq (hk : 0 < κ) (x : ℝ) :
    chord κ x = 4 * (1 + (κ⁻¹ * x)^2)⁻¹ := by
  rw [chord, cayley_sub hk, norm_div, div_pow, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp
  field_simp
  ring

theorem chord_integrable (hk : 0 < κ) : Integrable (chord κ) := by
  rw [funext (chord_eq hk)]
  exact (integrable_inv_one_add_mul_sq (inv_ne_zero hk.ne')).const_mul _

theorem integral_chord (hk : 0 < κ) : (∫ x, chord κ x) = 4 * π * κ := by
  rw [funext (chord_eq hk), integral_const_mul, integral_univ_inv_one_add_mul_sq,
    abs_of_pos (inv_pos.mpr hk), div_inv_eq_mul, mul_assoc]

theorem cayley_pair (hk : 0 < κ) (x : ℝ) :
    (cayley κ x - 1) + (cayley κ (-x) - 1) = -(chord κ x : ℂ) := by
  have he : cayley κ (-x) = (starRingEnd ℂ) (cayley κ x) := by
    simp only [cayley, Complex.ofReal_neg, map_div₀, map_add, Complex.conj_ofReal, map_mul,
      Complex.conj_I, mul_neg, map_sub, sub_neg_eq_add]
    rw [show -(x : ℂ) - κ * Complex.I = -((x : ℂ) + κ * Complex.I) by ring,
      show -(x : ℂ) + κ * Complex.I = -((x : ℂ) - κ * Complex.I) by ring,
      neg_div_neg_eq, sub_eq_add_neg]
  rw [he, chord, Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm,
    cayley_norm hk]
  apply Complex.ext <;> simp
  ring

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
