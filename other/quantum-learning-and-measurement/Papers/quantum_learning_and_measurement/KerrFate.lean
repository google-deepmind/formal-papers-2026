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

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Escape and capture in the separated timelike Kerr equations
-/

noncomputable section
namespace QuantumLearning.Tidal

/-- The separated radial polynomial. Spin is a, e is the positive
specific energy, l is axial angular momentum and q is Carter's constant. -/
def radial (a e l q r : ℝ) : ℝ :=
  (e^2-1)*(r^4+a^2*r^2) + 2*r^3 - (l^2+q)*r^2 +
  2*r*(l-a*e)^2 + (2*r-a^2)*q

variable {a e l q r R : ℝ}

/-- No exterior root even when the energy is slightly below one. -/
theorem capture_margin (ha : a ^ 2 ≤ 1) (hR : 2 ≤ R)
    (hr : 1 ≤ r) (hrR : r ≤ R) (he : 1 - 1 / (2 * R) ≤ e ^ 2)
    (hq : 0 ≤ q) (hl : l ^ 2 + q ≤ 1) :
    r^3/4 ≤ radial a e l q r := by
  have hp : 0 < r := by linarith
  have hpR : 0 < R := by linarith
  have hE : (1-e^2)*R ≤ 1/2 := by
    have h₀ : (1-e^2) ≤ 1/(2*R) := by linarith
    have h₁ := (le_div_iff₀ (by positivity : 0 < 2*R)).mp h₀
    linarith
  have h₁ : (1-e^2)*r ≤ 1/2 := by
    rcases le_total 0 (1-e^2) with h | h
    · exact (mul_le_mul_of_nonneg_left hrR h).trans hE
    · linarith [mul_nonpos_of_nonpos_of_nonneg h hp.le]
  have h₂ : 1-e^2 ≤ 1/4 := by
    by_contra! h
    nlinarith
  have h₃ : (1-e^2)*a^2 ≤ 1/4 := by
    nlinarith [mul_le_mul_of_nonneg_right h₂ (sq_nonneg a)]
  have h₄ := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ r^3)
  have h₅ := mul_le_mul_of_nonneg_right h₃ (sq_nonneg r)
  have h₆ := mul_le_mul_of_nonneg_right hl (sq_nonneg r)
  have h₇ : 0 ≤ 2*r*(l-a*e)^2 := by positivity
  have h₈ := mul_nonneg (by linarith : 0 ≤ 2*r-a^2) hq
  have h₉ := mul_le_mul_of_nonneg_right hr (sq_nonneg r)
  unfold radial
  linarith only [h₄,h₅,h₆,h₇,h₈,h₉]

/-- Velocity estimate from the separated equation, before integrating time. -/
theorem speed_square {s v : ℝ} (hr : 1 ≤ r)
    (hs : 0 ≤ s) (hs' : s ≤ 2 * r ^ 2)
    (h : r ^ 3 / 4 ≤ s ^ 2 * v ^ 2) : 1 ≤ 16 * r * v ^ 2 := by
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hs' 2) (sq_nonneg v)
  have h₂ : 0 < r^3 := by have : 0 < r := by linarith
                          positivity
  apply le_of_mul_le_mul_left _ h₂
  linarith only [h,h₁]

/-- Both unmixed streams encounter a forbidden annulus before the horizon. -/
theorem opposite_barriers {a : ℝ} (ha : -1 ≤ a) (hu : a ≤ 1) :
    radial a 1 6 0 8 < 0 ∧ radial a 1 (-6) 0 8 < 0 ∧
    0 < radial a 1 6 0 3800 ∧ 0 < radial a 1 (-6) 0 3800 := by
  have h : a^2 ≤ 1 := by nlinarith
  unfold radial
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

end QuantumLearning.Tidal


end

end Papers.quantum_learning_and_measurement
