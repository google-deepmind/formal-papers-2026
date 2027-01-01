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

public import Papers.quantum_learning_and_measurement.EchoTwoFormula

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A transverse functional for two groups

At r = floor(m/2)/m the imaginary coefficient is 2r². This keeps the
functional norm below 3/2 uniformly down to a budget of two calls.
-/

noncomputable section
namespace Phase.UnitaryMemory

/-- `echoTwoRatio` is given by `((m/2 : ℕ) : ℝ) / (m : ℝ)`. -/
def echoTwoRatio (m : ℕ) : ℝ := ((m/2 : ℕ) : ℝ) / (m : ℝ)

theorem echoTwoRatio_bounds {m : ℕ} (hm : 2 ≤ m) :
    1/3 ≤ echoTwoRatio m ∧ echoTwoRatio m ≤ 1/2 := by
  have hp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  unfold echoTwoRatio
  constructor
  · rw [le_div_iff₀ hp]
    have h : (m : ℝ) ≤ 3 * ((m/2 : ℕ) : ℝ) := by
      exact_mod_cast (show m ≤ 3 * (m/2) by omega)
    linarith
  · rw [div_le_iff₀ hp]
    have h : 2 * ((m/2 : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (show 2 * (m/2) ≤ m by omega)
    linarith

theorem echoTwoRatio_mul {m : ℕ} (hm : 2 ≤ m) (t : ℝ) :
    echoTwoRatio m * ((m : ℝ)*t) = ((m/2 : ℕ) : ℝ)*t := by
  have hp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  unfold echoTwoRatio
  field_simp

theorem echoTwoSin_lower {u : ℝ} (hu : u ^ 2 ≤ 1 / 16) :
    19/20*u^2 ≤ Real.sin u ^ 2 := by
  have hh : Real.sin |u| ≤ |Real.sin u| := by
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h]
      exact le_abs_self _
    rw [abs_of_nonpos h, Real.sin_neg]
    exact neg_le_abs _
  have hl : 39/40*|u| ≤ |Real.sin u| := by
    refine le_trans ?_ ((Real.sin_ge_sub_cube (abs_nonneg _)).trans hh)
    have ha : |u|^2 ≤ 1/16 := by rw [sq_abs]; exact hu
    nlinarith only [abs_nonneg u, mul_le_mul_of_nonneg_left ha (abs_nonneg u)]
  have h := pow_le_pow_left₀ (by positivity) hl 2
  rw [mul_pow, sq_abs, sq_abs] at h
  nlinarith only [h, sq_nonneg u]

/-- `echoTwoWeight` is given by `Real.sqrt (r^2 / 2)`. -/
def echoTwoWeight (r : ℝ) := Real.sqrt (r^2 / 2)

theorem echoTwoWeight_sq (r : ℝ) : echoTwoWeight r ^ 2 = r^2 / 2 :=
  Real.sq_sqrt (by positivity)

theorem echoTwoSlope_bound (r : ℝ) (z : ℂ) :
    echoSlope (echoTwoWeight r) z ≤ (1 + 2*r^4)*‖z‖ := by
  have h := echoSlope_coeff (echoTwoWeight r)
  have he : (echoTwoWeight r)^4 = r^4/4 := by
    rw [show (echoTwoWeight r)^4 = ((echoTwoWeight r)^2)^2 by ring, echoTwoWeight_sq]
    ring
  exact (echoSlope_bound _ _).trans
    (mul_le_mul_of_nonneg_right (by linarith only [h, he]) (norm_nonneg _))

theorem echoTwoSlope_error {r e : ℝ} (hr : r ^ 2 ≤ 1 / 4) {z w : ℂ} (h : ‖z - w‖ ≤ e) :
    echoSlope (echoTwoWeight r) z ≤ echoSlope (echoTwoWeight r) w + 3/2*e := by
  have hc : 1 + 2*r^4 ≤ 3/2 := by nlinarith [sq_nonneg (r^2)]
  have hh := (echoTwoSlope_bound r (z-w)).trans
    (mul_le_mul hc h (norm_nonneg _) (by norm_num))
  simp only [echoSlope, Complex.sub_re, Complex.sub_im] at hh ⊢
  linarith

theorem echoTwo_separation {r x : ℝ} (hr : r ^ 2 ≤ 1 / 4) (hx : x ^ 2 ≤ 1 / 4) :
    1 + 3*r^4*x^2 ≤ echoSlope (echoTwoWeight r) (echoC (Real.sin (r*x) ^ 2)) := by
  have hu : (r*x)^2 ≤ 1/16 := by
    rw [mul_pow]
    exact (mul_le_mul hr hx (sq_nonneg _) (by norm_num)).trans_eq (by norm_num)
  let y := Real.sin (r*x) ^ 2
  have hy : 0 ≤ y := sq_nonneg _
  have hyu : y ≤ (r*x)^2 := echoSin_sq_upper _
  have hlow : 19/20*(r*x)^2 ≤ y := echoTwoSin_lower hu
  have hy2 : 2*y^2 ≤ (1/2)*r^4*x^2 := by
    nlinarith only [pow_le_pow_left₀ hy hyu 2,
      mul_le_mul_of_nonneg_left hx (show 0 ≤ r^4*x^2 by positivity)]
  have hi : (19/20*(r*x)^2)*(15/16) ≤ y*(1-y) :=
    mul_le_mul hlow (by linarith) (by norm_num) hy
  rw [echoSlope, echoTwoWeight_sq]
  change 1 + 3*r^4*x^2 ≤ 1-2*y^2 - 4*(r^2/2)*(-(2*y*(1-y)))
  linarith only [hy2, mul_le_mul_of_nonneg_left hi (sq_nonneg r),
    show 0 ≤ r^4*x^2 by positivity]

end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
